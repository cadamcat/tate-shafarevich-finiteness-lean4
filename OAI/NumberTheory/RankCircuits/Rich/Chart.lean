-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Pair
public import OAI.NumberTheory.RankCircuits.Flags.ShowPair

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

open Growth
variable {H G : Scale} {I : Obj} {f : I → H.R} {g : I → G.R}

theorem Penalty.coarsen (hf : Penalty f) (le : G ≤ H)
    (h : ∀ i, (f i).val =ₐ[G.v] (g i).val) : Penalty g :=
  Reward.coarsen hf le (fun i => by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                     let q4 := Tropic.Step.one q3
                                     let q5 := Scale.R.val (f i) - Scale.R.val (g i)
                                     have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 q5) (@Iff.refl _) (h i)
                                     let q8 := Scale.R.val (-f i) - Scale.R.val (-g i)
                                     let q9 : (Tropic.Basis q3) := { base := 15, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => q8) fun h => -Scale.R.val (f i)))
                                                                       (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Scale.R.val (f i)) fun h => Tropic.Step.zero q3) (Tropic.fork q3 6 (fun h => -Scale.R.val (g i)) fun h => Scale.R.val
                                       (g i))) }
                                     have q10 := Tropic.spot_intro q3 q9 3 (-Scale.R.val (f i)) 15 rfl rfl
                                     have q11 := Tropic.spot_intro q3 q9 4 (Scale.R.val (f i)) 15 rfl rfl
                                     have q12 := Tropic.spot_intro q3 q9 5 (Tropic.Step.zero q3) 15 rfl rfl
                                     have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.negRow q3 (Scale.R.val (f i)))
                                     have q14 := Tropic.spot_intro q3 q9 6 (-Scale.R.val (g i)) 15 rfl rfl
                                     have q15 := Tropic.spot_intro q3 q9 7 (Scale.R.val (g i)) 15 rfl rfl
                                     have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q12 (Tropic.Op.negRow q3 (Scale.R.val (g i)))
                                     have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q16
                                     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q9 _ (@Tropic.Lin.radd q3 q9 q8 _ (@Tropic.spot_intro q3 q9 2 q8 15 rfl rfl) _ _ q14 _ _ q10 (@Tropic.Op.subRow q3 _ _))) _
                                       (@Tropic.Lin.rzNeg q3 q9 _ (@Tropic.Lin.radd q3 q9 q5 _ (@Tropic.spot_intro q3 q9 0 q5 15 rfl rfl) _ _ q15 _ _ q11 (@Tropic.Op.subRow q3 _ _)))
                                     have q19 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
                                     have q29 := fun (q1 : ¬AlmostEq (Scale.v G) (Scale.R.val (-f i)) (Scale.R.val (-g i))) => have q23 := (fun (q22 : ¬Tropic.Cmp q3 (Scale.v G) q4 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :);
                                       have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q26 := (fun (q7 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q8 q5) =>
                                       have q20 := (Tropic.Lin.ofSmall q3 q9 false q8 false q5 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q3 q9 0 q5 15 rfl rfl) q7 :); have q21 := (Tropic.Lin.plus q3 q9 false q8 (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) q19 (Tropic.Pack.spot (Nat.pow 15 0)) q20 :);
                                       (Tropic.Lin.finish q3 q9 false q8 true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q3 _ 2 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.spot (Nat.pow 15 0))) q21 0 (@Tropic.checked q3 q9 _ 15 rfl rfl) q24 :) :);
                                       have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q24 :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _
                                       (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q6 q27 _ (@Tropic.Mag.plus q3 q9 _ _ (@Tropic.Mag.weak q3 q9 _ _ q4 _ (@Tropic.spot_intro q3 q9 1 q4 15 rfl rfl) q8 _ (@Tropic.spot_intro q3 q9 2 q8 15 rfl rfl)
                                       (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.rootMark q3 _)) _ (@Tropic.Mag.weak q3 q9 _ _ q8 _ (@Tropic.spot_intro q3 q9 2 q8 15 rfl rfl) q5 _
                                       (Tropic.spot_intro q3 q9 0 q5 15 rfl rfl) (Classical.byContradiction q26) q24 (@Tropic.Mag.twoMark q3 _))) (@Tropic.checked q3 q9 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :)
                                     exact Classical.byContradiction q29))

theorem TwoWay.coarsen (hf : TwoWay f) (le : G ≤ H)
    (h : ∀ i, (f i).val =ₐ[G.v] (g i).val) : TwoWay g :=
  ⟨hf.1.coarsen le h,hf.2.coarsen le h⟩

theorem Petit.represent (hg : Petit g) :
    ∃ x : I → ℝˢ, Petit x ∧ (∀ i, G.Mod (x i)) ∧ ∀ i, G.res (x i) = g i := by
  obtain ⟨_,r,_,l,rfl⟩ := hg.factor
  obtain ⟨x,h⟩ := l.approxRes
  exact ⟨_, show Petit (fun i => x (r i)) from (by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 _
                                                    have q6 := fun (q1 : Obj.El I) (q2 : Obj.El I) (q3 : ieval r q1 ≍ ieval r q2) => have q4 := (@HEq.refl (Obj.El (fixed ℝ)) (ieval x (ieval r q1)) :);
                                                      (@Eq.ndrec (Obj.El qi1.obj) (ieval r q1) (fun x' => ieval x (ieval r q1) ≍ ieval x x') q4 (ieval r q2) (eq_of_heq q3) :)
                                                    have q8 := @RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 I qi1.obj r) (@RichMeta.internal_push I _ _ _ _ _ (@isInternal_const I _ _) (@IsInternal.boxed I I _ (@IsInternal.id I)))
                                                    have q9 := @Boxed.petit _ _ (fun (q7 : Obj.El I) => Probe.test qi1) (ieval r) q8 (@Knotted.const I Obj qi1.obj)
                                                    have q10 := RichMeta.Knot.plug (OnKernel.all q6) (knotted q9)
                                                    have q20 := fun (q11 : Probe) => have q18 := (fun (q12 : Probe) (q13 : Obj.El (Arr q12.obj q11.obj)) (q14 : Obj.El q12.obj → Obj.El I) (q15 : Plot q14) => have q16 := (Plot.app
                                                      (@legal_ieval_const I qi1.obj r q12) q15 :); (Plot.app (@legal_ieval_const qi1.obj (fixed ℝ) x q12) q16 :) :);
                                                      (@plot_fun q11 (fun i => Obj.El I) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn
                                                         (fixed ℝ)) (fun i i_1 => ieval x (ieval r i_1)) q18 :)
                                                    exact of_knotted q10 q20)),
    fun i => by (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1 qi2
                 let q2 := ieval x (ieval r i)
                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                 let q5 := Tropic.Step.one q4
                 let q6 := q2 - Scale.R.val (qi2 (ieval r i))
                 have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q6) (@Iff.refl _) (h (ieval r i))
                 let q9 := Tropic.Step.two q4
                 have q10 := Tropic.Op.subRow q4 q2 (Scale.R.val (qi2 (ieval r i)))
                 have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val (qi2 (ieval r i))) }) 2 q6 7 rfl rfl
                 have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val (qi2 (ieval r i))) }) 3 (Scale.R.val (qi2
                   (ieval r i))) 7 rfl rfl
                 have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val (qi2 (ieval r i))) }) 1 q2 7 rfl rfl
                 have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q10)
                 have q24 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val (qi2 (ieval r i))) }) 0 q5 7 rfl rfl
                 have q27 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val (qi2 (ieval r i))) }) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                 have q29 := fun (q1 : ¬Scale.Mod G q2) => have q18 := (fun (q15 : Tropic.Cmp q4 q9 q2 (Scale.R.val (qi2 (ieval r i)))) => have q16 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q12 q5 _
                   (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_link q4 q9 q2 _ q15 (@Tropic.Step.cmp_z q4 _ q2 q5 q1)) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q9 q2 _ q13 _ _ q12 q15
                   (@Tropic.Step.cmp_z q4 _ q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q13 q1 (Tropic.Step.cmp_z _ _ _ _ q7) _ q16
                   (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q17 :) :); have q22 := (fun (q8 : ¬Tropic.Cmp q4 q9 q2 q6) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
                   (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q18) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q8) :); have q20 := (Tropic.Lin.plus _ _ _ _ _
                   (Tropic.Lin.ofZero _ _ false q2 _ q14) _ q19 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _ q20 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :) :);
                   have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :); have q25 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q11 _ _ q24 q7 q23 :);
                   have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.weak q4 _ _ q9 q2 _ q13 q6 _ q11 (Classical.byContradiction q22) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :);
                   have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q13 q1 (Tropic.Step.cmp_z _ _ _ _ q7) _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                 exact Classical.byContradiction q29), fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                                    rename_i qi1 qi2
                                                                    let q2 := ieval r i
                                                                    let q3 := ieval x q2
                                                                    let q4 := Scale.res G q3
                                                                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                    let q8 := Tropic.Step.one q7
                                                                    let q9 := Scale.R.val (qi2 q2)
                                                                    let q10 := q3 - q9
                                                                    have q11 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q10) (@Iff.refl _) (h q2)
                                                                    let q13 := Tropic.Step.two q7
                                                                    let q14 := Scale.R.val q4
                                                                    let q15 := q3 - q14
                                                                    let q16 := Tropic.Op.sub q7 q14 q9
                                                                    let q17 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q8) fun h => q16)) (Tropic.fork q7 4
                                                                      (Tropic.fork q7 3 (fun h => q3) fun h => q9) (Tropic.fork q7 5 (fun h => q10) fun h => q14)) }
                                                                    have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q17 5 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 4 q9 13 rfl rfl) _ _
                                                                      (Tropic.spot_intro q7 q17 3 q3 13 rfl rfl) (Tropic.Op.subRow q7 q3 q9)
                                                                    have q19 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                                                    have q34 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) 13 rfl rfl
                                                                    have q36 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q3 q8) => have q25 := (fun (q20 : Tropic.Cmp q7 q13 q3 q9) => have q21 := (Tropic.Step.cmp_link _ _ _ _ q20
                                                                      (Tropic.Step.cmp_z _ _ _ _ q5) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 4 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q8 13 rfl rfl)
                                                                      (@Scale.R.mod G (qi2 q2)) q21 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 3 q3 13 rfl rfl) _ _
                                                                      (Tropic.spot_intro q7 q17 4 q9 13 rfl rfl) q20 (Tropic.Step.cmp_z _ _ _ _ q5) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                      (Tropic.spot_intro q7 q17 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 3 q3 13 rfl rfl) q5 (Tropic.Step.cmp_z _ _ _ _ q11) _ (Tropic.Mag.plus _ _ _ _ q22 _ q23)
                                                                      (@Tropic.checked q7 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :) :); have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                      (Tropic.spot_intro q7 q17 4 q9 13 rfl rfl) q25 :); have q30 := (fun (q12 : ¬Tropic.Cmp q7 q13 q3 q10) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                      (Tropic.spot_intro q7 q17 5 q10 13 rfl rfl) q12 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 4)) q26 (Tropic.Pack.spot (Nat.pow 13 5)) q27 :);
                                                                      (Tropic.Lin.finish q7 q17 false q3 false (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q7 _ 3 q3 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q28) 0 (@Tropic.checked q7 q17 _ 13 rfl rfl)
                                                                      (Tropic.Step.cmp_z _ _ _ _ q5) :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q5) :);
                                                                      have q32 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q17 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 3 q3 13 rfl rfl) q5
                                                                      (Tropic.Step.cmp_z _ _ _ _ q11) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 3 q3 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 5 q10 13 rfl rfl)
                                                                      (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q5) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                      (Tropic.spot_intro q7 q17 5 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q8 13 rfl rfl) q11 q31 _ (Tropic.Mag.plus _ _ _ _ q32 _ q33) q34 :);
                                                                      (Tropic.Mag.finish _ _ q35 :)
                                                                    have q37 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q36)
                                                                    have q38 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q15) (@Iff.refl _) q37
                                                                    have q40 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q15 _ (@Tropic.spot_intro q7 q17 0 q15 13 rfl rfl) q14 _
                                                                      (@Tropic.spot_intro q7 q17 6 q14 13 rfl rfl) q3 _ (Tropic.spot_intro q7 q17 3 q3 13 rfl rfl) (@Tropic.Op.subRow q7 q3 q14)))
                                                                    have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q16 _ (Tropic.spot_intro q7 q17 2 q16 13 rfl rfl) q9 _
                                                                      (Tropic.spot_intro q7 q17 4 q9 13 rfl rfl) q14 _ (@Tropic.spot_intro q7 q17 6 q14 13 rfl rfl) (@Tropic.Op.subRow q7 q14 q9))) _ q40
                                                                    have q64 := fun (q1 : ¬q4 = qi2 q2) => have q45 := (fun (q43 : Tropic.Good q7 false false q16) => q1 (@Iff.mpr _ _ (@RTrop.eq G q4 _) (@Iff.mpr _ _
                                                                      (@Tropic.Op.eqSub q7 q14 q9) q43)) :); have q48 := (fun (q47 : q14 = q9) => q1 (@Iff.mpr _ _ (@RTrop.eq G q4 _) q47) :); have q49 := (Tropic.Op.impApp _ _
                                                                      (@Scale.R.gap G q4 (qi2 q2)) (Iff.mpr (@Iff.refl _) q48) :); have q51 := (fun (q46 : ¬Tropic.Cmp q7 (Scale.v G) q8 q16) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q14 - q9))
                                                                      (@Iff.refl _) q49 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q8 13 rfl rfl) _ _
                                                                      (Tropic.spot_intro q7 q17 2 q16 13 rfl rfl) (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q55 := (fun
                                                                      (q42 : Tropic.Cmp q7 q13 q16 q10) => have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 2 q16 13 rfl rfl) _ _
                                                                      (Tropic.spot_intro q7 q17 5 q10 13 rfl rfl) q42 q45 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                      (Tropic.spot_intro q7 q17 5 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q8 13 rfl rfl) q11 (Tropic.Step.cmp_link _ _ _ _ q42 q45) _
                                                                      (Tropic.Mag.plus _ _ _ _ q52 _ q53) (@Tropic.checked q7 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                      (Tropic.spot_intro q7 q17 5 q10 13 rfl rfl) q55 :); have q61 := (fun (q39 : ¬Tropic.Cmp q7 q13 q16 q15) => have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                      (Tropic.spot_intro q7 q17 0 q15 13 rfl rfl) q39 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q56 (Tropic.Pack.spot
                                                                      (Nat.pow 13 0)) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q41) _ q58 :); (Tropic.Lin.finish q7 q17 false q16 true
                                                                      (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q7 q17 2 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q59 0 (@Tropic.checked q7 q17 _ 13 rfl rfl) q45 :) :);
                                                                      have q62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q45 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _
                                                                      (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q38 q62 _ (@Tropic.Mag.plus q7 q17 _ _ q52 _ (@Tropic.Mag.weak q7 q17 _ q13 q16 _
                                                                      (Tropic.spot_intro q7 q17 2 q16 13 rfl rfl) q15 _ (Tropic.spot_intro q7 q17 0 q15 13 rfl rfl) (Classical.byContradiction q61) q45 (Tropic.Mag.twoMark q7 (Scale.v G))))
                                                                      (@Tropic.checked q7 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
                                                                    exact Classical.byContradiction q64)⟩

end OAI.NumberTheory.RankCircuits.NSA

namespace OAI.NumberTheory.RankCircuits.HX.Chart

open NSA Growth Obj
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ} {I : NSA.Obj.{3}}
    {v : I → C.Chart g} {p q : ∀ i, (v i).Point}

def Lively {v : I → C.Chart g} (p : ∀ i, (v i).Point) :=
  Petit v ∧
  (C.Wealth → ∃ x : ∀ i, (v i).carrier.Flag, Richly x ∧
    ∀ i, ∃ m, p i = (v i).showFlag (x i) m) ∧
  (¬ C.Wealth → Petit p)

theorem Lively.split (t : IPred I)
    (l : Lively (fun i : ISub t => p (ival i)))
    (r : Lively (fun i : ISub (otherSide t) => p (ival i))) : Lively p := by
  refine ⟨.split t l.1 r.1, fun w => ?_,fun w => .split t (l.2.2 w) (r.2.2 w)⟩
  obtain ⟨x,a,b⟩ := l.2.1 w
  obtain ⟨y,c,d⟩ := r.2.1 w
  obtain ⟨_,rfl,rfl⟩ := reunite (fun i => (v i).carrier.Flag) t x y
  exact ⟨_,.split t a c,ival_cover t b d⟩

def rspace (C : HX G κ) (g : Scale) : RSpace.{1} where
  carrier := Σ v : C.Chart g, v.Point
  live z := Lively (fun i => (z i).2)
  pull f h hf :=
    ⟨h.1.pull f hf,
      fun w => let ⟨_,a,b⟩ := h.2.1 w; ⟨_,a.pull f hf,fun _ => b _⟩,
      fun w => (h.2.2 w).pull f hf⟩
  split t z := Lively.split (p := fun i => (z i).2) t

instance {v : C.Chart g} : RLaw v.Point (rspace C g) := ⟨fun x => ⟨_,x⟩⟩

theorem rich_showFlag [w : C.Wealth] {x : ∀ i, (v i).carrier.Flag}
    {m : ∀ i, (x i).Fits g} (hv : Petit v) (hx : Richly x) :
    Richly (fun i => (v i).showFlag (x i) (m i)) :=
  ⟨by (set_option backward.isDefEq.respectTransparency false in
       exact fun (q1 : Probe) => have q10 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El I) (q5 : Plot q4) => have q6 := (Plot.app (@legal_showFlag G g κ C q2) (Plot.app
         (Petit.legal hv q2) q5) :); have q8 := (plot_proof (fun (q7 : NSA.Obj.El q2.obj) => m (q4 q7)) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q6 (Plot.app (Richly.legal hx q2) q5)) (fun (q7 : NSA.Obj.El q2.obj) => m (q4 q7)) q8 :) :);
         (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Point (v x)) (internalSpace Dyn) (Space.witness (Flag.space C)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawPointWitnessSpace (v x)) (fun i i_1 => showFlag (v i_1)
            (x i_1) (m i_1)) q10 :)), hv, fun _ => ⟨x,hx,fun _ => ⟨_,rfl⟩⟩, fun h => (h w).elim⟩

theorem rich_reps [w : C.Wealth] (hp : Richly p) :
    ∃ x : ∀ i, (v i).carrier.Flag, Richly x ∧ ∃ m : ∀ i, (x i).Fits g,
      p = fun i => (v i).showFlag (x i) (m i) := by
  obtain ⟨x,hx,e⟩ := hp.live.2.1 w
  choose m e using e
  exact ⟨x,hx,m,funext e⟩

theorem petit_ambient (hp : Richly p) : Petit v := hp.live.1

theorem petit_of_not (hp : Richly p) : ¬ C.Wealth → Petit p := hp.live.2.2

theorem rich_petit (hv : Petit v) (hp : Petit p) : Richly p := by
  by_cases w : C.Wealth
  swap
  · exact ⟨hp.legal,hv,fun h => (w h).elim,fun _ => hp⟩
  (suffices q0 : ∀ (P : Probe) (r : NSA.Obj.El (Arr P.obj I)) (f : NSA.Obj.El (Arr I P.obj)), Richly fun i => p (ieval r (ieval f i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => trivial
      have q4 := OnKernel.and (Petit.knotted hp) (OnKernel.all q3)
      have q5 := OnKernel.factor (OnKernel.and (Petit.knotted hv) q4)
      have q24 := fun (q6 : Probe) (q7 : ∃ (u : NSA.Obj.El (Arr q6.obj I)) (r : NSA.Obj.El (Arr I q6.obj)), ∀ (i : NSA.Obj.El I), v (ieval u (ieval r i)) ≍ v i ∧ p (ieval u (ieval r i)) ≍ p i ∧ True) => have q23 := (fun (q8 : NSA.Obj.El
        (Arr q6.obj I)) (q9 : ∃ r, ∀ (i : NSA.Obj.El I), v (ieval q8 (ieval r i)) ≍ v i ∧ p (ieval q8 (ieval r i)) ≍ p i ∧ True) => have q22 := (fun (q10 : NSA.Obj.El (Arr I q6.obj)) (q11 : ∀ (i : NSA.Obj.El I), v (ieval q8
        (ieval q10 i)) ≍ v i ∧ p (ieval q8 (ieval q10 i)) ≍ p i ∧ True) => have q16 := (fun (q12 : (i : NSA.Obj.El I) → Point (v (ieval q8 (ieval q10 i)))) (q13 : (i : NSA.Obj.El I) → Point (v (ieval q8 (ieval q10 i)))) (q14 : q12 ≍ q13) =>
        @Eq.ndrec ((i : NSA.Obj.El I) → Point (v (ieval q8 (ieval q10 i)))) q12 (fun p' => Richly q12 ≍ Richly p') (@HEq.refl Prop (Richly q12)) q13 (@eq_of_heq _ q12 q13 q14) :); have q18 := (hoistAux (fun (q17 : NSA.Obj.El I) => And.left
        (q11 q17)) :); have q20 := (fun (q19 : NSA.Obj.El I) => And.left (And.right (q11 q19)) :); have q21 := (@Eq.ndrec (NSA.Obj.El I → Chart C g) (fun i => v (ieval q8 (ieval q10 i))) (fun v' => ∀ (p : (i : NSA.Obj.El I) → Point (v
        (ieval q8 (ieval q10 i)))) (p' : (i : NSA.Obj.El I) → Point (v' i)), p ≍ p' → Richly p ≍ Richly p') q16 v (eq_of_heq q18) (fun i => p (ieval q8 (ieval q10 i))) p (hoistAux q20) :); (Eq.mp (eq_of_heq q21) (q0 q6 q8 q10) :) :);
        (@Exists.casesOn _ _ (fun x => Richly p) q9 q22 :) :); (@Exists.casesOn _ _ (fun x => Richly p) q7 q23 :)
      exact @Exists.casesOn _ _ (fun x => Richly p) q5 q24); intro P r f)
  have h : Richly (fun j => p (r j)) := by
    obtain ⟨x,_,m,e⟩ := exists_showFlag (p := fun j => p (r j)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app
                                                                       (Petit.legal hp q2) (Plot.app (@legal_ieval_const P.obj I r q2) q5) :);
                                                                       (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => Point (v (ieval r x))) (internalSpace Dyn) (Space.witness (Flag.space C)) (fun i =>
                                                                          instLawElInternalSpaceDyn P.obj) (fun i x => instLawPointWitnessSpace (v (ieval r x))) (fun i j => p (ieval r j)) q7 :)))
    rw [e]; exact rich_showFlag (by (set_option backward.isDefEq.respectTransparency false in
                                     have q1 := @RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 P.obj I r) (@RichMeta.internal_push _ _ _ _ _ _ (@isInternal_const _ _ _) (@IsInternal.boxed _ _ _ (@IsInternal.id _)))
                                     exact Petit.pull hv _ (@Boxed.internal _ _ (ieval r) q1))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                     rename_i qi1
                                                                                                     have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj))
                                                                                                       (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => have q6 := (Plot.app (Petit.legal hv q2) (Plot.app
                                                                                                       (@legal_ieval_const P.obj I r q2) q5) :); (Plot.app (@legal_carrier G g κ C q2) q6 :) :);
                                                                                                       (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                                                          (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn P.obj) (fun i x =>
                                                                                                          instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => (v (ieval r i_1)).carrier) q7 :)
                                                                                                     have q11 := @Legal.petit _ _ _ _ _ (Probe.test P) (fun (q10 : Probe) => qi1 q10)
                                                                                                     exact @Flag.rich_petit _ _ _ _ _ _ w (@Legal.petit _ _ _ _ _ (Probe.test P) q9) q11))
  exact h.pull (hf := by (set_option backward.isDefEq.respectTransparency false in
               have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q41 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 P.obj q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                 (Type 3)) _ P.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i))
                 (q11 : Rep q9.stage f q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                 have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : NSA.Obj.El (Arr I P.obj)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) =>
                 have q32 := (fun (q19 : NSA.Obj.El I) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                 (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _
                 (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                 ρ.1.2 → ρ.2) (Arr I P.obj) _ f _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :);
                 have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj f q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ q15 _ (fun i => q17 (q20.run i)) q24
                 (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj q15 q19) _ q29 :);
                 (Transfer.tr_eq _ _ (ieval f q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval f i = ieval q15 i) (fun i i_1 => q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :);
                 have q35 := (@Transfer.tr_ex q9.stage (Arr I P.obj) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g => ∀ (i : NSA.Obj.El I), ieval f i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :);
                 have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _
                 (Arr I P.obj) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :)
               exact AutoInt.of_spec (Transfer.doneClose _ _ q45))) f


theorem rich_add (hp : Richly p) (hq : Richly q) :
    Richly (fun i => p i + q i) := by
  have hv := petit_ambient hp
  by_cases w : C.Wealth
  · obtain ⟨_,_,_,rfl⟩ := rich_reps hp
    obtain ⟨_,_,_,rfl⟩ := rich_reps hq
    simp only [← show_add]
    exact rich_showFlag hv (by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 qi2 _ qi3 qi4 _
                                exact @Flag.rich_add _ _ _ w _ _ _ _ qi2 qi4))
  · have a := petit_of_not hp w
    have b := petit_of_not hq w
    exact rich_petit hv (by (set_option backward.isDefEq.respectTransparency false in
                             have qq34 := fun (qq1 : NSA.Obj.El I) (qq2 : NSA.Obj.El I) (qq3 : Point (v qq1) ≍ Point (v qq2)) (qq4 : HEq (α := HAdd (Point (v qq1)) (Point (v qq1)) (Point (v qq1))) instHAdd (β := HAdd (Point (v qq2)) (Point
                               (v qq2)) (Point (v qq2))) instHAdd) (qq5 : p qq1 ≍ p qq2) (qq6 : q qq1 ≍ q qq2) => have qq32 := (fun (qq7 : Type 1) (qq8 : Type 1) (qq9 : qq7 = qq8) => have qq30 := (fun (qq10 : Type 1) (qq11 : Type 1)
                               (qq12 : qq10 = qq11) => have qq28 := (fun (qq13 : HAdd (Point (v qq1)) qq7 qq10) (qq14 : HAdd (Point (v qq1)) qq7 qq10) (qq15 : qq13 ≍ qq14) => have qq26 := (fun (qq16 : Point (v qq1)) (qq17 : Point (v qq1))
                               (qq18 : qq16 ≍ qq17) => have qq24 := (fun (qq19 : qq7) (qq20 : qq7) (qq21 : qq19 ≍ qq20) => have qq22 := (@HEq.refl qq10 (@HAdd.hAdd (Point (v qq1)) qq7 qq10 qq13 qq16 qq19) :); (@Eq.ndrec qq7 qq19 (fun
                               (x37 : qq7) => @HEq qq10 (@HAdd.hAdd (Point (v qq1)) qq7 qq10 qq13 qq16 qq19) qq10 (@HAdd.hAdd (Point (v qq1)) qq7 qq10 qq13 qq16 x37)) qq22 qq20 (eq_of_heq qq21) :) :); (@Eq.ndrec _ _ (fun (x34 : Point
                               (v qq1)) => ∀ (x35 : qq7), ∀ (x36 : qq7), (x35 ≍ x36) → @HEq qq10 (@HAdd.hAdd (Point (v qq1)) qq7 qq10 qq13 qq16 x35) qq10 (@HAdd.hAdd (Point (v qq1)) qq7 qq10 qq13 x34 x36)) qq24 _ (eq_of_heq qq18) :) :);
                               (@Eq.ndrec _ _ (fun (self' : HAdd (Point (v qq1)) qq7 qq10) => ∀ (x32 : Point (v qq1)), ∀ (x33 : Point (v qq1)), (x32 ≍ x33) → ∀ (x35 : qq7), ∀ (x36 : qq7), (x35 ≍ x36) → @HEq qq10 (@HAdd.hAdd (Point
                               (v qq1)) qq7 qq10 qq13 x32 x35) qq10 (x33 + x36)) qq26 _ (eq_of_heq qq15) :) :); (@Eq.ndrec _ _ (fun (γ' : Type 1) => ∀ (self : HAdd (Point (v qq1)) qq7 qq10), ∀ (self' : HAdd (Point
                               (v qq1)) qq7 γ'), (self ≍ self') → ∀ (x32 : Point (v qq1)), ∀ (x33 : Point (v qq1)), (x32 ≍ x33) → ∀ (x35 : qq7), ∀ (x36 : qq7), (x35 ≍ x36) → @HEq qq10 (@HAdd.hAdd (Point (v qq1)) qq7 qq10 self x32 x35) γ'
                               (x33 + x36)) qq28 _ qq12 :) :); (@Eq.ndrec _ _ (fun β' => ∀ (γ γ' : Type 1), γ = γ' → ∀ (self : HAdd (Point (v qq1)) qq7 γ) (self' : HAdd (Point (v qq1)) β' γ'), self ≍ self' → ∀ (a a' : Point
                               (v qq1)), a ≍ a' → ∀ (a_1 : qq7) (a'_1 : β'), a_1 ≍ a'_1 → a + a_1 ≍ a' + a'_1) qq30 _ qq9 :) :);
                               (@Eq.ndrec (Type 1) (Point (v qq1)) (fun α' => ∀ (β β' : Type 1), β = β' → ∀ (γ γ' : Type 1), γ = γ' → ∀ (self : HAdd (Point (v qq1)) β γ) (self' : HAdd α' β' γ'), self ≍ self' → ∀ (a : Point (v qq1))
                                  (a' : α'), a ≍ a' → ∀ (a_1 : β) (a'_1 : β'), a_1 ≍ a'_1 → a + a_1 ≍ a' + a'_1) qq32 (Point (v qq2)) (eq_of_heq qq3) (Point (v qq1)) (Point (v qq2)) (eq_of_heq qq3) (Point (v qq1)) (Point (v qq2))
                                  (eq_of_heq qq3) instHAdd instHAdd qq4 (p qq1) (p qq2) qq5 (q qq1) (q qq2) qq6 :)
                             have qq39 := fun (qq35 : NSA.Obj.El I) (qq36 : NSA.Obj.El I) (qq37 : v qq35 ≍ v qq36) => @Eq.ndrec (Chart C g) (v qq35) (fun V' => Point (v qq35) ≍ Point V') (@HEq.refl (Type 1) (Point (v qq35))) (v qq36)
                               (eq_of_heq qq37)
                             have qq40 := RichMeta.Knot.plug (OnKernel.all qq39) (Petit.knotted hv)
                             have qq51 := fun (qq41 : NSA.Obj.El I) (qq42 : NSA.Obj.El I) (qq43 : Point (v qq41) ≍ Point (v qq42)) (qq44 : instAddPoint (v qq41) ≍ instAddPoint (v qq42)) => have qq49 := (fun (qq45 : Add (Point (v qq41)))
                               (qq46 : Add (Point (v qq41))) (qq47 : qq45 ≍ qq46) => @Eq.ndrec (Add (Point (v qq41))) qq45 (fun (x25 : Add (Point (v qq41))) => @HEq (HAdd (Point (v qq41)) (Point (v qq41)) (Point (v qq41))) (@instHAdd (Point
                               (v qq41)) qq45) (HAdd (Point (v qq41)) (Point (v qq41)) (Point (v qq41))) instHAdd) (@HEq.refl _ _) qq46 (eq_of_heq qq47) :);
                               (@Eq.ndrec (Type 1) (Point (v qq41)) (fun (α' : Type 1) => ∀ (inst : Add (Point (v qq41))) (inst' : Add α'), inst ≍ inst' → HEq (α := HAdd (Point (v qq41)) (Point (v qq41)) (Point (v qq41))) instHAdd
                                  (β := HAdd α' α' α') instHAdd) qq49 (Point (v qq42)) (eq_of_heq qq43) (instAddPoint (v qq41)) (instAddPoint (v qq42)) qq44 :)
                             have qq57 := fun (qq52 : NSA.Obj.El I) (qq53 : NSA.Obj.El I) (qq54 : v qq52 ≍ v qq53) => have qq55 := (@HEq.refl (Add (Point (v qq52))) (instAddPoint (v qq52)) :);
                               (@Eq.ndrec (Chart C g) (v qq52) (fun V' => instAddPoint (v qq52) ≍ instAddPoint V') qq55 (v qq53) (eq_of_heq qq54) :)
                             have qq58 := RichMeta.Knot.plug (OnKernel.all qq57) (Petit.knotted hv)
                             have qq59 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all qq51) qq40) qq58
                             have qq60 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all qq34) qq40) qq59
                             have qq61 := RichMeta.Knot.plug (RichMeta.Knot.plug qq60 (Petit.knotted a)) (Petit.knotted b)
                             have qq72 := fun (qq62 : Probe) => have qq70 := (fun (qq63 : Probe) (qq64 : NSA.Obj.El (Arr qq63.obj qq62.obj)) (qq65 : NSA.Obj.El qq63.obj → NSA.Obj.El I) (qq66 : Plot qq65) => have qq67 := (Plot.app
                               (@legalPoint_add G g κ C qq63) (Plot.app (Petit.legal hv qq63) qq66) :); have qq68 := (Plot.app qq67 (Plot.app (Petit.legal a qq63) qq66) :); (Plot.app qq68 (Plot.app (Petit.legal b qq63) qq66) :) :);
                               (@plot_fun qq62 (fun i => NSA.Obj.El I) (fun i x => Point (v x)) (internalSpace Dyn) (Space.witness (Flag.space C)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawPointWitnessSpace (v x))
                                  (fun i i_1 => p i_1 + q i_1) qq70 :)
                             exact Petit.of_knotted qq61 qq72))

theorem rich_sup (hp : Richly p) (hq : Richly q) :
    Richly (fun i => p i ⊔ q i) := by
  have hv := petit_ambient hp
  by_cases w : C.Wealth
  · obtain ⟨_,_,_,rfl⟩ := rich_reps hp
    obtain ⟨_,_,_,rfl⟩ := rich_reps hq
    simp only [← show_sup]
    exact rich_showFlag hv (by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 qi2 _ qi3 qi4 _
                                exact @Flag.rich_sup _ _ _ _ _ _ _ w qi2 qi4))
  · have a := petit_of_not hp w
    have b := petit_of_not hq w
    exact rich_petit hv (by (set_option backward.isDefEq.respectTransparency false in
                             have qq24 := fun (qq1 : NSA.Obj.El I) (qq2 : NSA.Obj.El I) (qq3 : Point (v qq1) ≍ Point (v qq2)) (qq4 : instMaxPoint (v qq1) ≍ instMaxPoint (v qq2)) (qq5 : p qq1 ≍ p qq2) (qq6 : q qq1 ≍ q qq2) =>
                               have qq22 := (fun (qq7 : Max (Point (v qq1))) (qq8 : Max (Point (v qq1))) (qq9 : qq7 ≍ qq8) => have qq20 := (fun (qq10 : Point (v qq1)) (qq11 : Point (v qq1)) (qq12 : qq10 ≍ qq11) => have qq18 := (fun
                               (qq13 : Point (v qq1)) (qq14 : Point (v qq1)) (qq15 : qq13 ≍ qq14) => have qq16 := (@HEq.refl (Point (v qq1)) (@max (Point (v qq1)) qq7 qq10 qq13) :); (@Eq.ndrec _ qq13 (fun (x31 : Point (v qq1)) => @HEq
                               (Point (v qq1)) (@max (Point (v qq1)) qq7 qq10 qq13) (Point (v qq1)) (@max (Point (v qq1)) qq7 qq10 x31)) qq16 qq14 (eq_of_heq qq15) :) :); (@Eq.ndrec _ _ (fun (x28 : Point (v qq1)) => ∀ (x29 : Point
                               (v qq1)), ∀ (x30 : Point (v qq1)), (x29 ≍ x30) → @HEq (Point (v qq1)) (@max (Point (v qq1)) qq7 qq10 x29) (Point (v qq1)) (@max (Point (v qq1)) qq7 x28 x30)) qq18 _ (eq_of_heq qq12) :) :); (@Eq.ndrec _ _ (fun
                               (self' : Max (Point (v qq1))) => ∀ (x26 : Point (v qq1)), ∀ (x27 : Point (v qq1)), (x26 ≍ x27) → ∀ (x29 : Point (v qq1)), ∀ (x30 : Point (v qq1)), (x29 ≍ x30) → @HEq (Point (v qq1)) (@max (Point
                               (v qq1)) qq7 x26 x29) (Point (v qq1)) (x27 ⊔ x30)) qq20 _ (eq_of_heq qq9) :) :);
                               (@Eq.ndrec (Type 1) (Point (v qq1)) (fun α' => ∀ (self : Max (Point (v qq1))) (self' : Max α'), self ≍ self' → ∀ (a : Point (v qq1)) (a' : α'), a ≍ a' → ∀ (a_1 : Point (v qq1))
                                  (a'_1 : α'), a_1 ≍ a'_1 → a ⊔ a_1 ≍ a' ⊔ a'_1) qq22 (Point (v qq2)) (eq_of_heq qq3) (instMaxPoint (v qq1)) (instMaxPoint (v qq2)) qq4 (p qq1) (p qq2) qq5 (q qq1) (q qq2) qq6 :)
                             have qq29 := fun (qq25 : NSA.Obj.El I) (qq26 : NSA.Obj.El I) (qq27 : v qq25 ≍ v qq26) => @Eq.ndrec (Chart C g) (v qq25) (fun V' => Point (v qq25) ≍ Point V') (@HEq.refl (Type 1) (Point (v qq25))) (v qq26)
                               (eq_of_heq qq27)
                             have qq30 := RichMeta.Knot.plug (OnKernel.all qq29) (Petit.knotted hv)
                             have qq36 := fun (qq31 : NSA.Obj.El I) (qq32 : NSA.Obj.El I) (qq33 : v qq31 ≍ v qq32) => have qq34 := (@HEq.refl (Max (Point (v qq31))) (instMaxPoint (v qq31)) :);
                               (@Eq.ndrec (Chart C g) (v qq31) (fun V' => instMaxPoint (v qq31) ≍ instMaxPoint V') qq34 (v qq32) (eq_of_heq qq33) :)
                             have qq37 := RichMeta.Knot.plug (OnKernel.all qq36) (Petit.knotted hv)
                             have qq38 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all qq24) qq30) qq37
                             have qq39 := RichMeta.Knot.plug (RichMeta.Knot.plug qq38 (Petit.knotted a)) (Petit.knotted b)
                             have qq50 := fun (qq40 : Probe) => have qq48 := (fun (qq41 : Probe) (qq42 : NSA.Obj.El (Arr qq41.obj qq40.obj)) (qq43 : NSA.Obj.El qq41.obj → NSA.Obj.El I) (qq44 : Plot qq43) => have qq45 := (Plot.app
                               (@legalPoint_sup G g κ C qq41) (Plot.app (Petit.legal hv qq41) qq44) :); have qq46 := (Plot.app qq45 (Plot.app (Petit.legal a qq41) qq44) :); (Plot.app qq46 (Plot.app (Petit.legal b qq41) qq44) :) :);
                               (@plot_fun qq40 (fun i => NSA.Obj.El I) (fun i x => Point (v x)) (internalSpace Dyn) (Space.witness (Flag.space C)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawPointWitnessSpace (v x))
                                  (fun i i_1 => p i_1 ⊔ q i_1) qq48 :)
                             exact Petit.of_knotted qq39 qq50))

theorem rich_inf (hp : Richly p) (hq : Richly q) :
    Richly (fun i => p i ⊓ q i) := by
  have hv := petit_ambient hp
  by_cases w : C.Wealth
  · obtain ⟨_,_,_,rfl⟩ := rich_reps hp
    obtain ⟨_,_,_,rfl⟩ := rich_reps hq
    simp only [← show_inf]
    exact rich_showFlag hv (by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 qi2 _ qi3 qi4 _
                                exact @Flag.rich_inf _ _ _ _ _ _ _ w qi2 qi4))
  · have a := petit_of_not hp w
    have b := petit_of_not hq w
    exact rich_petit hv (by (set_option backward.isDefEq.respectTransparency false in
                             have qq24 := fun (qq1 : NSA.Obj.El I) (qq2 : NSA.Obj.El I) (qq3 : Point (v qq1) ≍ Point (v qq2)) (qq4 : instMinPoint (v qq1) ≍ instMinPoint (v qq2)) (qq5 : p qq1 ≍ p qq2) (qq6 : q qq1 ≍ q qq2) =>
                               have qq22 := (fun (qq7 : Min (Point (v qq1))) (qq8 : Min (Point (v qq1))) (qq9 : qq7 ≍ qq8) => have qq20 := (fun (qq10 : Point (v qq1)) (qq11 : Point (v qq1)) (qq12 : qq10 ≍ qq11) => have qq18 := (fun
                               (qq13 : Point (v qq1)) (qq14 : Point (v qq1)) (qq15 : qq13 ≍ qq14) => have qq16 := (@HEq.refl (Point (v qq1)) (@min (Point (v qq1)) qq7 qq10 qq13) :); (@Eq.ndrec _ qq13 (fun (x31 : Point (v qq1)) => @HEq
                               (Point (v qq1)) (@min (Point (v qq1)) qq7 qq10 qq13) (Point (v qq1)) (@min (Point (v qq1)) qq7 qq10 x31)) qq16 qq14 (eq_of_heq qq15) :) :); (@Eq.ndrec _ _ (fun (x28 : Point (v qq1)) => ∀ (x29 : Point
                               (v qq1)), ∀ (x30 : Point (v qq1)), (x29 ≍ x30) → @HEq (Point (v qq1)) (@min (Point (v qq1)) qq7 qq10 x29) (Point (v qq1)) (@min (Point (v qq1)) qq7 x28 x30)) qq18 _ (eq_of_heq qq12) :) :); (@Eq.ndrec _ _ (fun
                               (self' : Min (Point (v qq1))) => ∀ (x26 : Point (v qq1)), ∀ (x27 : Point (v qq1)), (x26 ≍ x27) → ∀ (x29 : Point (v qq1)), ∀ (x30 : Point (v qq1)), (x29 ≍ x30) → @HEq (Point (v qq1)) (@min (Point
                               (v qq1)) qq7 x26 x29) (Point (v qq1)) (x27 ⊓ x30)) qq20 _ (eq_of_heq qq9) :) :);
                               (@Eq.ndrec (Type 1) (Point (v qq1)) (fun α' => ∀ (self : Min (Point (v qq1))) (self' : Min α'), self ≍ self' → ∀ (a : Point (v qq1)) (a' : α'), a ≍ a' → ∀ (a_1 : Point (v qq1))
                                  (a'_1 : α'), a_1 ≍ a'_1 → a ⊓ a_1 ≍ a' ⊓ a'_1) qq22 (Point (v qq2)) (eq_of_heq qq3) (instMinPoint (v qq1)) (instMinPoint (v qq2)) qq4 (p qq1) (p qq2) qq5 (q qq1) (q qq2) qq6 :)
                             have qq29 := fun (qq25 : NSA.Obj.El I) (qq26 : NSA.Obj.El I) (qq27 : v qq25 ≍ v qq26) => @Eq.ndrec (Chart C g) (v qq25) (fun V' => Point (v qq25) ≍ Point V') (@HEq.refl (Type 1) (Point (v qq25))) (v qq26)
                               (eq_of_heq qq27)
                             have qq30 := RichMeta.Knot.plug (OnKernel.all qq29) (Petit.knotted hv)
                             have qq36 := fun (qq31 : NSA.Obj.El I) (qq32 : NSA.Obj.El I) (qq33 : v qq31 ≍ v qq32) => have qq34 := (@HEq.refl (Min (Point (v qq31))) (instMinPoint (v qq31)) :);
                               (@Eq.ndrec (Chart C g) (v qq31) (fun V' => instMinPoint (v qq31) ≍ instMinPoint V') qq34 (v qq32) (eq_of_heq qq33) :)
                             have qq37 := RichMeta.Knot.plug (OnKernel.all qq36) (Petit.knotted hv)
                             have qq38 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all qq24) qq30) qq37
                             have qq39 := RichMeta.Knot.plug (RichMeta.Knot.plug qq38 (Petit.knotted a)) (Petit.knotted b)
                             have qq50 := fun (qq40 : Probe) => have qq48 := (fun (qq41 : Probe) (qq42 : NSA.Obj.El (Arr qq41.obj qq40.obj)) (qq43 : NSA.Obj.El qq41.obj → NSA.Obj.El I) (qq44 : Plot qq43) => have qq45 := (Plot.app
                               (@legalPoint_inf G g κ C qq41) (Plot.app (Petit.legal hv qq41) qq44) :); have qq46 := (Plot.app qq45 (Plot.app (Petit.legal a qq41) qq44) :); (Plot.app qq46 (Plot.app (Petit.legal b qq41) qq44) :) :);
                               (@plot_fun qq40 (fun i => NSA.Obj.El I) (fun i x => Point (v x)) (internalSpace Dyn) (Space.witness (Flag.space C)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawPointWitnessSpace (v x))
                                  (fun i i_1 => p i_1 ⊓ q i_1) qq48 :)
                             exact Petit.of_knotted qq39 qq50))

theorem rich_smul {a : I → g.R} (ha : Petit a) (hp : Richly p) :
    Richly (fun i => a i • p i) := by
  have hv := petit_ambient hp
  by_cases w : C.Wealth
  · obtain ⟨b,_,m,e⟩ := ha.represent
    obtain ⟨x,hx,n,rfl⟩ := rich_reps hp
    rw [←funext e]
    rw [← funext fun i => (v i).show_scale (n i) (m i) (ma := (v i).up (m i))]
    exact rich_showFlag hv (by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1
                                have q2 := fun (q1 : NSA.Obj.El I) => @up G _ κ C (v q1) _ (m q1)
                                exact @Flag.rich_scale _ _ _ w _ _ _ _ q2 hx qi1))
  · have := petit_of_not hp w
    exact rich_petit hv (by (set_option backward.isDefEq.respectTransparency false in
                             have q29 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : Point (v q1) ≍ Point (v q2)) (q4 : HEq (α := HSMul (Scale.R g) (Point (v q1)) (Point (v q1))) instHSMul (β := HSMul (Scale.R g) (Point (v q2)) (Point
                               (v q2))) instHSMul) (q5 : a q1 ≍ a q2) (q6 : p q1 ≍ p q2) => have q27 := (fun (q7 : Type 1) (q8 : Type 1) (q9 : q7 = q8) => have q25 := (fun (q10 : HSMul (Scale.R g) (Point (v q1)) q7) (q11 : HSMul (Scale.R g)
                               (Point (v q1)) q7) (q12 : q10 ≍ q11) => have q23 := (fun (q13 : Scale.R g) (q14 : Scale.R g) (q15 : q13 = q14) => have q21 := (fun (q16 : Point (v q1)) (q17 : Point (v q1)) (q18 : q16 ≍ q17) =>
                               have q19 := (@HEq.refl q7 (@HSMul.hSMul (Scale.R g) (Point (v q1)) q7 q10 q13 q16) :); (@Eq.ndrec (Point (v q1)) q16 (fun (x33 : Point (v q1)) => @HEq q7 (@HSMul.hSMul (Scale.R g) (Point
                               (v q1)) q7 q10 q13 q16) q7 (@HSMul.hSMul (Scale.R g) (Point (v q1)) q7 q10 q13 x33)) q19 q17 (eq_of_heq q18) :) :); (@Eq.ndrec _ _ (fun (x30 : Scale.R g) => ∀ (x31 : Point (v q1)), ∀ (x32 : Point
                               (v q1)), (x31 ≍ x32) → @HEq q7 (@HSMul.hSMul (Scale.R g) (Point (v q1)) q7 q10 q13 x31) q7 (@HSMul.hSMul (Scale.R g) (Point (v q1)) q7 q10 x30 x32)) q21 _ q15 :) :); (@Eq.ndrec _ _ (fun (self' : HSMul
                               (Scale.R g) (Point (v q1)) q7) => ∀ (x28 : Scale.R g), ∀ (x29 : Scale.R g), (x28 = x29) → ∀ (x31 : Point (v q1)), ∀ (x32 : Point (v q1)), (x31 ≍ x32) → @HEq q7 (@HSMul.hSMul (Scale.R g) (Point
                               (v q1)) q7 q10 x28 x31) q7 (x29 • x32)) q23 _ (eq_of_heq q12) :) :); (@Eq.ndrec _ _ (fun (γ' : Type 1) => ∀ (self : HSMul (Scale.R g) (Point (v q1)) q7), ∀ (self' : HSMul (Scale.R g) (Point
                               (v q1)) γ'), (self ≍ self') → ∀ (x28 : Scale.R g), ∀ (x29 : Scale.R g), (x28 = x29) → ∀ (x31 : Point (v q1)), ∀ (x32 : Point (v q1)), (x31 ≍ x32) → @HEq q7 (@HSMul.hSMul (Scale.R g) (Point
                               (v q1)) q7 self x28 x31) γ' (x29 • x32)) q25 _ q9 :) :); (@Eq.ndrec (Type 1) (Point (v q1)) (fun β' => ∀ (γ γ' : Type 1), γ = γ' → ∀ (self : HSMul (Scale.R g) (Point (v q1)) γ) (self' : HSMul
                                                                                           (Scale.R g) β' γ'), self ≍ self' → ∀ (a a' : Scale.R g), a = a' → ∀ (a_1 : Point (v q1)) (a'_1 : β'), a_1 ≍ a'_1 → a • a_1 ≍ a' • a'_1) q27 (Point
                                                                                           (v q2)) (eq_of_heq q3) (Point (v q1)) (Point (v q2)) (eq_of_heq q3) instHSMul instHSMul q4 (a q1) (a q2) (eq_of_heq q5) (p q1) (p q2) q6 :)
                             have q34 := fun (q30 : NSA.Obj.El I) (q31 : NSA.Obj.El I) (q32 : v q30 ≍ v q31) => @Eq.ndrec (Chart C g) (v q30) (fun V' => Point (v q30) ≍ Point V') (@HEq.refl (Type 1) (Point (v q30))) (v q31) (eq_of_heq q32)
                             have q35 := RichMeta.Knot.plug (OnKernel.all q34) (Petit.knotted hv)
                             have q47 := fun (q36 : NSA.Obj.El I) (q37 : NSA.Obj.El I) (q38 : Point (v q36) ≍ Point (v q37)) (q39 : instSMulRPoint (v q36) ≍ instSMulRPoint (v q37)) => have q45 := (fun (q40 : SMul (Scale.R g) (Point
                               (v q36))) (q41 : SMul (Scale.R g) (Point (v q36))) (q42 : q40 ≍ q41) => have q43 := (@HEq.refl (HSMul (Scale.R g) (Point (v q36)) (Point (v q36))) (@instHSMul (Scale.R g) (Point (v q36)) q40) :); (@Eq.ndrec
                               (SMul (Scale.R g) (Point (v q36))) q40 (fun (x25 : SMul (Scale.R g) (Point (v q36))) => @HEq (HSMul (Scale.R g) (Point (v q36)) (Point (v q36))) (@instHSMul (Scale.R g) (Point (v q36)) q40) (HSMul (Scale.R g)
                               (Point (v q36)) (Point (v q36))) instHSMul) q43 q41 (eq_of_heq q42) :) :);
                               (@Eq.ndrec (Type 1) (Point (v q36)) (fun (β' : Type 1) => ∀ (inst : SMul (Scale.R g) (Point (v q36))) (inst' : SMul (Scale.R g) β'), inst ≍ inst' → HEq (α := HSMul (Scale.R g) (Point (v q36)) (Point
                                  (v q36))) instHSMul (β := HSMul (Scale.R g) β' β') instHSMul) q45 (Point (v q37)) (eq_of_heq q38) (instSMulRPoint (v q36)) (instSMulRPoint (v q37)) q39 :)
                             have q53 := fun (q48 : NSA.Obj.El I) (q49 : NSA.Obj.El I) (q50 : v q48 ≍ v q49) => have q51 := (@HEq.refl (SMul (Scale.R g) (Point (v q48))) (instSMulRPoint (v q48)) :);
                               (@Eq.ndrec (Chart C g) (v q48) (fun V' => instSMulRPoint (v q48) ≍ instSMulRPoint V') q51 (v q49) (eq_of_heq q50) :)
                             have q54 := RichMeta.Knot.plug (OnKernel.all q53) (Petit.knotted hv)
                             have q55 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q47) q35) q54
                             have q56 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q29) q35) q55
                             have q57 := RichMeta.Knot.plug (RichMeta.Knot.plug q56 (Petit.knotted ha)) (Petit.knotted this)
                             have q67 := fun (q58 : Probe) => have q65 := (fun (q59 : Probe) (q60 : NSA.Obj.El (Arr q59.obj q58.obj)) (q61 : NSA.Obj.El q59.obj → NSA.Obj.El I) (q62 : Plot q61) => have q63 := (Plot.app
                               (@legalPoint_smul G g κ C q59) (Plot.app (Petit.legal hv q59) q62) :); (Plot.app (Plot.app q63 (Plot.app (Petit.legal ha q59) q62)) (Plot.app (Petit.legal this q59) q62) :) :);
                               (@plot_fun q58 (fun i => NSA.Obj.El I) (fun i x => Point (v x)) (internalSpace Dyn) (Space.witness (Flag.space C)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawPointWitnessSpace (v x))
                                  (fun i i_1 => a i_1 • p i_1) q65 :)
                             exact Petit.of_knotted q57 q67))

section
variable {I : NSA.Obj} {v : I → C.Chart g} {x : I → G.R}

theorem reward_rel (hv : Petit v) (hx : Reward x) :
    Reward (fun i => (v i).rel (x i)) := by
  simp only [rel, div_eq_mul_inv]
  have hg : Petit (fun i => (v i).unit⁻¹) := by
    change Petit (fun i => Scale.invNZ (v i).unit (v i).pos.ne')
    (set_option backward.isDefEq.respectTransparency false in
     have q12 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : (v q1).unit ≍ (v q2).unit) => have q9 := (fun (q4 : (v q1).unit ≠ 0) (q5 : (v q1).unit ≠ 0) (q6 : q4 ≍ q5) => have q7 := (@HEq.refl (Scale.R G) (Scale.invNZ
       (v q1).unit q4) :); (@Eq.ndrec _ q4 (fun _h' => Scale.invNZ (v q1).unit q4 ≍ Scale.invNZ (v q1).unit _h') q7 q5 (@eq_of_heq _ q4 q5 q6) :) :); have q10 := (RichMeta.Knot.proof (LT.lt.ne' (@pos G κ C g (v q1))) (LT.lt.ne'
       (@pos G κ C g (v q2))) :); (@Eq.ndrec (Scale.R G) ((v q1).unit) (fun x' => ∀ (_h : (v q1).unit ≠ 0) (_h' : x' ≠ 0), _h ≍ _h' → Scale.invNZ (v q1).unit _h ≍ Scale.invNZ x' _h') q9 ((v q2).unit) (eq_of_heq q3) (LT.lt.ne' (@pos G κ C g
                                     (v q1))) (LT.lt.ne' (@pos G κ C g (v q2))) q10 :)
     have q17 := fun (q13 : NSA.Obj.El I) (q14 : NSA.Obj.El I) (q15 : v q13 ≍ v q14) => @Eq.ndrec (Chart C g) (v q13) (fun self' => (v q13).unit ≍ self'.unit) (@HEq.refl (Scale.R G) ((v q13).unit)) (v q14) (eq_of_heq q15)
     have q18 := RichMeta.Knot.plug (OnKernel.all q17) (Petit.knotted hv)
     have q29 := @LT.lt.ne' (Scale.R G) instDistribLatticeOfLinearOrder.toSemilatticeInf.toPreorder
     have q30 := @pos G κ C g
     have q32 := fun (q19 : Probe) => have q28 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q19.obj)) (q22 : NSA.Obj.El q20.obj → NSA.Obj.El I) (q23 : Plot q22) => have q24 := (Plot.app (@legal_unit G g κ C q20) (Plot.app
       (Petit.legal hv q20) q23) :); have q26 := (fun (q25 : NSA.Obj.El q20.obj) => LT.lt.ne' (@pos G κ C g (v (q22 q25))) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_invNZ G q20) q24) q26 (plot_proof q26) :) :);
       (@plot_fun q19 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 =>
          Scale.invNZ (v i_1).unit (q29 (q30 (v i_1)))) q28 :)
     exact Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all q12) q18) q32)
  exact hx.mul_right (by (set_option backward.isDefEq.respectTransparency false in
                          exact Petit.global hg)) (fun i => inv_nonneg.mpr (v i).pos.le)

theorem penalty_rel (hv : Petit v) (hx : Penalty x) :
    Penalty (fun i => (v i).rel (x i)) := by
  simpa only [Penalty,rel,neg_div] using reward_rel hv hx.reward_neg

theorem twoway_rel (hv : Petit v) (hx : TwoWay x) :
    TwoWay (fun i => (v i).rel (x i)) :=
  ⟨reward_rel hv hx.1,penalty_rel hv hx.2⟩

theorem reward_read (hv : Petit v) (hx : Reward x)
    (m : ∀ i, (v i).Small (x i)) :
    Reward (fun i => (v i).read (x i)) := by
  by_cases h : Nonempty I
  · exact (reward_rel hv hx).coarsen (v h.some).le (fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q2 := @Scale.res_approx g (Scale.R.val (rel (v i) (x i)))
                                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                 let q5 := Tropic.Step.one q4
                                                                 let q6 := Scale.R.val (rel (v i) (x i)) - Scale.R.val (read (v i) (x i))
                                                                 have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q5 q6) (@Iff.refl _) (Tropic.Op.impApp _ _ q2 (m i))
                                                                 have q8 := @Iff.mpr _ (¬Tropic.Cmp q4 (Scale.v g) q5 q6) (Iff.refl (¬Grow (Scale.v g) 1 q6)) q7
                                                                 have q9 := fun (q1 : ¬AlmostEq (Scale.v g) (Scale.R.val (rel (v i) (x i))) (Scale.R.val (read (v i) (x i)))) => q1 q8
                                                                 exact Classical.byContradiction q9))
  · rw [show (fun i => (v i).read (x i)) = fun _ => 0 from funext fun i => (h ⟨i⟩).elim]
    (set_option backward.isDefEq.respectTransparency false in
     exact TwoWay.reward (@TwoWay.const g I 0))

theorem penalty_read (hv : Petit v) (hx : Penalty x)
    (m : ∀ i, (v i).Small (x i)) :
    Penalty (fun i => (v i).read (x i)) := by
  by_cases h : Nonempty I
  · exact (penalty_rel hv hx).coarsen (v h.some).le (fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := @Scale.res_approx g (Scale.R.val (rel (v i) (x i)))
                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                  let q5 := Tropic.Step.one q4
                                                                  let q6 := Scale.R.val (rel (v i) (x i)) - Scale.R.val (read (v i) (x i))
                                                                  have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q5 q6) (@Iff.refl _) (Tropic.Op.impApp _ _ q2 (m i))
                                                                  have q8 := @Iff.mpr _ (¬Tropic.Cmp q4 (Scale.v g) q5 q6) (Iff.refl (¬Grow (Scale.v g) 1 q6)) q7
                                                                  have q9 := fun (q1 : ¬AlmostEq (Scale.v g) (Scale.R.val (rel (v i) (x i))) (Scale.R.val (read (v i) (x i)))) => q1 q8
                                                                  exact Classical.byContradiction q9))
  · rw [show (fun i => (v i).read (x i)) = fun _ => 0 from funext fun i => (h ⟨i⟩).elim]
    (set_option backward.isDefEq.respectTransparency false in
     exact TwoWay.penalty (@TwoWay.const g I 0))

theorem twoway_read (hv : Petit v) (hx : TwoWay x)
    (m : ∀ i, (v i).Small (x i)) :
    TwoWay (fun i => (v i).read (x i)) :=
  ⟨reward_read hv hx.1 m,penalty_read hv hx.2 m⟩

theorem reward_read' (hv : Petit v) (hx : Reward x)
    (m : ∀ i, (v i).Small (x i)) :
    Reward (fun i => (v i).read' _ (m i)) :=
  reward_read hv hx m

theorem penalty_read' (hv : Petit v) (hx : Penalty x)
    (m : ∀ i, (v i).Small (x i)) :
    Penalty (fun i => (v i).read' _ (m i)) :=
  penalty_read hv hx m

theorem twoway_read' (hv : Petit v) (hx : TwoWay x)
    (m : ∀ i, (v i).Small (x i)) :
    TwoWay (fun i => (v i).read' _ (m i)) :=
  twoway_read hv hx m

end

theorem twoway_pairing (hp : Richly p) (hq : Richly q) :
    TwoWay (fun i => (v i).pairing (p i) (q i)) := by
  have hv := petit_ambient hp
  by_cases w : C.Wealth
  · obtain ⟨_,_,m,rfl⟩ := rich_reps hp
    obtain ⟨_,_,n,rfl⟩ := rich_reps hq
    simp only [pairing_show]
    exact twoway_read hv (by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 qi3 qi4
                              exact @Flag.twoway_pair _ _ _ w _ _ _ _ qi2 qi4)) (fun i => (v i).small_pair (m i) (n i))
  · have a := petit_of_not hp w
    have b := petit_of_not hq w
    (set_option backward.isDefEq.respectTransparency false in
     have qq17 := fun (qq1 : NSA.Obj.El I) (qq2 : NSA.Obj.El I) (qq3 : v qq1 ≍ v qq2) (qq4 : p qq1 ≍ p qq2) (qq5 : q qq1 ≍ q qq2) => have qq15 := (fun (qq6 : Point (v qq1)) (qq7 : Point (v qq1)) (qq8 : qq6 ≍ qq7) => have qq13 := (fun
       (qq9 : Point (v qq1)) (qq10 : Point (v qq1)) (qq11 : qq9 ≍ qq10) => @Eq.ndrec (Point (v qq1)) qq9 (fun q' => pairing (v qq1) qq6 qq9 ≍ pairing (v qq1) qq6 q') (@HEq.refl (Scale.R g) (pairing (v qq1) qq6 qq9)) qq10
       (eq_of_heq qq11) :); (@Eq.ndrec _ _ (fun p' => ∀ (q q' : Point (v qq1)), q ≍ q' → pairing (v qq1) qq6 q ≍ pairing (v qq1) p' q') qq13 _ (eq_of_heq qq8) :) :);
       (@Eq.ndrec (Chart C g) (v qq1) (fun V' => ∀ (p : Point (v qq1)) (p' : Point V'), p ≍ p' → ∀ (q : Point (v qq1)) (q' : Point V'), q ≍ q' → pairing (v qq1) p q ≍ pairing V' p' q') qq15 (v qq2) (eq_of_heq qq3) (p qq1) (p qq2) qq4
          (q qq1) (q qq2) qq5 :)
     have qq18 := RichMeta.Knot.plug (OnKernel.all qq17) (Petit.knotted hv)
     have qq19 := RichMeta.Knot.plug (RichMeta.Knot.plug qq18 (Petit.knotted a)) (Petit.knotted b)
     have qq30 := fun (qq20 : Probe) => have qq28 := (fun (qq21 : Probe) (qq22 : NSA.Obj.El (Arr qq21.obj qq20.obj)) (qq23 : NSA.Obj.El qq21.obj → NSA.Obj.El I) (qq24 : Plot qq23) => have qq25 := (Plot.app (@legalPoint_pairing G g κ C qq21)
       (Plot.app (Petit.legal hv qq21) qq24) :); have qq26 := (Plot.app qq25 (Plot.app (Petit.legal a qq21) qq24) :); (Plot.app qq26 (Plot.app (Petit.legal b qq21) qq24) :) :);
       (@plot_fun qq20 (fun i => NSA.Obj.El I) (fun i x => Scale.R g) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn g) (fun i i_1 => pairing
          (v i_1) (p i_1) (q i_1)) qq28 :)
     exact Global.twoWay (Petit.global (Petit.of_knotted qq19 qq30)))

end OAI.NumberTheory.RankCircuits.HX.Chart
