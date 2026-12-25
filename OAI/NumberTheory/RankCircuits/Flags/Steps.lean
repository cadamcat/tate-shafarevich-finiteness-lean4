-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Cell
public import OAI.NumberTheory.RankCircuits.Flags.Lift

/-!
# Flags on a grain
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G}

namespace NSA.Grain

theorem lineInt_cells (s : Grain G) (f : ℝˢ → G.R) (l : Legal f) :
    lineInt (ma := by (set_option backward.isDefEq.respectTransparency false in
            have q2 := fun (q1 : ¬Scale.Mod G (lo s)) => q1 (@lo_mod G s)
            exact Classical.byContradiction q2)) (mb := by (set_option backward.isDefEq.respectTransparency false in
            have q2 := fun (q1 : ¬Scale.Mod G (hi s)) => q1 (@hi_mod G s)
            exact Classical.byContradiction q2)) s.lo s.hi f = Scale.sum (fun i => lineInt (ma := by (set_option backward.isDefEq.respectTransparency false in
                                                                                           let q2 := left s i
                                                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                           let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                           let q6 := Tropic.Step.one q5
                                                                                           have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                                           let q10 := Tropic.Step.two q5
                                                                                           let q11 := Tropic.Op.sub q5 (right s i) (hi s)
                                                                                           let q12 := Tropic.Op.sub q5 (right s i) q2
                                                                                           let q13 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2
                                                                                                                              (fun h => lo s) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 (lo s) q2) fun h =>
                                                                                             q12) (Tropic.fork q5 6 (fun h => right s i) fun h => hi s)) }
                                                                                           have q14 := Tropic.spot_intro q5 q13 6 (right s i) 15 rfl rfl
                                                                                           have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 5 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) _ _ q14
                                                                                             (Tropic.Op.subRow q5 (right s i) q2)
                                                                                           have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 7 (hi s) 15 rfl rfl) _ _ q14
                                                                                             (Tropic.Op.subRow q5 (right s i) (hi s))
                                                                                           have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                                                           have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 15 rfl rfl) q2 _
                                                                                             (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ q17
                                                                                           have q21 := Tropic.spot_intro q5 q13 4 (Tropic.Op.sub q5 (lo s) q2) 15 rfl rfl
                                                                                           have q22 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (lo s) q2)) (Tropic.Op.leSub q5 (lo s) q2) (@And.left _ _ (@cell_bounds G s i))
                                                                                           have q25 := fun (q23 : ¬Tropic.Good q5 true false q12) => Iff.mp (Tropic.Op.ltNot q5 q2 (right s i)) (And.left (@And.right _ _ (@cell_bounds G s i)))
                                                                                             (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 q12 q23))
                                                                                           have q26 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q13 5 q12 15 rfl rfl) (Classical.byContradiction q25)
                                                                                           have q41 := fun (q38 : Tropic.Good q5 false false q12) => have q39 := (@Iff.mpr _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 (right s i) q2)
                                                                                             (Tropic.Step.of_zero _ _ true q38) :); (Iff.mp (Tropic.Op.ltNot q5 q2 (right s i)) (And.left (@And.right _ _ (@cell_bounds G s i))) q39 :)
                                                                                           have q67 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 (right s i) (hi s)) (And.right (@And.right _ _ (@cell_bounds G s i)))
                                                                                           have q78 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q13 3 q11 15 rfl rfl) q67
                                                                                           have q83 := fun (q81 : Tropic.Good q5 true true q12) => Iff.mp (Tropic.Op.ltNot q5 q2 (right s i)) (And.left (@And.right _ _ (@cell_bounds G s i)))
                                                                                             (@Iff.mpr _ _ (Tropic.Op.leSub q5 (right s i) q2) q81)
                                                                                           have q113 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                                                                           have q115 := fun (q1 : ¬Scale.Mod G q2) => have q33 := (fun (q28 : Tropic.Cmp q5 q10 q2 (hi s)) => have q29 := (Tropic.Step.cmp_link _ _ _ _ q28
                                                                                             (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 7 (hi s) 15 rfl rfl) _ _
                                                                                             (Tropic.spot_intro q5 q13 0 q6 15 rfl rfl) (@hi_mod G s) q29 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                             (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 7 (hi s) 15 rfl rfl) q28 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1)
                                                                                             (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 15 rfl rfl) _ _
                                                                                             (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q30 _ q31) (@Tropic.checked q5 q13 _ 15 rfl rfl) :);
                                                                                             (Tropic.Mag.finish _ _ q32 :) :); have q50 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q13 7 (hi s) 15 rfl rfl) q33 :);
                                                                                             have q74 := (fun (q35 : Tropic.Promo q5 false q12 (lo s)) => have q42 := (Tropic.Step.cmp_link _ q10 _ _
                                                                                             (Tropic.Step.promo_cmp _ _ _ _ q35) q41 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 (lo s) 15 rfl rfl) _ _
                                                                                             (Tropic.spot_intro q5 q13 0 q6 15 rfl rfl) (@lo_mod G s) q42 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q47 := (fun
                                                                                             (q45 : Tropic.Cmp q5 q10 q2 q12) => have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 15 rfl rfl) _ _
                                                                                             (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q1 q8 _ (@Tropic.Mag.plus q5 q13 _ _ q43 _ (@Tropic.Mag.plus q5 q13 _ _
                                                                                             (@Tropic.Mag.weak q5 q13 _ q10 q12 _ (Tropic.spot_intro q5 q13 5 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 (lo s) 15 rfl rfl)
                                                                                             (Tropic.Step.promo_cmp _ _ _ _ q35) q41 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q13 _ q10 q2 _
                                                                                             (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 5 q12 15 rfl rfl) q45 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1)
                                                                                             (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :);
                                                                                             have q48 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 5 q12 15 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _
                                                                                             (@Tropic.Lin.ofZero q5 q13 _ q2 _ q17) (Tropic.Pack.spot (Nat.pow 15 5)) q48 :); have q54 := (fun (q44 : ¬Tropic.Cmp q5 q10 q2 q11) =>
                                                                                             have q51 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q13 3 q11 15 rfl rfl) q44 :); have q52 := (Tropic.Lin.plus _ _ _ _
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q51 :);
                                                                                             (Tropic.Lin.finish q5 q13 false q2 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
                                                                                             (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                             (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) 0
                                                                                             (@Tropic.checked q5 q13 _ 15 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                             (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q11 15 rfl rfl) (Classical.byContradiction q54) (Tropic.Step.cmp_z q5
                                                                                             (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54)
                                                                                             (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q60 := (fun (q37 : Tropic.Cmp q5 q10 q11 (lo s)) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                             (Tropic.spot_intro q5 q13 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 (lo s) 15 rfl rfl) q37 q56 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                                                             have q58 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q55 _ q57) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                             (Tropic.spot_intro q5 q13 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q1 q8 _ q58 (@Tropic.checked q5 q13 _ 15 rfl rfl) :);
                                                                                             (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q13 2 (lo s) 15 rfl rfl) q60 :);
                                                                                             have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q18) (Tropic.Pack.spot (Nat.pow 15 2)) q61 :); have q69 := (fun
                                                                                             (q66 : Tropic.Good q5 true false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1)
                                                                                             (Tropic.Step.sign_zero _ _ q66 q67) :); have q71 := (fun (q36 : ¬Tropic.Promo q5 true q11 (hi s)) => have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                             (Tropic.spot_intro q5 q13 7 (hi s) 15 rfl rfl) q36 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q26 (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 15 7))) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))
                                                                                             (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q21 q22) _ q64 :); (Tropic.Lin.finish q5 q13 true q11 false (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                             (Tropic.spot_intro q5 q13 3 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q62 _ q65) 0 (@Tropic.checked q5 q13 _ 15 rfl rfl) q69 :) :); have q72 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                             (Classical.byContradiction q71) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 7 (hi s) 15 rfl rfl) _ _
                                                                                             (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q33 (Tropic.Step.cmp_link _ q10 _ _ q72 q56) _ (@Tropic.Mag.plus q5 q13 q10 _
                                                                                             (@Tropic.Mag.weak q5 q13 q10 q10 q2 _ (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 3 q11 15 rfl rfl)
                                                                                             (Classical.byContradiction q54) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.rootMark q5 q10)) _ (@Tropic.Mag.weak q5 q13 q10 q10 q11 _
                                                                                             (Tropic.spot_intro q5 q13 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 7 (hi s) 15 rfl rfl) q72 q56 (@Tropic.Mag.rootMark q5 q10)))
                                                                                             (@Tropic.checked q5 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :) :); have q75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                             (Tropic.spot_intro q5 q13 2 (lo s) 15 rfl rfl) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q12 _ q18)
                                                                                             (Tropic.Pack.spot (Nat.pow 15 2)) q75 :); have q85 := (fun (q34 : ¬Tropic.Promo q5 true q12 (hi s)) =>
                                                                                             have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 7 (hi s) 15 rfl rfl) q34 :); have q79 := (Tropic.Lin.plus _ _ _ _
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q78 :);
                                                                                             have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q21 q22) _ q79 :);
                                                                                             (Tropic.Lin.finish q5 q13 true q12 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q13 5 q12 15 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot
                                                                                             (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q80) 0
                                                                                             (@Tropic.checked q5 q13 _ 15 rfl rfl) q83 :) :); have q86 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q85) :); have q90 := (fun
                                                                                             (q88 : Tropic.Cmp q5 q10 q2 q12) => have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 7 (hi s) 15 rfl rfl) _ _
                                                                                             (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q33 (Tropic.Step.cmp_link _ q10 _ _ q86 q41) _ (@Tropic.Mag.plus q5 q13 q10 _
                                                                                             (@Tropic.Mag.weak q5 q13 q10 q10 q12 _ (Tropic.spot_intro q5 q13 5 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 7 (hi s) 15 rfl rfl) q86 q41
                                                                                             (@Tropic.Mag.rootMark q5 q10)) _ (@Tropic.Mag.weak q5 q13 q10 q10 q2 _ (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q12 _
                                                                                             (Tropic.spot_intro q5 q13 5 q12 15 rfl rfl) q88 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.rootMark q5 q10)))
                                                                                             (@Tropic.checked q5 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                             (Tropic.spot_intro q5 q13 5 q12 15 rfl rfl) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q2 _ q17) (Tropic.Pack.spot
                                                                                             (Nat.pow 15 5)) q91 :); have q96 := (fun (q87 : ¬Tropic.Cmp q5 q10 q2 q11) => have q93 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                             (Tropic.spot_intro q5 q13 3 q11 15 rfl rfl) q87 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q50
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q93 :); (Tropic.Lin.finish q5 q13 false q2 true (Tropic.Pack.spot (Nat.pow 15 1))
                                                                                             (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 6))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q94) 0 (@Tropic.checked q5 q13 _ 15 rfl rfl) (Tropic.Step.cmp_z q5
                                                                                             (Scale.v G) q2 q6 q1) :) :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) _ _
                                                                                             (Tropic.spot_intro q5 q13 3 q11 15 rfl rfl) (Classical.byContradiction q96) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1)
                                                                                             (Tropic.Mag.rootMark q5 q10) :); have q98 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q96) (Tropic.Step.cmp_z q5
                                                                                             (Scale.v G) q2 q6 q1) :); have q101 := (fun (q27 : Tropic.Promo q5 true q11 (hi s)) => have q99 := (Tropic.Mag.weak _ _ _ q10 _ _
                                                                                             (Tropic.spot_intro q5 q13 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 7 (hi s) 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q27) q98
                                                                                             (Tropic.Mag.rootMark q5 q10) :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 7 (hi s) 15 rfl rfl) _ _
                                                                                             (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q33 (Tropic.Step.cmp_link _ q10 _ _ q86 q41) _ (Tropic.Mag.plus _ _ _ _ q97 _ q99)
                                                                                             (@Tropic.checked q5 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q100 :) :); have q102 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                             (Tropic.spot_intro q5 q13 7 (hi s) 15 rfl rfl) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q26
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q21 q22) _ q103 :); have q107 := (fun (q105 : Tropic.Good q5 true false q11) =>
                                                                                             Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q96) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Step.sign_zero _ _ q105 q67) :);
                                                                                             have q109 := (fun (q9 : ¬Tropic.Cmp q5 q10 q11 (lo s)) => have q19 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q13 2
                                                                                             (lo s) 15 rfl rfl) q9 :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q18) (Tropic.Pack.spot (Nat.pow 15 2)) q19 :);
                                                                                             (Tropic.Lin.finish q5 q13 true q11 false (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q5 _ 3 q11 15 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot
                                                                                             (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q104) 0 (@Tropic.checked q5 q13 _ 15 rfl rfl) q107 :) :);
                                                                                             have q110 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q109) q98 :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                             (Tropic.spot_intro q5 q13 2 (lo s) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 15 rfl rfl) (@lo_mod G s) q110 (Tropic.Mag.rootMark q5
                                                                                             (Scale.v G)) :); have q112 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q10 q2 _
                                                                                             (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 3 q11 15 rfl rfl) (Classical.byContradiction q96) (Tropic.Step.cmp_z q5
                                                                                             (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q13 _ q10 q11 _ (Tropic.spot_intro q5 q13 3 q11 15 rfl rfl) _ _
                                                                                             (Tropic.spot_intro q5 q13 2 (lo s) 15 rfl rfl) (Classical.byContradiction q109) q98 (Tropic.Mag.twoMark q5 (Scale.v G)))) :);
                                                                                             have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 15 rfl rfl) _ _
                                                                                             (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q1 q8 _ q112 q113 :); (Tropic.Mag.finish _ _ q114 :)
                                                                                           exact Classical.byContradiction q115)) (mb := by (set_option backward.isDefEq.respectTransparency false in
                                                                                           let q2 := right s i
                                                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                           let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                           let q6 := Tropic.Step.two q5
                                                                                           let q8 := Tropic.Step.one q5
                                                                                           have q10 := fun (q7 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                                                                           let q12 := Tropic.Op.sub q5 q2 (hi s)
                                                                                           let q13 := Tropic.Op.sub q5 q2 (left s i)
                                                                                           have q14 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q2)
                                                                                                                                 (Tropic.fork q5 2 (fun h => q12) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5
                                                                                             (lo s) (left s i)) fun h => left s i) (Tropic.fork q5 6 (fun h => lo s) fun h => q13)) }) 0 (hi s) 15 rfl rfl
                                                                                           have q15 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q2)
                                                                                                                                 (Tropic.fork q5 2 (fun h => q12) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5
                                                                                             (lo s) (left s i)) fun h => left s i) (Tropic.fork q5 6 (fun h => lo s) fun h => q13)) }) 3 q8 15 rfl rfl
                                                                                           have q18 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q2)
                                                                                                                                 (Tropic.fork q5 2 (fun h => q12) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5
                                                                                             (lo s) (left s i)) fun h => left s i) (Tropic.fork q5 6 (fun h => lo s) fun h => q13)) }) 1 q2 15 rfl rfl
                                                                                           have q19 := Tropic.checked q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q2)
                                                                                                                              (Tropic.fork q5 2 (fun h => q12) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5
                                                                                             (lo s) (left s i)) fun h => left s i) (Tropic.fork q5 6 (fun h => lo s) fun h => q13)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 1)))))) 15 rfl rfl
                                                                                           have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q13 _ (@Tropic.spot_intro q5 _ 7 q13 15 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro q5 _ 5 _ 15 rfl rfl) q2 _ q18 (@Tropic.Op.subRow q5 q2 _))) _ (@Tropic.Lin.radd q5 _ q12 _
                                                                                             (@Tropic.spot_intro q5 _ 2 q12 15 rfl rfl) _ _ q14 q2 _ q18 (@Tropic.Op.subRow q5 q2 _))
                                                                                           have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 15 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro q5 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ q23
                                                                                           have q27 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q12 _
                                                                                             (@Tropic.spot_intro q5 _ 2 q12 15 rfl rfl) _ _ q14 q2 _ q18 (@Tropic.Op.subRow q5 q2 _)))
                                                                                           have q28 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q2)
                                                                                                                                 (Tropic.fork q5 2 (fun h => q12) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5
                                                                                             (lo s) (left s i)) fun h => left s i) (Tropic.fork q5 6 (fun h => lo s) fun h => q13)) }) 2 q12 15 rfl rfl
                                                                                           have q38 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q2)
                                                                                                                                 (Tropic.fork q5 2 (fun h => q12) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5
                                                                                             (lo s) (left s i)) fun h => left s i) (Tropic.fork q5 6 (fun h => lo s) fun h => q13)) }) 6 (lo s) 15 rfl rfl
                                                                                           have q40 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q2)
                                                                                                                                 (Tropic.fork q5 2 (fun h => q12) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5
                                                                                             (lo s) (left s i)) fun h => left s i) (Tropic.fork q5 6 (fun h => lo s) fun h => q13)) }) 4 (Tropic.Op.sub q5 (lo s) (left s i)) 15 rfl rfl
                                                                                           have q41 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (lo s) (left s i))) (Tropic.Op.leSub q5 (lo s) (left s i)) (@And.left _ _
                                                                                             (@cell_bounds G s i))
                                                                                           have q44 := fun (q42 : ¬Tropic.Good q5 true false q13) => Iff.mp (Tropic.Op.ltNot q5 (left s i) q2) (And.left (@And.right _ _ (@cell_bounds G s i)))
                                                                                             (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 _) (@Tropic.Step.sign_cover q5 q13 q42))
                                                                                           have q45 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q2)
                                                                                                                                 (Tropic.fork q5 2 (fun h => q12) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5
                                                                                             (lo s) (left s i)) fun h => left s i) (Tropic.fork q5 6 (fun h => lo s) fun h => q13)) }) 7 q13 15 rfl rfl
                                                                                           have q46 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q45 (Classical.byContradiction q44)
                                                                                           have q50 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q2 (hi s)) (And.right (@And.right _ _ (@cell_bounds G s i)))
                                                                                           have q57 := Tropic.checked q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q2)
                                                                                                                              (Tropic.fork q5 2 (fun h => q12) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5
                                                                                             (lo s) (left s i)) fun h => left s i) (Tropic.fork q5 6 (fun h => lo s) fun h => q13)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 2)))))) 15 rfl rfl
                                                                                           have q59 := fun (q1 : ¬Scale.Mod G q2) => have q21 := (fun (q3 : Tropic.Cmp q5 q6 q2 (hi s)) => have q11 := (Tropic.Step.cmp_link _ _ _ _ q3
                                                                                             (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :); have q16 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q15 (@hi_mod G s) q11 (Tropic.Mag.rootMark q5
                                                                                             (Scale.v G)) :); have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) _ _ q14 q3 (Tropic.Step.cmp_z q5
                                                                                             (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q18 q1 q10 _
                                                                                             (Tropic.Mag.plus _ _ _ _ q16 _ q17) q19 :); (Tropic.Mag.finish _ _ q20 :) :); have q31 := (fun (q26 : ¬Tropic.Cmp q5 q6 q2 q12) =>
                                                                                             have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q21) (Tropic.Pack.spot
                                                                                             (Nat.pow 15 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q28 q26) :); (Tropic.Lin.finish _ _ _ _ false _ q18 _
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q27 _ q29) 0 (@Tropic.checked q5 _ _ 15 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :) :);
                                                                                             have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :); have q37 := (fun
                                                                                             (q25 : Tropic.Promo q5 false q12 (lo s)) => have q33 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q25) q32 :);
                                                                                             have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 6 _ 15 rfl rfl) _ _ q15 (@lo_mod G s) q33 (Tropic.Mag.rootMark q5
                                                                                             (Scale.v G)) :); have q35 := (Tropic.Mag.plus _ _ _ _ q34 _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.weak q5 _ _ q6 q2 _ q18 q12 _ q28
                                                                                             (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (Scale.v G))) _
                                                                                             (@Tropic.Mag.weak q5 _ _ q6 q12 _ q28 _ _ (@Tropic.spot_intro q5 _ 6 _ 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q25) q32 (Tropic.Mag.twoMark q5
                                                                                             (Scale.v G)))) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q18 q1 q10 _ q35 (@Tropic.checked q5 _ _ 15 rfl rfl) :);
                                                                                             (Tropic.Mag.finish _ _ q36 :) :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q24) (Tropic.Pack.spot (Nat.pow 15 6))
                                                                                             (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q37) :); have q52 := (fun (q49 : Tropic.Good q5 true false q12) => Tropic.Step.cmp_link _ _ _ _
                                                                                             (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Step.sign_zero _ _ q49 q50) :); have q54 := (fun
                                                                                             (q22 : ¬Tropic.Promo q5 true q12 (hi s)) => have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) q46 (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 15 0))) (@Tropic.Lin.ofNotPromo q5 _ q12 _ _ _ q14 q22) :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q40 q41) _ q47 :); (Tropic.Lin.finish q5
                                                                                             ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q2) (Tropic.fork q5 2 (fun h => q12) fun h =>
                                                                                                  q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 (lo s) (left s i)) fun h => left s i) (Tropic.fork q5 6 (fun h => lo s)
                                                                                             fun h => q13)) }) true q12 false (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q5 _ 2 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
                                                                                             (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 6)))
                                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 15 0)))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q48) 0 (@Tropic.checked q5 _ _ 15 rfl rfl) q52 :) :);
                                                                                             have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :); have q56 := (Tropic.Mag.plus _ _ _ _
                                                                                             (@Tropic.Mag.weak q5 _ q6 q6 q2 _ q18 q12 _ q28 (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1)
                                                                                             (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 _ q6 q6 q12 _ q28 _ _ q14 q55 q32 (@Tropic.Mag.rootMark q5 q6)) :);
                                                                                             have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q18 q21 (Tropic.Step.cmp_link _ q6 _ _ q55 q32) _ q56 q57 :); (Tropic.Mag.finish _ _ q58 :)
                                                                                           exact Classical.byContradiction q59)) (s.left i) (s.right i) f) := by
  classical
  (suffices q0 : ∀ (t : Obj.El (fixed ℝ)), @Eq (Scale.R G) (if lo s < t ∧ t ≤ hi s then f t else 0) (@reval (cell s) G (@HMeasure.count (cell s) (@HFinset.univ (cell s) (Scale.small_hFinite G (cell s)))) (@Scale.instModMassCountOfLight
     (cell s) G (@HFinset.univ (cell s) (Scale.small_hFinite G (cell s))) Scale.sum._proof_1) (fun i => if left s i < t ∧ t ≤ right s i then f t else 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := fun (q1 : ¬Scale.Mod G (lo s)) => q1 (@lo_mod G s)
      have q4 := fun (q3 : ¬Scale.Mod G (hi s)) => q3 (@hi_mod G s)
      have q6 := lineInt_layer _ _ _ (Classical.byContradiction q2) (Classical.byContradiction q4) (fun (q5 : Probe) => l q5)
      have q7 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ (@instSmallCell G s))
      let q9 := cell s
      have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
      let q15 := Tropic.Step.one q14
      have q17 := fun (q12 : Tropic.Good q14 false false q15) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
      let q19 := Tropic.Step.two q14
      let q22 := fun (h : ℕ) => q15
      let q23 := fun (h : ℕ) => lo s
      let q29 := fun (h : ℕ) => hi s
      have q292 := fun (q180 : Obj.El q9) => have q183 := (Tropic.Op.subRow q14 (right s q180) (left s q180) :); have q184 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) 5 (Tropic.Op.sub q14 (right s q180) (left s q180)) 15 rfl rfl :);
        have q185 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5
        (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) 1 (left s q180) 15 rfl rfl :);
        have q186 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5
        (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) 6 (right s q180) 15 rfl rfl :);
        have q187 := (Tropic.Lin.radd _ _ _ _ q184 _ _ q185 _ _ q186 q183 :); have q188 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q14 _ 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 7 _ 15 rfl rfl) _ _ q186 (Tropic.Op.subRow q14
        (right s q180) (hi s)) :); have q189 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q187) _ q188 :); have q190 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 4 _ 15 rfl rfl) _ _
        (@Tropic.spot_intro q14 _ 1 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) (@Tropic.Op.subRow q14 _ _)) _ q189 :); have q191 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub q14 (right s q180) (hi s)) _ q190 :);
        have q192 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5
        (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) 2 (lo s) 15 rfl rfl :);
        have q195 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5
        (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) 4 (Tropic.Op.sub q14 (lo s)
        (left s q180)) 15 rfl rfl :); have q196 := (@Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (lo s) (left s q180))) (Tropic.Op.leSub q14 (lo s) (left s q180)) (@And.left _ _ (@cell_bounds G s q180)) :);
        have q197 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q14 (right s q180) (hi s)) _ _ _ q195 q196 :); have q199 := (And.left (@And.right _ _ (@cell_bounds G s q180)) :); have q201 := (fun (q198 : ¬Tropic.Good q14 true false
        (Tropic.Op.sub q14 (right s q180) (left s q180))) => Iff.mp (Tropic.Op.ltNot q14 (left s q180) (right s q180)) q199 (@Iff.mpr _ _ (@Tropic.Op.leSub q14 _ _) (@Tropic.Step.sign_cover q14 _ q198)) :);
        have q202 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q14 (right s q180) (hi s)) _ _ _ q184 (Classical.byContradiction q201) :); have q206 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) 7 (hi s) 15 rfl rfl :); have q207 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) 0 q15 15 rfl rfl :); have q219 := (fun (q216 : Tropic.Good q14 false false
        (Tropic.Op.sub q14 (right s q180) (left s q180))) => have q217 := (@Iff.mpr _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (right s q180) (left s q180))) (Tropic.Op.leSub q14 (right s q180) (left s q180))
        (@Tropic.Step.of_zero q14 _ _ q216) :); (Iff.mp (Tropic.Op.ltNot q14 (left s q180) (right s q180)) q199 q217 :) :); have q230 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) 3 (Tropic.Op.sub q14 (right s q180) (hi s)) 15 rfl rfl :); have q244 := (And.right
        (@And.right _ _ (@cell_bounds G s q180)) :); have q245 := (@Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.Op.leSub q14 (right s q180) (hi s)) q244 :); have q255 := (Tropic.Lin.ofGood _ _ _
        (Tropic.Op.sub q14 (right s q180) (left s q180)) _ _ _ q195 q196 :); have q260 := (fun (q258 : Tropic.Good q14 true true (Tropic.Op.sub q14 (right s q180) (left s q180))) => Iff.mp (Tropic.Op.ltNot q14 (left s q180)
        (right s q180)) q199 (@Iff.mpr _ _ (Tropic.Op.leSub q14 (right s q180) (left s q180)) q258) :); have q289 := (Tropic.checked q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl :); have q291 := (fun (q181 : ¬Scale.Mod G
        (left s q180)) => have q205 := (Tropic.Step.cmp_z q14 (Scale.v G) (left s q180) q15 q181 :); have q211 := (fun (q204 : Tropic.Cmp q14 q19 (left s q180) (hi s)) => have q208 := (Tropic.Mag.weak _ _ _ _ _ _ q206 _ _ q207 (@hi_mod G s)
        (Tropic.Step.cmp_link _ _ _ _ q204 q205) (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q209 := (Tropic.Mag.weak _ _ _ _ _ _ q185 _ _ q206 q204 q205 (Tropic.Mag.twoMark q14 (Scale.v G)) :);
        have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 0 q15 15 rfl rfl) _ _ q185 q181 q17 _ (Tropic.Mag.plus _ _ _ _ q208 _ q209) (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q210 :) :);
        have q229 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q206 q211 :); have q253 := (fun (q213 : Tropic.Promo q14 false (Tropic.Op.sub q14 (right s q180) (left s q180)) (lo s)) => have q220 := (Tropic.Step.cmp_link _ q19 _ _
        (@Tropic.Step.promo_cmp q14 _ _ _ q213) q219 :); have q221 := (Tropic.Mag.weak _ _ _ _ _ _ q192 _ _ q207 (@lo_mod G s) q220 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q226 := (fun (q223 : Tropic.Cmp q14 q19 (left s q180)
        (Tropic.Op.sub q14 (right s q180) (left s q180))) => have q224 := (Tropic.Mag.plus _ _ _ _ q221 _ (@Tropic.Mag.plus q14 _ _ _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q184 _ _ q192 (@Tropic.Step.promo_cmp q14 _ _ _ q213) q219
        (Tropic.Mag.twoMark q14 (Scale.v G))) _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q185 _ _ q184 q223 q205 (Tropic.Mag.twoMark q14 (Scale.v G)))) :); have q225 := (Tropic.Mag.forceOut _ _ _ _ _ _ q207 _ _ q185 q181 q17 _ q224
        (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q225 :) :); have q227 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q184 q226 :); have q228 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 _ _ _ _ q189)
        (Tropic.Pack.spot (Nat.pow 15 5)) q227 :); have q234 := (fun (q222 : ¬Tropic.Cmp q14 q19 (left s q180) (Tropic.Op.sub q14 (right s q180) (hi s))) => have q231 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q230 q222 :);
        have q232 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q229 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q231 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) false (left s q180) true (Tropic.Pack.spot (Nat.pow 15 1)) q185 (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q228 _ q232) 0 (@Tropic.checked q14 _ _ 15 rfl rfl) q205 :) :); have q235 := (Tropic.Mag.weak _ _ _ _ _ _ q185 _ _
        (@Tropic.spot_intro q14 _ 3 _ 15 rfl rfl) (Classical.byContradiction q234) q205 (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q238 := (fun (q215 : Tropic.Cmp q14 q19 (Tropic.Op.sub q14 (right s q180) (hi s)) (lo s)) =>
        have q236 := (Tropic.Mag.plus _ _ _ _ q235 _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q230 _ _ q192 q215 (@Tropic.Step.cmp_link q14 q19 _ _ (Classical.byContradiction q234) q205) (Tropic.Mag.twoMark q14 (Scale.v G))) :);
        have q237 := (Tropic.Mag.forceOut _ _ _ _ _ _ q207 _ _ q185 q181 q17 _ (Tropic.Mag.plus _ _ _ _ q221 _ q236) (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q237 :) :);
        have q239 := (Tropic.Lin.ofSmall _ _ true _ false _ _ q192 q238 :); have q240 := (Tropic.Lin.plus _ _ _ _ _ q191 (Tropic.Pack.spot (Nat.pow 15 2)) q239 :); have q247 := (fun (q243 : Tropic.Good q14 true false (Tropic.Op.sub q14
        (right s q180) (hi s))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q234) q205 (Tropic.Step.sign_zero _ _ q243 q245) :); have q249 := (fun (q214 : ¬Tropic.Promo q14 true (Tropic.Op.sub q14 (right s q180) (hi s))
        (hi s)) => have q241 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q202 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (@Tropic.Lin.ofNotPromo q14 _ _ _ _ _ q206 q214) :); have q242 := (Tropic.Lin.plus _ _ _ _
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q197 _ q241 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) true (Tropic.Op.sub q14 (right s q180) (hi s)) false (Tropic.Pack.spot
        (Nat.pow 15 3)) (@Tropic.spot_intro q14 _ 3 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q240 _ q242) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q247 :) :); have q250 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q249) :); have q251 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q234) q205 :);
        have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ q185 q211 (Tropic.Step.cmp_link _ q19 _ _ q250 q251) _ (@Tropic.Mag.plus q14 _ q19 _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q185 _ _ q230 (Classical.byContradiction q234) q205
        (Tropic.Mag.rootMark q14 q19)) _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q230 _ _ q206 q250 q251 (Tropic.Mag.rootMark q14 q19))) (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q252 :) :);
        have q254 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 _ _ _ _ q190) (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q192 q253) :); have q262 := (fun (q212 : ¬Tropic.Promo q14 true (Tropic.Op.sub q14
        (right s q180) (left s q180)) (hi s)) => have q256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (@Tropic.Lin.ofNotPromo q14 _ _ _ _ _ q206 q212) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 3))) (@Tropic.Lin.ofGood q14 _ _ _ _ _ _ q230 q245) :); have q257 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q255 _ q256 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) true (Tropic.Op.sub q14 (right s q180) (left s q180)) true (Tropic.Pack.spot
        (Nat.pow 15 5)) q184 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Lin.plus _ _ _ _ _ q254 _ q257) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q260 :) :); have q263 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q262) :); have q267 := (fun (q265 : Tropic.Cmp q14 q19 (left s q180) (Tropic.Op.sub q14 (right s q180)
        (left s q180))) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q14 _ q19 q19 _ _ q206 _ _ q185 q211 (Tropic.Step.cmp_link _ q19 _ _ q263 q219) _ (@Tropic.Mag.plus q14 _ q19 _
        (@Tropic.Mag.weak q14 _ q19 q19 _ _ q184 _ _ q206 q263 q219 (Tropic.Mag.rootMark q14 q19)) _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q185 _ _ q184 q265 q205 (Tropic.Mag.rootMark q14 q19))) (@Tropic.checked q14 _ _ 15 rfl rfl)) :);
        have q268 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q184 q267 :); have q269 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 _ _ _ _ q189) (Tropic.Pack.spot (Nat.pow 15 5)) q268 :); have q273 := (fun
        (q264 : ¬Tropic.Cmp q14 q19 (left s q180) (Tropic.Op.sub q14 (right s q180) (hi s))) => have q270 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q230 q264 :); have q271 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 7))) q229 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q270 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) false (left s q180) true (Tropic.Pack.spot (Nat.pow 15 1)) q185 (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q269 _ q271) 0 (@Tropic.checked q14 _ _ 15 rfl rfl) q205 :) :); have q274 := (Tropic.Mag.weak _ _ _ _ _ _ q185 _ _ q230
        (Classical.byContradiction q273) q205 (Tropic.Mag.rootMark q14 q19) :); have q277 := (fun (q203 : Tropic.Promo q14 true (Tropic.Op.sub q14 (right s q180) (hi s)) (hi s)) => have q275 := (Tropic.Mag.plus _ _ _ _ q274 _
        (@Tropic.Mag.weak q14 _ q19 q19 _ _ q230 _ _ q206 (@Tropic.Step.promo_cmp q14 _ _ _ q203) (@Tropic.Step.cmp_link q14 q19 _ _ (Classical.byContradiction q273) q205) (Tropic.Mag.rootMark q14 q19)) :);
        have q276 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 7 _ 15 rfl rfl) _ _ q185 q211 (Tropic.Step.cmp_link _ q19 _ _ q263 q219) _ q275 (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q276 :) :);
        have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q202 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q206 q277) :); have q279 := (Tropic.Lin.plus _ _ _ _
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q197 _ q278 :); have q282 := (fun (q280 : Tropic.Good q14 true false (Tropic.Op.sub q14 (right s q180) (hi s))) => Tropic.Step.cmp_link _ _ _ _
        (Classical.byContradiction q273) q205 (Tropic.Step.sign_zero _ _ q280 q245) :); have q284 := (fun (q182 : ¬Tropic.Cmp q14 q19 (Tropic.Op.sub q14 (right s q180) (hi s)) (lo s)) =>
        have q193 := (Tropic.Lin.ofSmall _ _ true _ false _ _ q192 q182 :); have q194 := (Tropic.Lin.plus _ _ _ _ _ q191 (Tropic.Pack.spot (Nat.pow 15 2)) q193 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q180) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q180) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q180)) fun h => Tropic.Op.sub q14 (right s q180) (left s q180)) (Tropic.fork q14 6 (fun h => right s q180) q29)) }) true (Tropic.Op.sub q14 (right s q180) (hi s)) false (Tropic.Pack.spot
        (Nat.pow 15 3)) (@Tropic.spot_intro q14 _ 3 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q194 _ q279) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q282 :) :); have q285 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q273) q205 :); have q286 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q284) q285 :);
        have q287 := (Tropic.Mag.weak _ _ _ _ _ _ q192 _ _ q207 (@lo_mod G s) q286 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q288 := (Tropic.Mag.plus _ _ _ _ q287 _ (@Tropic.Mag.plus q14 _ _ _
        (@Tropic.Mag.weak q14 _ _ q19 _ _ q185 _ _ q230 (Classical.byContradiction q273) q205 (Tropic.Mag.twoMark q14 (Scale.v G))) _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q230 _ _ q192 (Classical.byContradiction q284) q285
        (Tropic.Mag.twoMark q14 (Scale.v G)))) :); have q290 := (Tropic.Mag.forceOut _ _ _ _ _ _ q207 _ _ q185 q181 q17 _ q288 q289 :); (Tropic.Mag.finish _ _ q290 :) :); (Classical.byContradiction q291 :)
      have q349 := fun (q293 : Obj.El q9) => have q297 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q293) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14
                                                                                      (right s q293) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q293)) fun h => left s q293)
        (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q293) (left s q293))) }) 0 (hi s) 15 rfl rfl :); have q298 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q293) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q293) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q293)) fun h => left s q293) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q293) (left s q293))) }) 3 q15 15 rfl rfl :); have q301 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q293) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q293) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q293)) fun h => left s q293) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q293) (left s q293))) }) 1 (right s q293) 15 rfl rfl :); have q302 := (Tropic.checked q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q293) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q293) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q293)) fun h => left s q293) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q293) (left s q293))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl :); have q306 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 _ _ (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 7 _ 15 rfl rfl) _ _
        (@Tropic.spot_intro q14 _ 5 _ 15 rfl rfl) _ _ q301 (@Tropic.Op.subRow q14 _ _))) _ (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) _ _ q297 _ _ q301 (@Tropic.Op.subRow q14 _ _)) :);
        have q307 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 6 _ 15 rfl rfl)
        (@Tropic.Op.subRow q14 _ _)) _ q306 :); have q308 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub q14 (right s q293) (hi s)) _ q307 :); have q311 := (Tropic.Lin.ofZero _ _ false (right s q293) _ (@Tropic.Lin.rzNeg q14 _ _
        (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) _ _ q297 _ _ q301 (@Tropic.Op.subRow q14 _ _))) :); have q313 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q293) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q293) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q293)) fun h => left s q293) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q293) (left s q293))) }) 2 (Tropic.Op.sub q14 (right s q293) (hi s)) 15 rfl rfl :);
        have q324 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q293) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q293) (hi s)) q22))
                                                 (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q293)) fun h => left s q293) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q293)
        (left s q293))) }) 6 (lo s) 15 rfl rfl :); have q326 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q293) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14
                                                                                            (right s q293) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q293)) fun h => left s q293)
        (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q293) (left s q293))) }) 4 (Tropic.Op.sub q14 (lo s) (left s q293)) 15 rfl rfl :); have q327 := (@Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (lo s)
        (left s q293))) (Tropic.Op.leSub q14 (lo s) (left s q293)) (@And.left _ _ (@cell_bounds G s q293)) :); have q328 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q14 (right s q293) (hi s)) _ _ _ q326 q327 :); have q330 := (And.left
        (@And.right _ _ (@cell_bounds G s q293)) :); have q332 := (fun (q329 : ¬Tropic.Good q14 true false (Tropic.Op.sub q14 (right s q293) (left s q293))) => Iff.mp (Tropic.Op.ltNot q14 (left s q293) (right s q293)) q330 (@Iff.mpr _ _
        (@Tropic.Op.leSub q14 _ _) (@Tropic.Step.sign_cover q14 _ q329)) :); have q333 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q293) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q293) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q293)) fun h => left s q293) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q293) (left s q293))) }) 7 (Tropic.Op.sub q14 (right s q293) (left s q293)) 15 rfl rfl :);
        have q334 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q14 (right s q293) (hi s)) _ _ _ q333 (Classical.byContradiction q332) :); have q338 := (And.right (@And.right _ _ (@cell_bounds G s q293)) :); have q339 := (@Iff.mp _
        (Tropic.Good q14 true true (Tropic.Op.sub q14 (right s q293) (hi s))) (Tropic.Op.leSub q14 (right s q293) (hi s)) q338 :); have q346 := (Tropic.checked q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q293) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q293) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q293)) fun h => left s q293) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q293) (left s q293))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl :); have q348 := (fun (q294 : ¬Scale.Mod G (right s q293)) => have q296 := (Tropic.Step.cmp_z q14 (Scale.v G) (right s q293) q15 q294 :); have q304 := (fun
        (q295 : Tropic.Cmp q14 q19 (right s q293) (hi s)) => have q299 := (Tropic.Mag.weak _ _ _ _ _ _ q297 _ _ q298 (@hi_mod G s) (Tropic.Step.cmp_link _ _ _ _ q295 q296) (Tropic.Mag.rootMark q14 (Scale.v G)) :);
        have q300 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 1 _ 15 rfl rfl) _ _ q297 q295 q296 (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q303 := (Tropic.Mag.forceOut _ _ _ _ _ _ q298 _ _ q301 q294 q17 _
        (Tropic.Mag.plus _ _ _ _ q299 _ q300) q302 :); (Tropic.Mag.finish _ _ q303 :) :); have q312 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q297 q304 :); have q317 := (fun (q310 : ¬Tropic.Cmp q14 q19 (right s q293) (Tropic.Op.sub q14
        (right s q293) (hi s))) => have q314 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q313 q310 :); have q315 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q312 (Tropic.Pack.spot (Nat.pow 15 2)) q314 :);
        (Tropic.Lin.finish _ _ _ _ false _ q301 _ (Tropic.Lin.plus _ _ _ _ _ q311 _ q315) 0 (@Tropic.checked q14 _ _ 15 rfl rfl) q296 :) :); have q318 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q317) q296 :);
        have q323 := (fun (q309 : Tropic.Promo q14 false (Tropic.Op.sub q14 (right s q293) (hi s)) (lo s)) => have q319 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q309) q318 :);
        have q320 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 6 _ 15 rfl rfl) _ _ q298 (@lo_mod G s) q319 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q321 := (Tropic.Mag.plus _ _ _ _ q320 _ (@Tropic.Mag.plus q14 _ _ _
        (@Tropic.Mag.weak q14 _ _ q19 _ _ q301 _ _ q313 (Classical.byContradiction q317) q296 (Tropic.Mag.twoMark q14 (Scale.v G))) _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q313 _ _ (@Tropic.spot_intro q14 _ 6 _ 15 rfl rfl)
        (Tropic.Step.promo_cmp _ _ _ _ q309) q318 (Tropic.Mag.twoMark q14 (Scale.v G)))) :); have q322 := (Tropic.Mag.forceOut _ _ _ _ _ _ q298 _ _ q301 q294 q17 _ q321 (@Tropic.checked q14 _ _ 15 rfl rfl) :);
        (Tropic.Mag.finish _ _ q322 :) :); have q325 := (Tropic.Lin.plus _ _ _ _ _ q308 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q324 q323) :); have q341 := (fun (q337 : Tropic.Good q14 true false
        (Tropic.Op.sub q14 (right s q293) (hi s))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q317) q296 (Tropic.Step.sign_zero _ _ q337 q339) :); have q343 := (fun (q305 : ¬Tropic.Promo q14 true (Tropic.Op.sub q14
        (right s q293) (hi s)) (hi s)) => have q335 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) q334 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (@Tropic.Lin.ofNotPromo q14 _ _ _ _ _ q297 q305) :);
        have q336 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q328 _ q335 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q293) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q293) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q293)) fun h => left s q293) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q293) (left s q293))) }) true (Tropic.Op.sub q14 (right s q293) (hi s)) false (Tropic.Pack.spot (Nat.pow 15 2))
        (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))) (Tropic.Lin.plus _ _ _ _ _ q325 _ q336) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q341 :) :); have q344 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q343) :); have q345 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q301 _ _ q313
        (Classical.byContradiction q317) q296 (Tropic.Mag.rootMark q14 q19)) _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q313 _ _ q297 q344 q318 (Tropic.Mag.rootMark q14 q19)) :); have q347 := (Tropic.Mag.forceOut _ _ _ _ _ _ q297 _ _ q301 q304
        (Tropic.Step.cmp_link _ q19 _ _ q344 q318) _ q345 q346 :); (Tropic.Mag.finish _ _ q347 :) :); (Classical.byContradiction q348 :)
      have q351 := fun (q350 : Probe) => l q350
      have q352 : (∀ (q8 : Obj.El q9), lineInt (left s q8) (right s q8) f (q292 q8) (q349 q8) = Piece.integral (Piece.window (left s q8) (right s q8) (q292 q8) (q349 q8) f q351)) := fun (q8 : Obj.El q9) => let q11 := (left s q8 :);
        let q20 := (right s q8 :); let q21 := (Tropic.Op.sub q14 q20 (hi s) :); let q24 := (fun (h : ℕ) => q21 :); let q25 := (Tropic.Op.sub q14 (lo s) q11 :); let q26 := (fun (h : ℕ) => q25 :); let q27 := (Tropic.Op.sub q14 q20 q11 :);
        let q28 := (fun (h : ℕ) => q27 :); let q30 : (Tropic.Basis q14) := (({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => q11) (Tropic.fork q14 2 q23 q24)) (Tropic.fork q14 5
        (Tropic.fork q14 4 q26 q28) (Tropic.fork q14 6 (fun h => q20) q29)) } : (Tropic.Basis q14)) :); have q31 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q30 5 q27 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q30 6 q20 15 rfl rfl) (Tropic.Op.subRow q14 q20 q11) :); have q32 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q30 3 q21 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 7 (hi s) 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q30 6 q20 15 rfl rfl) (Tropic.Op.subRow q14 q20 (hi s)) :); have q33 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ q32 :); have q34 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 _ _ _
        (@Tropic.spot_intro q14 _ 4 _ 15 rfl rfl) q11 _ (@Tropic.spot_intro q14 _ 1 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) (@Tropic.Op.subRow q14 _ q11)) _ q33 :); have q37 := (@Iff.mp _
        (Tropic.Good q14 true true q25) (Tropic.Op.leSub q14 (lo s) q11) (@And.left _ _ (@cell_bounds G s q8)) :); have q38 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q14 q30 4 q25 15 rfl rfl) q37 :); have q41 := (fun
        (q39 : ¬Tropic.Good q14 true false q27) => Iff.mp (Tropic.Op.ltNot q14 q11 q20) (And.left (@And.right _ _ (@cell_bounds G s q8))) (@Iff.mpr _ _ (@Tropic.Op.leSub q14 q20 q11) (@Tropic.Step.sign_cover q14 q27 q39)) :);
        have q42 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q14 q30 5 q27 15 rfl rfl) (Classical.byContradiction q41) :); have q57 := (fun (q54 : Tropic.Good q14 false false q27) => have q55 := (@Iff.mpr _
        (Tropic.Good q14 true true q27) (Tropic.Op.leSub q14 q20 q11) (Tropic.Step.of_zero _ _ true q54) :); (Iff.mp (Tropic.Op.ltNot q14 q11 q20) (And.left (@And.right _ _ (@cell_bounds G s q8))) q55 :) :); have q83 := (@Iff.mp _
        (Tropic.Good q14 true true q21) (Tropic.Op.leSub q14 q20 (hi s)) (And.right (@And.right _ _ (@cell_bounds G s q8))) :); have q93 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q14 q30 4 q25 15 rfl rfl) q37 :);
        have q95 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q14 q30 3 q21 15 rfl rfl) q83 :); have q100 := (fun (q98 : Tropic.Good q14 true true q27) => Iff.mp (Tropic.Op.ltNot q14 q11 q20) (And.left (@And.right _ _
        (@cell_bounds G s q8))) (@Iff.mpr _ _ (Tropic.Op.leSub q14 q20 q11) q98) :); have q130 := (Tropic.checked q14 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl :); have q132 := (fun (q10 : ¬Scale.Mod G q11) => have q49 := (fun
        (q44 : Tropic.Cmp q14 q19 q11 (hi s)) => have q45 := (Tropic.Step.cmp_link _ _ _ _ q44 (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q30 7 (hi s) 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q30 0 q15 15 rfl rfl) (@hi_mod G s) q45 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 7
        (hi s) 15 rfl rfl) q44 (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10) (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q30 0 q15 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) q10 q17 _ (Tropic.Mag.plus _ _ _ _ q46 _ q47) (@Tropic.checked q14 q30 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q66 := (Tropic.Lin.ofSmall _ _ false _ true _ _
        (Tropic.spot_intro q14 q30 7 (hi s) 15 rfl rfl) q49 :); have q90 := (fun (q51 : Tropic.Promo q14 false q27 (lo s)) => have q58 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q51) q57 :);
        have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q30 2 (lo s) 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 0 q15 15 rfl rfl) (@lo_mod G s) q58 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q63 := (fun
        (q61 : Tropic.Cmp q14 q19 q11 q27) => have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q30 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) q10 q17 _ (@Tropic.Mag.plus q14 q30 _ _ q59 _
        (@Tropic.Mag.plus q14 q30 _ _ (@Tropic.Mag.weak q14 q30 _ q19 q27 _ (Tropic.spot_intro q14 q30 5 q27 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 2 (lo s) 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q51) q57 (Tropic.Mag.twoMark q14
        (Scale.v G))) _ (@Tropic.Mag.weak q14 q30 _ q19 q11 _ (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) q27 _ (Tropic.spot_intro q14 q30 5 q27 15 rfl rfl) q61 (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10) (Tropic.Mag.twoMark q14
        (Scale.v G))))) (@Tropic.checked q14 q30 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :); have q64 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q30 5 q27 15 rfl rfl) q63 :);
        have q65 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q30 _ q11 _ q33) (Tropic.Pack.spot (Nat.pow 15 5)) q64 :); have q70 := (fun (q60 : ¬Tropic.Cmp q14 q19 q11 q21) => have q67 := (Tropic.Lin.ofSmall _ _ false _ true _ _
        (Tropic.spot_intro q14 q30 3 q21 15 rfl rfl) q60 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q67 :);
        (Tropic.Lin.finish q14 q30 false q11 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))
        (Tropic.Lin.plus _ _ _ _ _ q65 _ q68) 0 (@Tropic.checked q14 q30 _ 15 rfl rfl) (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10) :) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q30 3 q21 15 rfl rfl) (Classical.byContradiction q70) (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10) (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q72 := (Tropic.Step.cmp_link _ _ _ _
        (Classical.byContradiction q70) (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10) :); have q76 := (fun (q53 : Tropic.Cmp q14 q19 q21 (lo s)) => have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q30 3 q21 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q30 2 (lo s) 15 rfl rfl) q53 q72 (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q74 := (Tropic.Mag.plus _ _ _ _ q59 _ (Tropic.Mag.plus _ _ _ _ q71 _ q73) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _
        (Tropic.spot_intro q14 q30 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) q10 q17 _ q74 (@Tropic.checked q14 q30 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :);
        have q77 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q14 q30 2 (lo s) 15 rfl rfl) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q34) (Tropic.Pack.spot (Nat.pow 15 2)) q77 :);
        have q85 := (fun (q82 : Tropic.Good q14 true false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10) (Tropic.Step.sign_zero _ _ q82 q83) :); have q87 := (fun
        (q52 : ¬Tropic.Promo q14 true q21 (hi s)) => have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q30 7 (hi s) 15 rfl rfl) q52 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q42
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q38 _ q80 :); (Tropic.Lin.finish q14 q30 true q21 false (Tropic.Pack.spot
        (Nat.pow 15 3)) (Tropic.spot_intro q14 q30 3 q21 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q81) 0
        (@Tropic.checked q14 q30 _ 15 rfl rfl) q85 :) :); have q88 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q87) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q30 7 (hi s) 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) q49 (Tropic.Step.cmp_link _ q19 _ _ q88 q72) _ (@Tropic.Mag.plus q14 q30 q19 _ (@Tropic.Mag.weak q14 q30 q19 q19 q11 _ (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) q21 _
        (Tropic.spot_intro q14 q30 3 q21 15 rfl rfl) (Classical.byContradiction q70) (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10) (@Tropic.Mag.rootMark q14 q19)) _ (@Tropic.Mag.weak q14 q30 q19 q19 q21 _
        (Tropic.spot_intro q14 q30 3 q21 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 7 (hi s) 15 rfl rfl) q88 q72 (@Tropic.Mag.rootMark q14 q19))) (@Tropic.checked q14 q30 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :);
        have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q30 2 (lo s) 15 rfl rfl) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q30 _ q27 _ q34) (Tropic.Pack.spot (Nat.pow 15 2)) q91 :);
        have q102 := (fun (q50 : ¬Tropic.Promo q14 true q27 (hi s)) => have q94 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q30 7 (hi s) 15 rfl rfl) q50 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 7))) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q93 _ q96 :);
        (Tropic.Lin.finish q14 q30 true q27 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q14 q30 5 q27 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
        (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))
        (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))
        (Tropic.Lin.plus _ _ _ _ _ q92 _ q97) 0 (@Tropic.checked q14 q30 _ 15 rfl rfl) q100 :) :); have q103 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q102) :); have q107 := (fun (q105 : Tropic.Cmp q14 q19 q11 q27) =>
        have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q30 7 (hi s) 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) q49 (Tropic.Step.cmp_link _ q19 _ _ q103 q57) _ (@Tropic.Mag.plus q14 q30 q19 _
        (@Tropic.Mag.weak q14 q30 q19 q19 q27 _ (Tropic.spot_intro q14 q30 5 q27 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 7 (hi s) 15 rfl rfl) q103 q57 (@Tropic.Mag.rootMark q14 q19)) _ (@Tropic.Mag.weak q14 q30 q19 q19 q11 _
        (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) q27 _ (Tropic.spot_intro q14 q30 5 q27 15 rfl rfl) q105 (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10) (@Tropic.Mag.rootMark q14 q19))) (@Tropic.checked q14 q30 _ 15 rfl rfl) :);
        (Tropic.Mag.finish _ _ q106 :) :); have q108 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q30 5 q27 15 rfl rfl) q107 :); have q109 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q30 _ q11 _ q33)
        (Tropic.Pack.spot (Nat.pow 15 5)) q108 :); have q113 := (fun (q104 : ¬Tropic.Cmp q14 q19 q11 q21) => have q110 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q30 3 q21 15 rfl rfl) q104 :);
        have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q110 :); (Tropic.Lin.finish q14 q30 false q11 true (Tropic.Pack.spot (Nat.pow 15 1))
        (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.spot
        (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q109 _ q111) 0 (@Tropic.checked q14 q30 _ 15 rfl rfl)
        (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10) :) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 3 q21 15 rfl rfl) (Classical.byContradiction q113)
        (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10) (Tropic.Mag.rootMark q14 q19) :); have q115 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10) :); have q118 := (fun
        (q43 : Tropic.Promo q14 true q21 (hi s)) => have q116 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q14 q30 3 q21 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 7 (hi s) 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q43) q115
        (Tropic.Mag.rootMark q14 q19) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q30 7 (hi s) 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) q49 (Tropic.Step.cmp_link _ q19 _ _ q103 q57) _
        (Tropic.Mag.plus _ _ _ _ q114 _ q116) (@Tropic.checked q14 q30 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :); have q119 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q30 7 (hi s) 15 rfl rfl) q118 :);
        have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 4))) q38 _ q120 :); have q124 := (fun (q122 : Tropic.Good q14 true false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10)
        (Tropic.Step.sign_zero _ _ q122 q83) :); have q126 := (fun (q18 : ¬Tropic.Cmp q14 q19 q21 (lo s)) => have q35 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q14 q30 2 (lo s) 15 rfl rfl) q18 :);
        have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q34) (Tropic.Pack.spot (Nat.pow 15 2)) q35 :); (Tropic.Lin.finish q14 q30 true q21 false (Tropic.Pack.spot (Nat.pow 15 3))
        (@Tropic.spot_intro q14 _ 3 q21 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q121) 0
        (@Tropic.checked q14 q30 _ 15 rfl rfl) q124 :) :); have q127 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q126) q115 :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q30 2 (lo s) 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q30 0 q15 15 rfl rfl) (@lo_mod G s) q127 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q129 := (Tropic.Mag.plus _ _ _ _ q128 _ (@Tropic.Mag.plus q14 q30 _ _ (@Tropic.Mag.weak q14 q30 _ q19 q11 _
        (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) q21 _ (Tropic.spot_intro q14 q30 3 q21 15 rfl rfl) (Classical.byContradiction q113) (Tropic.Step.cmp_z q14 (Scale.v G) q11 q15 q10) (Tropic.Mag.twoMark q14 (Scale.v G))) _
        (@Tropic.Mag.weak q14 q30 _ q19 q21 _ (Tropic.spot_intro q14 q30 3 q21 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 2 (lo s) 15 rfl rfl) (Classical.byContradiction q126) q115 (Tropic.Mag.twoMark q14 (Scale.v G)))) :);
        have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q30 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q14 q30 1 q11 15 rfl rfl) q10 q17 _ q129 q130 :); (Tropic.Mag.finish _ _ q131 :) :);
        let q136 : (Tropic.Basis q14) := (({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => q20) (Tropic.fork q14 2 q24 q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 q26 fun h => q11)
        (Tropic.fork q14 6 q23 q28)) } : (Tropic.Basis q14)) :); have q142 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q136 4 q25 15 rfl rfl) _ _ (Tropic.spot_intro q14 q136 5 q11 15 rfl rfl) _ _ (Tropic.spot_intro q14 q136 6
        (lo s) 15 rfl rfl) (Tropic.Op.subRow q14 (lo s) q11) :); have q143 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q136 2 q21 15 rfl rfl) _ _ (Tropic.spot_intro q14 q136 0 (hi s) 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q136 1 q20 15 rfl rfl) (Tropic.Op.subRow q14 q20 (hi s)) :); have q144 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q136 _ (@Tropic.Lin.radd q14 q136 q27 _
        (@Tropic.spot_intro q14 q136 7 q27 15 rfl rfl) q11 _ (Tropic.spot_intro q14 q136 5 q11 15 rfl rfl) q20 _ (Tropic.spot_intro q14 q136 1 q20 15 rfl rfl) (Tropic.Op.subRow q14 q20 q11))) _ q143 :);
        have q145 := (Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q142 _ q144) :); have q151 := (Tropic.Lin.ofZero _ _ false q20 _ (@Tropic.Lin.rzNeg q14 q136 _ q143) :); have q152 := (Tropic.checked q14 q136 (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 1))) 15 rfl rfl :); have q163 := (Tropic.Lin.ofGood q14 q136 true q21 true q25 (Tropic.Pack.spot
        (Nat.pow 15 4)) (Tropic.spot_intro q14 q136 4 q25 15 rfl rfl) q37 :); have q164 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q14 q136 7 q27 15 rfl rfl) (Classical.byContradiction q41) :);
        have q176 := (Tropic.checked q14 q136 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl :); have q178 := (fun (q133 : ¬Scale.Mod G q20) =>
        have q140 := (fun (q134 : Tropic.Cmp q14 q19 q20 (hi s)) => have q135 := (Tropic.Step.cmp_link _ _ _ _ q134 (Tropic.Step.cmp_z q14 (Scale.v G) q20 q15 q133) :); have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q136 0
        (hi s) 15 rfl rfl) _ _ (Tropic.spot_intro q14 q136 3 q15 15 rfl rfl) (@hi_mod G s) q135 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q138 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q136 1 q20 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q136 0 (hi s) 15 rfl rfl) q134 (Tropic.Step.cmp_z q14 (Scale.v G) q20 q15 q133) (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _
        (@Tropic.spot_intro q14 _ 3 q15 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 1 q20 15 rfl rfl) q133 q17 _ (Tropic.Mag.plus _ _ _ _ q137 _ q138) (@Tropic.checked q14 q136 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q139 :) :);
        have q148 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q136 0 (hi s) 15 rfl rfl) q140 :); have q154 := (fun (q147 : ¬Tropic.Cmp q14 q19 q20 q21) => have q149 := (Tropic.Lin.ofSmall q14 q136 false q20 false q21
        (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q14 q136 2 q21 15 rfl rfl) q147 :); have q150 := (Tropic.Lin.plus q14 q136 false q20 (Tropic.Pack.spot (Nat.pow 15 0)) q148 (Tropic.Pack.spot (Nat.pow 15 2)) q149 :);
        (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q14 q136 1 q20 15 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q151 _ q150) 0 q152 (Tropic.Step.cmp_z q14 (Scale.v G) q20 q15 q133) :) :); have q155 := (Tropic.Step.cmp_link _ _ _ _
        (Classical.byContradiction q154) (Tropic.Step.cmp_z q14 (Scale.v G) q20 q15 q133) :); have q160 := (fun (q146 : Tropic.Promo q14 false q21 (lo s)) => have q156 := (Tropic.Step.cmp_link _ q19 _ _
        (Tropic.Step.promo_cmp _ _ _ _ q146) q155 :); have q157 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q136 6 (lo s) 15 rfl rfl) _ _ (Tropic.spot_intro q14 q136 3 q15 15 rfl rfl) (@lo_mod G s) q156 (Tropic.Mag.rootMark q14
        (Scale.v G)) :); have q158 := (Tropic.Mag.plus _ _ _ _ q157 _ (@Tropic.Mag.plus q14 q136 _ _ (@Tropic.Mag.weak q14 q136 _ q19 q20 _ (Tropic.spot_intro q14 q136 1 q20 15 rfl rfl) q21 _ (Tropic.spot_intro q14 q136 2 q21 15 rfl rfl)
        (Classical.byContradiction q154) (Tropic.Step.cmp_z q14 (Scale.v G) q20 q15 q133) (Tropic.Mag.twoMark q14 (Scale.v G))) _ (@Tropic.Mag.weak q14 q136 _ q19 q21 _ (Tropic.spot_intro q14 q136 2 q21 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q136 6 (lo s) 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q146) q155 (Tropic.Mag.twoMark q14 (Scale.v G)))) :); have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q136 3 q15 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q136 1 q20 15 rfl rfl) q133 q17 _ q158 (@Tropic.checked q14 q136 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q159 :) :); have q161 := (Tropic.Lin.ofNotPromo q14 q136 q21 false (lo s) (Tropic.Pack.spot
        (Nat.pow 15 6)) (Tropic.spot_intro q14 q136 6 (lo s) 15 rfl rfl) q160 :); have q162 := (Tropic.Lin.plus _ _ _ _ _ q145 (Tropic.Pack.spot (Nat.pow 15 6)) q161 :); have q170 := (fun (q168 : Tropic.Good q14 true false q21) =>
        Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q154) (Tropic.Step.cmp_z q14 (Scale.v G) q20 q15 q133) (Tropic.Step.sign_zero _ _ q168 q83) :); have q172 := (fun (q141 : ¬Tropic.Promo q14 true q21 (hi s)) =>
        have q165 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q136 0 (hi s) 15 rfl rfl) q141 :); have q166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) q164 (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 0))) q165 :); have q167 := (Tropic.Lin.plus q14 q136 true q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q163 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 0)))) q166 :); (Tropic.Lin.finish q14 q136 true q21 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q14 q136 2 q21 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 0)))))) (Tropic.Lin.plus _ _ _ _ _ q162 _ q167) 0 (@Tropic.checked q14 q136 _ 15 rfl rfl) q170 :) :); have q173 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q172) :);
        have q174 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q136 1 q20 15 rfl rfl) _ _ (Tropic.spot_intro q14 q136 2 q21 15 rfl rfl) (Classical.byContradiction q154) (Tropic.Step.cmp_z q14 (Scale.v G) q20 q15 q133)
        (Tropic.Mag.rootMark q14 q19) :); have q175 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q14 q136 2 q21 15 rfl rfl) _ _ (Tropic.spot_intro q14 q136 0 (hi s) 15 rfl rfl) q173 q155 (Tropic.Mag.rootMark q14 q19) :);
        have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q136 0 (hi s) 15 rfl rfl) _ _ (Tropic.spot_intro q14 q136 1 q20 15 rfl rfl) q140 (Tropic.Step.cmp_link _ q19 _ _ q173 q155) _
        (Tropic.Mag.plus _ _ _ _ q174 _ q175) q176 :); (Tropic.Mag.finish _ _ q177 :) :); (lineInt_layer _ _ _ (Classical.byContradiction q132) (Classical.byContradiction q178) (fun (q5 : Probe) => l q5) :)
      have q353 := @reval.congr_simp _ _ _ _ rfl q7 _ _ (funext q352)
      have q354 := @Scale.small_hFinite _ _ (@instSmallCell G s)
      have q355 := @testable_sub _ (@HFinset.pred q9 (@HFinset.univ q9 q354)) (@Scale.Small.testable _ _ (@instSmallCell G s))
      have q356 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q355
      have q364 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Finset ℝ)))
      let q365 := Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) Transfer.Prog.empty s.points
      let q366 := fun (ρ : (_ : PUnit.{1}) × Finset ℝ) => { i : ↥ρ.2 // low ρ.2 < i.val }
      let q370 := HFinset.pred s.points
      let q372 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
      let q373 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) q372 (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) q370
      let q378 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) q372 (IPred (index s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (index s)) (cellPred s)
      let q380 := fun (ρ : Sigma q372) => Subtype ρ.2
      have q675 := fun (q563 : Obj.El q9) => have q566 := (Tropic.Op.subRow q14 (right s q563) (left s q563) :); have q567 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) 5 (Tropic.Op.sub q14 (right s q563) (left s q563)) 15 rfl rfl :);
        have q568 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5
        (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) 1 (left s q563) 15 rfl rfl :);
        have q569 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5
        (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) 6 (right s q563) 15 rfl rfl :);
        have q570 := (Tropic.Lin.radd _ _ _ _ q567 _ _ q568 _ _ q569 q566 :); have q571 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q14 _ 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 7 _ 15 rfl rfl) _ _ q569 (Tropic.Op.subRow q14
        (right s q563) (hi s)) :); have q572 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q570) _ q571 :); have q573 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 4 _ 15 rfl rfl) _ _
        (@Tropic.spot_intro q14 _ 1 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) (@Tropic.Op.subRow q14 _ _)) _ q572 :); have q574 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub q14 (right s q563) (hi s)) _ q573 :);
        have q575 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5
        (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) 2 (lo s) 15 rfl rfl :);
        have q578 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5
        (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) 4 (Tropic.Op.sub q14 (lo s)
        (left s q563)) 15 rfl rfl :); have q579 := (@Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (lo s) (left s q563))) (Tropic.Op.leSub q14 (lo s) (left s q563)) (@And.left _ _ (@cell_bounds G s q563)) :);
        have q580 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q14 (right s q563) (hi s)) _ _ _ q578 q579 :); have q582 := (And.left (@And.right _ _ (@cell_bounds G s q563)) :); have q584 := (fun (q581 : ¬Tropic.Good q14 true false
        (Tropic.Op.sub q14 (right s q563) (left s q563))) => Iff.mp (Tropic.Op.ltNot q14 (left s q563) (right s q563)) q582 (@Iff.mpr _ _ (@Tropic.Op.leSub q14 _ _) (@Tropic.Step.sign_cover q14 _ q581)) :);
        have q585 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q14 (right s q563) (hi s)) _ _ _ q567 (Classical.byContradiction q584) :); have q589 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) 7 (hi s) 15 rfl rfl :); have q590 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) 0 q15 15 rfl rfl :); have q602 := (fun (q599 : Tropic.Good q14 false false
        (Tropic.Op.sub q14 (right s q563) (left s q563))) => have q600 := (@Iff.mpr _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (right s q563) (left s q563))) (Tropic.Op.leSub q14 (right s q563) (left s q563))
        (@Tropic.Step.of_zero q14 _ _ q599) :); (Iff.mp (Tropic.Op.ltNot q14 (left s q563) (right s q563)) q582 q600 :) :); have q613 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) 3 (Tropic.Op.sub q14 (right s q563) (hi s)) 15 rfl rfl :); have q627 := (And.right
        (@And.right _ _ (@cell_bounds G s q563)) :); have q628 := (@Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.Op.leSub q14 (right s q563) (hi s)) q627 :); have q638 := (Tropic.Lin.ofGood _ _ _
        (Tropic.Op.sub q14 (right s q563) (left s q563)) _ _ _ q578 q579 :); have q643 := (fun (q641 : Tropic.Good q14 true true (Tropic.Op.sub q14 (right s q563) (left s q563))) => Iff.mp (Tropic.Op.ltNot q14 (left s q563)
        (right s q563)) q582 (@Iff.mpr _ _ (Tropic.Op.leSub q14 (right s q563) (left s q563)) q641) :); have q672 := (Tropic.checked q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl :); have q674 := (fun (q564 : ¬Scale.Mod G
        (left s q563)) => have q588 := (Tropic.Step.cmp_z q14 (Scale.v G) (left s q563) q15 q564 :); have q594 := (fun (q587 : Tropic.Cmp q14 q19 (left s q563) (hi s)) => have q591 := (Tropic.Mag.weak _ _ _ _ _ _ q589 _ _ q590 (@hi_mod G s)
        (Tropic.Step.cmp_link _ _ _ _ q587 q588) (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q592 := (Tropic.Mag.weak _ _ _ _ _ _ q568 _ _ q589 q587 q588 (Tropic.Mag.twoMark q14 (Scale.v G)) :);
        have q593 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 0 q15 15 rfl rfl) _ _ q568 q564 q17 _ (Tropic.Mag.plus _ _ _ _ q591 _ q592) (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q593 :) :);
        have q612 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q589 q594 :); have q636 := (fun (q596 : Tropic.Promo q14 false (Tropic.Op.sub q14 (right s q563) (left s q563)) (lo s)) => have q603 := (Tropic.Step.cmp_link _ q19 _ _
        (@Tropic.Step.promo_cmp q14 _ _ _ q596) q602 :); have q604 := (Tropic.Mag.weak _ _ _ _ _ _ q575 _ _ q590 (@lo_mod G s) q603 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q609 := (fun (q606 : Tropic.Cmp q14 q19 (left s q563)
        (Tropic.Op.sub q14 (right s q563) (left s q563))) => have q607 := (Tropic.Mag.plus _ _ _ _ q604 _ (@Tropic.Mag.plus q14 _ _ _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q567 _ _ q575 (@Tropic.Step.promo_cmp q14 _ _ _ q596) q602
        (Tropic.Mag.twoMark q14 (Scale.v G))) _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q568 _ _ q567 q606 q588 (Tropic.Mag.twoMark q14 (Scale.v G)))) :); have q608 := (Tropic.Mag.forceOut _ _ _ _ _ _ q590 _ _ q568 q564 q17 _ q607
        (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q608 :) :); have q610 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q567 q609 :); have q611 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 _ _ _ _ q572)
        (Tropic.Pack.spot (Nat.pow 15 5)) q610 :); have q617 := (fun (q605 : ¬Tropic.Cmp q14 q19 (left s q563) (Tropic.Op.sub q14 (right s q563) (hi s))) => have q614 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q613 q605 :);
        have q615 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q612 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q614 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) false (left s q563) true (Tropic.Pack.spot (Nat.pow 15 1)) q568 (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q611 _ q615) 0 (@Tropic.checked q14 _ _ 15 rfl rfl) q588 :) :); have q618 := (Tropic.Mag.weak _ _ _ _ _ _ q568 _ _
        (@Tropic.spot_intro q14 _ 3 _ 15 rfl rfl) (Classical.byContradiction q617) q588 (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q621 := (fun (q598 : Tropic.Cmp q14 q19 (Tropic.Op.sub q14 (right s q563) (hi s)) (lo s)) =>
        have q619 := (Tropic.Mag.plus _ _ _ _ q618 _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q613 _ _ q575 q598 (@Tropic.Step.cmp_link q14 q19 _ _ (Classical.byContradiction q617) q588) (Tropic.Mag.twoMark q14 (Scale.v G))) :);
        have q620 := (Tropic.Mag.forceOut _ _ _ _ _ _ q590 _ _ q568 q564 q17 _ (Tropic.Mag.plus _ _ _ _ q604 _ q619) (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q620 :) :);
        have q622 := (Tropic.Lin.ofSmall _ _ true _ false _ _ q575 q621 :); have q623 := (Tropic.Lin.plus _ _ _ _ _ q574 (Tropic.Pack.spot (Nat.pow 15 2)) q622 :); have q630 := (fun (q626 : Tropic.Good q14 true false (Tropic.Op.sub q14
        (right s q563) (hi s))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q617) q588 (Tropic.Step.sign_zero _ _ q626 q628) :); have q632 := (fun (q597 : ¬Tropic.Promo q14 true (Tropic.Op.sub q14 (right s q563) (hi s))
        (hi s)) => have q624 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q585 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (@Tropic.Lin.ofNotPromo q14 _ _ _ _ _ q589 q597) :); have q625 := (Tropic.Lin.plus _ _ _ _
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q580 _ q624 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) true (Tropic.Op.sub q14 (right s q563) (hi s)) false (Tropic.Pack.spot
        (Nat.pow 15 3)) (@Tropic.spot_intro q14 _ 3 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q623 _ q625) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q630 :) :); have q633 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q632) :); have q634 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q617) q588 :);
        have q635 := (Tropic.Mag.forceOut _ _ _ _ _ _ q589 _ _ q568 q594 (Tropic.Step.cmp_link _ q19 _ _ q633 q634) _ (@Tropic.Mag.plus q14 _ q19 _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q568 _ _ q613 (Classical.byContradiction q617) q588
        (Tropic.Mag.rootMark q14 q19)) _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q613 _ _ q589 q633 q634 (Tropic.Mag.rootMark q14 q19))) (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q635 :) :);
        have q637 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 _ _ _ _ q573) (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q575 q636) :); have q645 := (fun (q595 : ¬Tropic.Promo q14 true (Tropic.Op.sub q14
        (right s q563) (left s q563)) (hi s)) => have q639 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (@Tropic.Lin.ofNotPromo q14 _ _ _ _ _ q589 q595) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 3))) (@Tropic.Lin.ofGood q14 _ _ _ _ _ _ q613 q628) :); have q640 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q638 _ q639 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) true (Tropic.Op.sub q14 (right s q563) (left s q563)) true (Tropic.Pack.spot
        (Nat.pow 15 5)) q567 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Lin.plus _ _ _ _ _ q637 _ q640) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q643 :) :); have q646 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q645) :); have q650 := (fun (q648 : Tropic.Cmp q14 q19 (left s q563) (Tropic.Op.sub q14 (right s q563)
        (left s q563))) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q14 _ q19 q19 _ _ q589 _ _ q568 q594 (Tropic.Step.cmp_link _ q19 _ _ q646 q602) _ (@Tropic.Mag.plus q14 _ q19 _
        (@Tropic.Mag.weak q14 _ q19 q19 _ _ q567 _ _ q589 q646 q602 (Tropic.Mag.rootMark q14 q19)) _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q568 _ _ q567 q648 q588 (Tropic.Mag.rootMark q14 q19))) (@Tropic.checked q14 _ _ 15 rfl rfl)) :);
        have q651 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q567 q650 :); have q652 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 _ _ _ _ q572) (Tropic.Pack.spot (Nat.pow 15 5)) q651 :); have q656 := (fun
        (q647 : ¬Tropic.Cmp q14 q19 (left s q563) (Tropic.Op.sub q14 (right s q563) (hi s))) => have q653 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q613 q647 :); have q654 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 7))) q612 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q653 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) false (left s q563) true (Tropic.Pack.spot (Nat.pow 15 1)) q568 (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q652 _ q654) 0 (@Tropic.checked q14 _ _ 15 rfl rfl) q588 :) :); have q657 := (Tropic.Mag.weak _ _ _ _ _ _ q568 _ _ q613
        (Classical.byContradiction q656) q588 (Tropic.Mag.rootMark q14 q19) :); have q660 := (fun (q586 : Tropic.Promo q14 true (Tropic.Op.sub q14 (right s q563) (hi s)) (hi s)) => have q658 := (Tropic.Mag.plus _ _ _ _ q657 _
        (@Tropic.Mag.weak q14 _ q19 q19 _ _ q613 _ _ q589 (@Tropic.Step.promo_cmp q14 _ _ _ q586) (@Tropic.Step.cmp_link q14 q19 _ _ (Classical.byContradiction q656) q588) (Tropic.Mag.rootMark q14 q19)) :);
        have q659 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 7 _ 15 rfl rfl) _ _ q568 q594 (Tropic.Step.cmp_link _ q19 _ _ q646 q602) _ q658 (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q659 :) :);
        have q661 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q585 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q589 q660) :); have q662 := (Tropic.Lin.plus _ _ _ _
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q580 _ q661 :); have q665 := (fun (q663 : Tropic.Good q14 true false (Tropic.Op.sub q14 (right s q563) (hi s))) => Tropic.Step.cmp_link _ _ _ _
        (Classical.byContradiction q656) q588 (Tropic.Step.sign_zero _ _ q663 q628) :); have q667 := (fun (q565 : ¬Tropic.Cmp q14 q19 (Tropic.Op.sub q14 (right s q563) (hi s)) (lo s)) =>
        have q576 := (Tropic.Lin.ofSmall _ _ true _ false _ _ q575 q565 :); have q577 := (Tropic.Lin.plus _ _ _ _ _ q574 (Tropic.Pack.spot (Nat.pow 15 2)) q576 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s q563) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s q563) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q563)) fun h => Tropic.Op.sub q14 (right s q563) (left s q563)) (Tropic.fork q14 6 (fun h => right s q563) q29)) }) true (Tropic.Op.sub q14 (right s q563) (hi s)) false (Tropic.Pack.spot
        (Nat.pow 15 3)) (@Tropic.spot_intro q14 _ 3 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q577 _ q662) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q665 :) :); have q668 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q656) q588 :); have q669 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q667) q668 :);
        have q670 := (Tropic.Mag.weak _ _ _ _ _ _ q575 _ _ q590 (@lo_mod G s) q669 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q671 := (Tropic.Mag.plus _ _ _ _ q670 _ (@Tropic.Mag.plus q14 _ _ _
        (@Tropic.Mag.weak q14 _ _ q19 _ _ q568 _ _ q613 (Classical.byContradiction q656) q588 (Tropic.Mag.twoMark q14 (Scale.v G))) _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q613 _ _ q575 (Classical.byContradiction q667) q668
        (Tropic.Mag.twoMark q14 (Scale.v G)))) :); have q673 := (Tropic.Mag.forceOut _ _ _ _ _ _ q590 _ _ q568 q564 q17 _ q671 q672 :); (Tropic.Mag.finish _ _ q673 :) :); (Classical.byContradiction q674 :)
      have q732 := fun (q676 : Obj.El q9) => have q680 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q676) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14
                                                                                      (right s q676) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q676)) fun h => left s q676)
        (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q676) (left s q676))) }) 0 (hi s) 15 rfl rfl :); have q681 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q676) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q676) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q676)) fun h => left s q676) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q676) (left s q676))) }) 3 q15 15 rfl rfl :); have q684 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q676) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q676) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q676)) fun h => left s q676) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q676) (left s q676))) }) 1 (right s q676) 15 rfl rfl :); have q685 := (Tropic.checked q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q676) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q676) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q676)) fun h => left s q676) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q676) (left s q676))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl :); have q689 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 _ _ (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 7 _ 15 rfl rfl) _ _
        (@Tropic.spot_intro q14 _ 5 _ 15 rfl rfl) _ _ q684 (@Tropic.Op.subRow q14 _ _))) _ (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) _ _ q680 _ _ q684 (@Tropic.Op.subRow q14 _ _)) :);
        have q690 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 6 _ 15 rfl rfl)
        (@Tropic.Op.subRow q14 _ _)) _ q689 :); have q691 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub q14 (right s q676) (hi s)) _ q690 :); have q694 := (Tropic.Lin.ofZero _ _ false (right s q676) _ (@Tropic.Lin.rzNeg q14 _ _
        (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) _ _ q680 _ _ q684 (@Tropic.Op.subRow q14 _ _))) :); have q696 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q676) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q676) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q676)) fun h => left s q676) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q676) (left s q676))) }) 2 (Tropic.Op.sub q14 (right s q676) (hi s)) 15 rfl rfl :);
        have q707 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q676) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q676) (hi s)) q22))
                                                 (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q676)) fun h => left s q676) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q676)
        (left s q676))) }) 6 (lo s) 15 rfl rfl :); have q709 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q676) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14
                                                                                            (right s q676) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s q676)) fun h => left s q676)
        (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q676) (left s q676))) }) 4 (Tropic.Op.sub q14 (lo s) (left s q676)) 15 rfl rfl :); have q710 := (@Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (lo s)
        (left s q676))) (Tropic.Op.leSub q14 (lo s) (left s q676)) (@And.left _ _ (@cell_bounds G s q676)) :); have q711 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q14 (right s q676) (hi s)) _ _ _ q709 q710 :); have q713 := (And.left
        (@And.right _ _ (@cell_bounds G s q676)) :); have q715 := (fun (q712 : ¬Tropic.Good q14 true false (Tropic.Op.sub q14 (right s q676) (left s q676))) => Iff.mp (Tropic.Op.ltNot q14 (left s q676) (right s q676)) q713 (@Iff.mpr _ _
        (@Tropic.Op.leSub q14 _ _) (@Tropic.Step.sign_cover q14 _ q712)) :); have q716 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q676) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q676) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q676)) fun h => left s q676) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q676) (left s q676))) }) 7 (Tropic.Op.sub q14 (right s q676) (left s q676)) 15 rfl rfl :);
        have q717 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q14 (right s q676) (hi s)) _ _ _ q716 (Classical.byContradiction q715) :); have q721 := (And.right (@And.right _ _ (@cell_bounds G s q676)) :); have q722 := (@Iff.mp _
        (Tropic.Good q14 true true (Tropic.Op.sub q14 (right s q676) (hi s))) (Tropic.Op.leSub q14 (right s q676) (hi s)) q721 :); have q729 := (Tropic.checked q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q676) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q676) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q676)) fun h => left s q676) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q676) (left s q676))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl :); have q731 := (fun (q677 : ¬Scale.Mod G (right s q676)) => have q679 := (Tropic.Step.cmp_z q14 (Scale.v G) (right s q676) q15 q677 :); have q687 := (fun
        (q678 : Tropic.Cmp q14 q19 (right s q676) (hi s)) => have q682 := (Tropic.Mag.weak _ _ _ _ _ _ q680 _ _ q681 (@hi_mod G s) (Tropic.Step.cmp_link _ _ _ _ q678 q679) (Tropic.Mag.rootMark q14 (Scale.v G)) :);
        have q683 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 1 _ 15 rfl rfl) _ _ q680 q678 q679 (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q686 := (Tropic.Mag.forceOut _ _ _ _ _ _ q681 _ _ q684 q677 q17 _
        (Tropic.Mag.plus _ _ _ _ q682 _ q683) q685 :); (Tropic.Mag.finish _ _ q686 :) :); have q695 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q680 q687 :); have q700 := (fun (q693 : ¬Tropic.Cmp q14 q19 (right s q676) (Tropic.Op.sub q14
        (right s q676) (hi s))) => have q697 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q696 q693 :); have q698 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q695 (Tropic.Pack.spot (Nat.pow 15 2)) q697 :);
        (Tropic.Lin.finish _ _ _ _ false _ q684 _ (Tropic.Lin.plus _ _ _ _ _ q694 _ q698) 0 (@Tropic.checked q14 _ _ 15 rfl rfl) q679 :) :); have q701 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q700) q679 :);
        have q706 := (fun (q692 : Tropic.Promo q14 false (Tropic.Op.sub q14 (right s q676) (hi s)) (lo s)) => have q702 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q692) q701 :);
        have q703 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 6 _ 15 rfl rfl) _ _ q681 (@lo_mod G s) q702 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q704 := (Tropic.Mag.plus _ _ _ _ q703 _ (@Tropic.Mag.plus q14 _ _ _
        (@Tropic.Mag.weak q14 _ _ q19 _ _ q684 _ _ q696 (Classical.byContradiction q700) q679 (Tropic.Mag.twoMark q14 (Scale.v G))) _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q696 _ _ (@Tropic.spot_intro q14 _ 6 _ 15 rfl rfl)
        (Tropic.Step.promo_cmp _ _ _ _ q692) q701 (Tropic.Mag.twoMark q14 (Scale.v G)))) :); have q705 := (Tropic.Mag.forceOut _ _ _ _ _ _ q681 _ _ q684 q677 q17 _ q704 (@Tropic.checked q14 _ _ 15 rfl rfl) :);
        (Tropic.Mag.finish _ _ q705 :) :); have q708 := (Tropic.Lin.plus _ _ _ _ _ q691 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q707 q706) :); have q724 := (fun (q720 : Tropic.Good q14 true false
        (Tropic.Op.sub q14 (right s q676) (hi s))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q700) q679 (Tropic.Step.sign_zero _ _ q720 q722) :); have q726 := (fun (q688 : ¬Tropic.Promo q14 true (Tropic.Op.sub q14
        (right s q676) (hi s)) (hi s)) => have q718 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) q717 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (@Tropic.Lin.ofNotPromo q14 _ _ _ _ _ q680 q688) :);
        have q719 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q711 _ q718 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s q676) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s q676) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
        Tropic.Op.sub q14 (lo s) (left s q676)) fun h => left s q676) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s q676) (left s q676))) }) true (Tropic.Op.sub q14 (right s q676) (hi s)) false (Tropic.Pack.spot (Nat.pow 15 2))
        (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))) (Tropic.Lin.plus _ _ _ _ _ q708 _ q719) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q724 :) :); have q727 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q726) :); have q728 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q684 _ _ q696
        (Classical.byContradiction q700) q679 (Tropic.Mag.rootMark q14 q19)) _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q696 _ _ q680 q727 q701 (Tropic.Mag.rootMark q14 q19)) :); have q730 := (Tropic.Mag.forceOut _ _ _ _ _ _ q680 _ _ q684 q687
        (Tropic.Step.cmp_link _ q19 _ _ q727 q701) _ q728 q729 :); (Tropic.Mag.finish _ _ q730 :) :); (Classical.byContradiction q731 :)
      have q734 := fun (q357 : Probe) => have q562 := (fun (q358 : Probe) (q359 : Obj.El (Arr q358.obj q357.obj)) (q360 : Obj.El q358.obj → Obj.El q9) (q361 : Plot q360) => have q363 := (fun (q362 : Obj.El q358.obj) => @left._proof_1 G s
        (q360 q362) :); have q367 := (Transfer.Prog.plot_push _ q366 (@legal_auto _ _ _ q364 q365 q358) q361 :); have q368 := (@Plot.app _ _ _ _ _ _ _ _ (@Piece.legal_window G q358) (fun i => left s (q360 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q363 q367) :); have q371 := (fun (q369 : Obj.El q358.obj) => @ival._proof_1 (fixed ℝ) q370 (ival (q360 q369)) :); have q374 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option
        (Sigma q372)))) q373 q358 :); have q377 := (fun (q375 : Obj.El q358.obj) => @ival._proof_1 (index s) (cellPred s) (q360 q375) :); have q379 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q372)))) q378 q358 :);
        have q381 := (@Transfer.Prog.plot_push _ _ q380 (fun i => ISub (cellPred s)) _ _ q379 q361 :); have q382 := (@Transfer.Prog.plot_push _ _ q380 (fun i => ISub q370) _ (fun i => ival (q360 i)) q374
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q377 q381) :); have q383 := (@Plot.app _ _ _ _ _ _ _ _ q368 (fun i => right s (q360 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q371 q382) :);
        have q496 : (∀ (q384 : Obj.El q358.obj), Scale.Mod G (left s (q360 q384))) := (fun (q384 : Obj.El q358.obj) => let q386 := (left s (q360 q384) :); let q388 := (right s (q360 q384) :); let q389 := (Tropic.Op.sub q14 q388 (hi s) :);
        let q390 := (Tropic.Op.sub q14 (lo s) q386 :); let q391 := (Tropic.Op.sub q14 q388 q386 :);
        let q392 : (Tropic.Basis q14) := (({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => q386) (Tropic.fork q14 2 q23 fun h => q389)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q390) fun h =>
        q391) (Tropic.fork q14 6 (fun h => q388) q29)) } : (Tropic.Basis q14)) :); have q393 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q392 5 q391 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q392 6 q388 15 rfl rfl) (Tropic.Op.subRow q14 q388 q386) :); have q394 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q392 3 q389 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 7 (hi s) 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q392 6 q388 15 rfl rfl) (Tropic.Op.subRow q14 q388 (hi s)) :); have q395 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q393) _ q394 :); have q396 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 _ _ _
        (@Tropic.spot_intro q14 _ 4 _ 15 rfl rfl) q386 _ (@Tropic.spot_intro q14 _ 1 q386 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) (@Tropic.Op.subRow q14 _ q386)) _ q395 :); have q399 := (@Iff.mp _
        (Tropic.Good q14 true true q390) (Tropic.Op.leSub q14 (lo s) q386) (@And.left _ _ (@cell_bounds G s _)) :); have q400 := (Tropic.Lin.ofGood _ _ _ q389 _ _ _ (Tropic.spot_intro q14 q392 4 q390 15 rfl rfl) q399 :);
        have q402 := (And.left (And.right (@cell_bounds G s (q360 q384))) :); have q404 := (fun (q401 : ¬Tropic.Good q14 true false q391) => Iff.mp (Tropic.Op.ltNot q14 q386 q388) q402 (@Iff.mpr _ _ (@Tropic.Op.leSub q14 q388 q386)
        (@Tropic.Step.sign_cover q14 q391 q401)) :); have q405 := (Tropic.Lin.ofGood _ _ _ q389 _ _ _ (Tropic.spot_intro q14 q392 5 q391 15 rfl rfl) (Classical.byContradiction q404) :); have q419 := (fun
        (q417 : Tropic.Good q14 false false q391) => have q418 := (@Iff.mpr _ (Tropic.Good q14 true true q391) (Tropic.Op.leSub q14 q388 q386) (Tropic.Step.of_zero _ _ true q417) :); (Iff.mp (Tropic.Op.ltNot q14 q386 q388) q402 q418 :) :);
        have q455 := (Tropic.Lin.ofGood _ _ _ q391 _ _ _ (Tropic.spot_intro q14 q392 4 q390 15 rfl rfl) q399 :); have q457 := (And.right (And.right (@cell_bounds G s (q360 q384))) :); have q458 := (@Iff.mp _ (Tropic.Good q14 true true q389)
        (Tropic.Op.leSub q14 q388 (hi s)) q457 :); have q459 := (Tropic.Lin.ofGood _ _ _ q391 _ _ _ (Tropic.spot_intro q14 q392 3 q389 15 rfl rfl) q458 :); have q464 := (fun (q462 : Tropic.Good q14 true true q391) => Iff.mp
        (Tropic.Op.ltNot q14 q386 q388) q402 (@Iff.mpr _ _ (Tropic.Op.leSub q14 q388 q386) q462) :); have q495 := (fun (q385 : ¬Scale.Mod G q386) => have q412 := (fun (q407 : Tropic.Cmp q14 q19 q386 (hi s)) =>
        have q408 := (Tropic.Step.cmp_link _ _ _ _ q407 (Tropic.Step.cmp_z q14 (Scale.v G) q386 q15 q385) :); have q409 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q392 7 (hi s) 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q392 0 q15 15 rfl rfl) (@hi_mod G s) q408 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q410 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 7
        (hi s) 15 rfl rfl) q407 (Tropic.Step.cmp_z q14 (Scale.v G) q386 q15 q385) (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q411 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q392 0 q15 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) q385 q17 _ (Tropic.Mag.plus _ _ _ _ q409 _ q410) (@Tropic.checked q14 q392 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q411 :) :); have q428 := (Tropic.Lin.ofSmall _ _ false _ true _ _
        (Tropic.spot_intro q14 q392 7 (hi s) 15 rfl rfl) q412 :); have q452 := (fun (q414 : Tropic.Promo q14 false q391 (lo s)) => have q420 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q414) q419 :);
        have q421 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q392 2 (lo s) 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 0 q15 15 rfl rfl) (@lo_mod G s) q420 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q425 := (fun
        (q423 : Tropic.Cmp q14 q19 q386 q391) => have q424 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q392 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) q385 q17 _ (@Tropic.Mag.plus q14 q392 _ _ q421 _
        (@Tropic.Mag.plus q14 q392 _ _ (@Tropic.Mag.weak q14 q392 _ q19 q391 _ (Tropic.spot_intro q14 q392 5 q391 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 2 (lo s) 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q414) q419
        (Tropic.Mag.twoMark q14 (Scale.v G))) _ (@Tropic.Mag.weak q14 q392 _ q19 q386 _ (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) q391 _ (Tropic.spot_intro q14 q392 5 q391 15 rfl rfl) q423 (Tropic.Step.cmp_z q14
        (Scale.v G) q386 q15 q385) (Tropic.Mag.twoMark q14 (Scale.v G))))) (@Tropic.checked q14 q392 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q424 :) :); have q426 := (Tropic.Lin.ofSmall _ _ false _ false _ _
        (Tropic.spot_intro q14 q392 5 q391 15 rfl rfl) q425 :); have q427 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q392 _ q386 _ q395) (Tropic.Pack.spot (Nat.pow 15 5)) q426 :); have q432 := (fun
        (q422 : ¬Tropic.Cmp q14 q19 q386 q389) => have q429 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q392 3 q389 15 rfl rfl) q422 :); have q430 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 7))) q428 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q429 :); (Tropic.Lin.finish q14 q392 false q386 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q427 _ q430) 0 (@Tropic.checked q14 q392 _ 15 rfl rfl) (Tropic.Step.cmp_z q14 (Scale.v G) q386 q15 q385) :) :);
        have q433 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 3 q389 15 rfl rfl) (Classical.byContradiction q432) (Tropic.Step.cmp_z q14 (Scale.v G) q386 q15 q385)
        (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q434 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q432) (Tropic.Step.cmp_z q14 (Scale.v G) q386 q15 q385) :); have q438 := (fun (q416 : Tropic.Cmp q14 q19 q389 (lo s)) =>
        have q435 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q392 3 q389 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 2 (lo s) 15 rfl rfl) q416 q434 (Tropic.Mag.twoMark q14 (Scale.v G)) :);
        have q436 := (Tropic.Mag.plus _ _ _ _ q421 _ (Tropic.Mag.plus _ _ _ _ q433 _ q435) :); have q437 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q392 0 q15 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) q385 q17 _ q436 (@Tropic.checked q14 q392 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q437 :) :); have q439 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q14 q392 2
        (lo s) 15 rfl rfl) q438 :); have q440 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q389 _ q396) (Tropic.Pack.spot (Nat.pow 15 2)) q439 :); have q447 := (fun (q444 : Tropic.Good q14 true false q389) =>
        have q445 := (Tropic.Step.sign_zero _ _ q444 (@Iff.mp _ _ (@Tropic.Op.leSub q14 q388 _) (@And.right _ _ (And.right (@cell_bounds G s (q360 q384))))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q432)
        (Tropic.Step.cmp_z q14 (Scale.v G) q386 q15 q385) q445 :) :); have q449 := (fun (q415 : ¬Tropic.Promo q14 true q389 (hi s)) => have q441 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q392 7 (hi s) 15 rfl rfl) q415 :);
        have q442 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q405 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q441 :); have q443 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 4))) q400 _ q442 :); (Tropic.Lin.finish q14 q392 true q389 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q14 q392 3 q389 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q440 _ q443) 0 (@Tropic.checked q14 q392 _ 15 rfl rfl) q447 :) :); have q450 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q449) :);
        have q451 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q392 7 (hi s) 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) q412 (Tropic.Step.cmp_link _ q19 _ _ q450 q434) _ (@Tropic.Mag.plus q14 q392 q19 _
        (@Tropic.Mag.weak q14 q392 q19 q19 q386 _ (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) q389 _ (Tropic.spot_intro q14 q392 3 q389 15 rfl rfl) (Classical.byContradiction q432) (Tropic.Step.cmp_z q14 (Scale.v G) q386 q15 q385)
        (Tropic.Mag.rootMark q14 q19)) _ (@Tropic.Mag.weak q14 q392 q19 q19 q389 _ (Tropic.spot_intro q14 q392 3 q389 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 7 (hi s) 15 rfl rfl) q450 q434 (Tropic.Mag.rootMark q14 q19)))
        (@Tropic.checked q14 q392 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q451 :) :); have q453 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q392 2 (lo s) 15 rfl rfl) q452 :); have q454 := (Tropic.Lin.plus _ _ _ _ _
        (@Tropic.Lin.ofZero q14 q392 _ q391 _ q396) (Tropic.Pack.spot (Nat.pow 15 2)) q453 :); have q466 := (fun (q413 : ¬Tropic.Promo q14 true q391 (hi s)) => have q456 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q392 7
        (hi s) 15 rfl rfl) q413 :); have q460 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q456 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q459 :); have q461 := (Tropic.Lin.plus _ _ _ _
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q455 _ q460 :); (Tropic.Lin.finish q14 q392 true q391 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q14 q392 5 q391 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
        (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Lin.plus _ _ _ _ _ q454 _ q461) 0 (@Tropic.checked q14 q392 _ 15 rfl rfl) q464 :) :); have q467 := (Tropic.Step.promo_cmp _ _ _ _
        (Classical.byContradiction q466) :); have q471 := (fun (q469 : Tropic.Cmp q14 q19 q386 q391) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q14 q392 q19 q19 _ _ (Tropic.spot_intro q14 q392 7 (hi s) 15 rfl rfl) q386 _
        (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) q412 (Tropic.Step.cmp_link _ q19 _ _ q467 q419) _ (@Tropic.Mag.plus q14 q392 q19 _ (@Tropic.Mag.weak q14 q392 q19 q19 q391 _ (Tropic.spot_intro q14 q392 5 q391 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q392 7 (hi s) 15 rfl rfl) q467 q419 (Tropic.Mag.rootMark q14 q19)) _ (@Tropic.Mag.weak q14 q392 q19 q19 q386 _ (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) q391 _
        (Tropic.spot_intro q14 q392 5 q391 15 rfl rfl) q469 (Tropic.Step.cmp_z q14 (Scale.v G) q386 q15 q385) (Tropic.Mag.rootMark q14 q19))) (@Tropic.checked q14 q392 _ 15 rfl rfl)) :);
        have q472 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q392 5 q391 15 rfl rfl) q471 :); have q473 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q392 _ q386 _ q395) (Tropic.Pack.spot
        (Nat.pow 15 5)) q472 :); have q477 := (fun (q468 : ¬Tropic.Cmp q14 q19 q386 q389) => have q474 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q392 3 q389 15 rfl rfl) q468 :); have q475 := (Tropic.Lin.plus _ _ _ _
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q428 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q474 :); (Tropic.Lin.finish q14 q392 false q386 true (Tropic.Pack.spot (Nat.pow 15 1))
        (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.spot
        (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q473 _ q475) 0 (@Tropic.checked q14 q392 _ 15 rfl rfl)
        (Tropic.Step.cmp_z q14 (Scale.v G) q386 q15 q385) :) :); have q478 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 3 q389 15 rfl rfl) (Classical.byContradiction q477)
        (Tropic.Step.cmp_z q14 (Scale.v G) q386 q15 q385) (Tropic.Mag.rootMark q14 q19) :); have q479 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q477) (Tropic.Step.cmp_z q14 (Scale.v G) q386 q15 q385) :); have q482 := (fun
        (q406 : Tropic.Promo q14 true q389 (hi s)) => have q480 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q14 q392 3 q389 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 7 (hi s) 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q406) q479
        (Tropic.Mag.rootMark q14 q19) :); have q481 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q392 7 (hi s) 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) q412 (Tropic.Step.cmp_link _ q19 _ _ q467 q419) _
        (Tropic.Mag.plus _ _ _ _ q478 _ q480) (@Tropic.checked q14 q392 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q481 :) :); have q483 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q392 7 (hi s) 15 rfl rfl) q482 :);
        have q484 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q405 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q483 :); have q485 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 4))) q400 _ q484 :); have q488 := (fun (q486 : Tropic.Good q14 true false q389) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q477) (Tropic.Step.cmp_z q14 (Scale.v G) q386 q15 q385)
        (Tropic.Step.sign_zero _ _ q486 q458) :); have q490 := (fun (q387 : ¬Tropic.Cmp q14 q19 q389 (lo s)) => have q397 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q14 q392 2 (lo s) 15 rfl rfl) q387 :);
        have q398 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q389 _ q396) (Tropic.Pack.spot (Nat.pow 15 2)) q397 :); (Tropic.Lin.finish q14 q392 true q389 false (Tropic.Pack.spot (Nat.pow 15 3))
        (@Tropic.spot_intro q14 _ 3 q389 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q398 _ q485) 0
        (@Tropic.checked q14 q392 _ 15 rfl rfl) q488 :) :); have q491 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q490) q479 :); have q492 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q392 2 (lo s) 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q392 0 q15 15 rfl rfl) (@lo_mod G s) q491 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q493 := (Tropic.Mag.plus _ _ _ _ q492 _ (@Tropic.Mag.plus q14 q392 _ _ (@Tropic.Mag.weak q14 q392 _ q19 q386 _
        (Tropic.spot_intro q14 q392 1 q386 15 rfl rfl) q389 _ (Tropic.spot_intro q14 q392 3 q389 15 rfl rfl) (Classical.byContradiction q477) (Tropic.Step.cmp_z q14 (Scale.v G) q386 q15 q385) (Tropic.Mag.twoMark q14 (Scale.v G))) _
        (@Tropic.Mag.weak q14 q392 _ q19 q389 _ (Tropic.spot_intro q14 q392 3 q389 15 rfl rfl) _ _ (Tropic.spot_intro q14 q392 2 (lo s) 15 rfl rfl) (Classical.byContradiction q490) q479 (Tropic.Mag.twoMark q14 (Scale.v G)))) :);
        have q494 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 0 q15 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 1 q386 15 rfl rfl) q385 q17 _ q493 (@Tropic.checked q14 q392 _ 15 rfl rfl) :);
        (Tropic.Mag.finish _ _ q494 :) :); (Classical.byContradiction q495 :) :); have q497 := (@Plot.app _ _ _ _ _ _ _ _ q383 q496 (plot_proof q496) :); have q556 : (∀ (q498 : Obj.El q358.obj), Scale.Mod G (right s (q360 q498))) := (fun
        (q498 : Obj.El q358.obj) => let q500 := (right s (q360 q498) :); let q503 := (Tropic.Op.sub q14 q500 (hi s) :); let q504 := (left s (q360 q498) :); let q505 := (Tropic.Op.sub q14 (lo s) q504 :);
        let q506 := (Tropic.Op.sub q14 q500 q504 :); let q507 : (Tropic.Basis q14) := (({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => q500) (Tropic.fork q14 2 (fun h => q503) q22))
                                                                                            (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q505) fun h => q504) (Tropic.fork q14 6 q23 fun h => q506)) } : (Tropic.Basis q14)) :);
        have q513 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q507 4 q505 15 rfl rfl) _ _ (Tropic.spot_intro q14 q507 5 q504 15 rfl rfl) _ _ (Tropic.spot_intro q14 q507 6 (lo s) 15 rfl rfl) (Tropic.Op.subRow q14 (lo s) q504) :);
        have q514 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q507 2 q503 15 rfl rfl) _ _ (Tropic.spot_intro q14 q507 0 (hi s) 15 rfl rfl) _ _ (Tropic.spot_intro q14 q507 1 q500 15 rfl rfl) (Tropic.Op.subRow q14 q500 (hi s)) :);
        have q515 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q507 _ (@Tropic.Lin.radd q14 q507 q506 _ (@Tropic.spot_intro q14 q507 7 q506 15 rfl rfl) q504 _ (Tropic.spot_intro q14 q507 5 q504 15 rfl rfl) q500 _
        (Tropic.spot_intro q14 q507 1 q500 15 rfl rfl) (@Tropic.Op.subRow q14 q500 q504))) _ q514 :); have q516 := (Tropic.Lin.ofZero _ _ true q503 _ (Tropic.Lin.rzPlus _ _ _ q513 _ q515) :); have q522 := (Tropic.Lin.ofZero _ _ false q500 _
        (@Tropic.Lin.rzNeg q14 q507 _ q514) :); have q523 := (Tropic.checked q14 q507 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot
        (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 15 1)) 1))) 15 rfl rfl :); have q534 := (@Iff.mp _ (Tropic.Good q14 true true q505) (Tropic.Op.leSub q14 (lo s) q504) (@And.left _ _ (@cell_bounds G s _)) :); have q535 := (Tropic.Lin.ofGood _ _ _ q503 _ _ _
        (Tropic.spot_intro q14 q507 4 q505 15 rfl rfl) q534 :); have q537 := (And.left (And.right (@cell_bounds G s (q360 q498))) :); have q539 := (fun (q536 : ¬Tropic.Good q14 true false q506) => Iff.mp (Tropic.Op.ltNot q14 q504 q500) q537
        (@Iff.mpr _ _ (@Tropic.Op.leSub q14 q500 q504) (@Tropic.Step.sign_cover q14 q506 q536)) :); have q540 := (Tropic.Lin.ofGood q14 q507 true q503 false q506 (Tropic.Pack.spot (Nat.pow 15 7))
        (Tropic.spot_intro q14 q507 7 q506 15 rfl rfl) (Classical.byContradiction q539) :); have q553 := (Tropic.checked q14 q507 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 2)))))) 15 rfl rfl :); have q555 := (fun (q499 : ¬Scale.Mod G q500) => have q511 := (fun (q501 : Tropic.Cmp q14 q19 q500 (hi s)) => have q502 := (Tropic.Step.cmp_link _ _ _ _ q501 (Tropic.Step.cmp_z q14
        (Scale.v G) q500 q15 q499) :); have q508 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q507 0 (hi s) 15 rfl rfl) _ _ (Tropic.spot_intro q14 q507 3 q15 15 rfl rfl) (@hi_mod G s) q502 (Tropic.Mag.rootMark q14 (Scale.v G)) :);
        have q509 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q507 1 q500 15 rfl rfl) _ _ (Tropic.spot_intro q14 q507 0 (hi s) 15 rfl rfl) q501 (Tropic.Step.cmp_z q14 (Scale.v G) q500 q15 q499) (Tropic.Mag.twoMark q14
        (Scale.v G)) :); have q510 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 3 q15 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 1 q500 15 rfl rfl) q499 q17 _ (Tropic.Mag.plus _ _ _ _ q508 _ q509)
        (@Tropic.checked q14 q507 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q510 :) :); have q519 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q507 0 (hi s) 15 rfl rfl) q511 :); have q525 := (fun
        (q518 : ¬Tropic.Cmp q14 q19 q500 q503) => have q520 := (Tropic.Lin.ofSmall q14 q507 false q500 false q503 (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q14 q507 2 q503 15 rfl rfl) q518 :);
        have q521 := (Tropic.Lin.plus q14 q507 false q500 (Tropic.Pack.spot (Nat.pow 15 0)) q519 (Tropic.Pack.spot (Nat.pow 15 2)) q520 :); (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q14 q507 1 q500 15 rfl rfl) _
        (Tropic.Lin.plus _ _ _ _ _ q522 _ q521) 0 q523 (Tropic.Step.cmp_z q14 (Scale.v G) q500 q15 q499) :) :); have q526 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q525) (Tropic.Step.cmp_z q14
        (Scale.v G) q500 q15 q499) :); have q531 := (fun (q517 : Tropic.Promo q14 false q503 (lo s)) => have q527 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q517) q526 :); have q528 := (Tropic.Mag.weak _ _ _ _ _ _
        (Tropic.spot_intro q14 q507 6 (lo s) 15 rfl rfl) _ _ (Tropic.spot_intro q14 q507 3 q15 15 rfl rfl) (@lo_mod G s) q527 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q529 := (Tropic.Mag.plus _ _ _ _ q528 _
        (@Tropic.Mag.plus q14 q507 _ _ (@Tropic.Mag.weak q14 q507 _ q19 q500 _ (Tropic.spot_intro q14 q507 1 q500 15 rfl rfl) q503 _ (Tropic.spot_intro q14 q507 2 q503 15 rfl rfl) (Classical.byContradiction q525) (Tropic.Step.cmp_z q14
        (Scale.v G) q500 q15 q499) (Tropic.Mag.twoMark q14 (Scale.v G))) _ (@Tropic.Mag.weak q14 q507 _ q19 q503 _ (Tropic.spot_intro q14 q507 2 q503 15 rfl rfl) _ _ (Tropic.spot_intro q14 q507 6 (lo s) 15 rfl rfl)
        (Tropic.Step.promo_cmp _ _ _ _ q517) q526 (Tropic.Mag.twoMark q14 (Scale.v G)))) :); have q530 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q507 3 q15 15 rfl rfl) _ _
        (Tropic.spot_intro q14 q507 1 q500 15 rfl rfl) q499 q17 _ q529 (@Tropic.checked q14 q507 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q530 :) :); have q532 := (Tropic.Lin.ofNotPromo q14 q507 q503 false (lo s) (Tropic.Pack.spot
        (Nat.pow 15 6)) (Tropic.spot_intro q14 q507 6 (lo s) 15 rfl rfl) q531 :); have q533 := (Tropic.Lin.plus _ _ _ _ _ q516 (Tropic.Pack.spot (Nat.pow 15 6)) q532 :); have q547 := (fun (q544 : Tropic.Good q14 true false q503) =>
        have q545 := (Tropic.Step.sign_zero _ _ q544 (@Iff.mp _ _ (@Tropic.Op.leSub q14 q500 _) (@And.right _ _ (And.right (@cell_bounds G s (q360 q498))))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q525)
        (Tropic.Step.cmp_z q14 (Scale.v G) q500 q15 q499) q545 :) :); have q549 := (fun (q512 : ¬Tropic.Promo q14 true q503 (hi s)) => have q541 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q507 0 (hi s) 15 rfl rfl) q512 :);
        have q542 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) q540 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q541 :); have q543 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 4))) q535 _ q542 :); (Tropic.Lin.finish q14 q507 true q503 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q14 q507 2 q503 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 0)))))) (Tropic.Lin.plus _ _ _ _ _ q533 _ q543) 0 (@Tropic.checked q14 q507 _ 15 rfl rfl) q547 :) :); have q550 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q549) :);
        have q551 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q507 1 q500 15 rfl rfl) _ _ (Tropic.spot_intro q14 q507 2 q503 15 rfl rfl) (Classical.byContradiction q525) (Tropic.Step.cmp_z q14 (Scale.v G) q500 q15 q499)
        (Tropic.Mag.rootMark q14 q19) :); have q552 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q14 q507 2 q503 15 rfl rfl) _ _ (Tropic.spot_intro q14 q507 0 (hi s) 15 rfl rfl) q550 q526 (Tropic.Mag.rootMark q14 q19) :);
        have q554 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q507 0 (hi s) 15 rfl rfl) _ _ (Tropic.spot_intro q14 q507 1 q500 15 rfl rfl) q511 (Tropic.Step.cmp_link _ q19 _ _ q550 q526) _
        (Tropic.Mag.plus _ _ _ _ q551 _ q552) q553 :); (Tropic.Mag.finish _ _ q554 :) :); (Classical.byContradiction q555 :) :); have q557 := (@Plot.app _ _ _ _ _ _ _ _ q497 q556 (plot_proof q556) :); have q560 := (fun
        (q558 : Obj.El q358.obj) (q559 : Probe) => l q559 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q557 (l q358)) q560 (@plot_proof _ (fun i => Legal f) q560) :) :);
        (@plot_fun q357 (fun i => Obj.El q9) (fun i x => Piece G) (internalSpace Dyn) Piece.space (fun i => instLawElInternalSpaceDyn q9) (fun i x => Piece.instLawSpace) (fun i i_1 => Piece.window (left s i_1) (right s i_1) (q675 i_1)
           (q732 i_1) f q351) q562 :)
      have q735 := Eq.symm (@Piece.integral_mix _ _ _ q7 q356 _ q734)
      have q736 := congr (@congrArg _ (Scale.R G → Prop) _ _ Eq q6) (Eq.trans q353 q735)
      have q738 := Classical.byContradiction q2
      have q739 := Classical.byContradiction q4
      have q936 := fun (q740 : Probe) => have q934 := (fun (q741 : Probe) (q742 : Obj.El (Arr q741.obj q740.obj)) (q743 : Obj.El q741.obj → Obj.El q9) (q744 : Plot q743) => have q746 := (fun (q745 : Obj.El q741.obj) => @left._proof_1 G s
        (q743 q745) :); have q747 := (Transfer.Prog.plot_push _ q366 (@legal_auto _ _ _ q364 q365 q741) q744 :); have q748 := (@Plot.app _ _ _ _ _ _ _ _ (@Piece.legal_window G q741) (fun i => left s (q743 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q746 q747) :); have q750 := (fun (q749 : Obj.El q741.obj) => @ival._proof_1 (fixed ℝ) q370 (ival (q743 q749)) :); have q751 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option
        (Sigma q372)))) q373 q741 :); have q754 := (fun (q752 : Obj.El q741.obj) => @ival._proof_1 (index s) (cellPred s) (q743 q752) :); have q755 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q372)))) q378 q741 :);
        have q756 := (@Transfer.Prog.plot_push _ _ q380 (fun i => ISub (cellPred s)) _ _ q755 q744 :); have q757 := (@Transfer.Prog.plot_push _ _ q380 (fun i => ISub q370) _ (fun i => ival (q743 i)) q751
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q754 q756) :); have q758 := (@Plot.app _ _ _ _ _ _ _ _ q748 (fun i => right s (q743 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q750 q757) :); have q871 := (fun (q759 : Obj.El q741.obj) =>
        have q762 := (Tropic.Op.subRow q14 (right s (q743 q759)) (left s (q743 q759)) :); have q763 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h => Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6 (fun h => right s (q743 q759)) q29)) }) 5 (Tropic.Op.sub q14 (right s (q743 q759))
        (left s (q743 q759))) 15 rfl rfl :); have q764 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h =>
                                                                                      Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h =>
        Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6 (fun h => right s (q743 q759)) q29)) }) 1 (left s (q743 q759)) 15 rfl rfl :); have q765 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h => Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6 (fun h => right s (q743 q759)) q29)) }) 6 (right s (q743 q759)) 15 rfl rfl :);
        have q766 := (Tropic.Lin.radd _ _ _ _ q763 _ _ q764 _ _ q765 q762 :); have q767 := (Tropic.Op.subRow q14 (right s (q743 q759)) (hi s) :); have q768 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q14 _ 3 _ 15 rfl rfl) _ _
        (@Tropic.spot_intro q14 _ 7 _ 15 rfl rfl) _ _ q765 q767 :); have q769 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q766) _ q768 :); have q770 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 _ _ _
        (@Tropic.spot_intro q14 _ 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 1 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) (@Tropic.Op.subRow q14 _ _)) _ q769 :); have q771 := (Tropic.Lin.ofZero _ _ true
        (Tropic.Op.sub q14 (right s (q743 q759)) (hi s)) _ q770 :); have q772 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h => Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6 (fun h => right s (q743 q759)) q29)) }) 2 (lo s) 15 rfl rfl :);
        have q775 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s (q743 q759)) (hi s)))
                                                 (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h => Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6
        (fun h => right s (q743 q759)) q29)) }) 4 (Tropic.Op.sub q14 (lo s) (left s (q743 q759))) 15 rfl rfl :); have q776 := (@Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (lo s) (left s (q743 q759)))) (Tropic.Op.leSub q14 (lo s)
        (left s (q743 q759))) (@And.left _ _ (@cell_bounds G s _)) :); have q777 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q14 (right s (q743 q759)) (hi s)) _ _ _ q775 q776 :); have q779 := (Tropic.Op.ltNot q14 (left s (q743 q759))
        (right s (q743 q759)) :); have q780 := (And.left (And.right (@cell_bounds G s (q743 q759))) :); have q782 := (fun (q778 : ¬Tropic.Good q14 true false (Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759)))) =>
        Iff.mp q779 q780 (@Iff.mpr _ _ (@Tropic.Op.leSub q14 _ _) (@Tropic.Step.sign_cover q14 _ q778)) :); have q783 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q14 (right s (q743 q759)) (hi s)) _ _ _ q763
        (Classical.byContradiction q782) :); have q787 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h =>
                                                                                      Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h =>
        Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6 (fun h => right s (q743 q759)) q29)) }) 7 (hi s) 15 rfl rfl :); have q788 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h => Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6 (fun h => right s (q743 q759)) q29)) }) 0 q15 15 rfl rfl :);
        have q798 := (Tropic.Op.leSub q14 (right s (q743 q759)) (left s (q743 q759)) :); have q800 := (fun (q797 : Tropic.Good q14 false false (Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759)))) => have q799 := (@Iff.mpr _
        (Tropic.Good q14 true true (Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759)))) q798 (@Tropic.Step.of_zero q14 _ _ q797) :); (Iff.mp q779 q780 q799 :) :); have q811 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h => Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6 (fun h => right s (q743 q759)) q29)) }) 3 (Tropic.Op.sub q14 (right s (q743 q759))
        (hi s)) 15 rfl rfl :); have q834 := (And.right (And.right (@cell_bounds G s (q743 q759))) :); have q835 := (@Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.Op.leSub q14 (right s
        (q743 q759)) (hi s)) q834 :); have q836 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) _ _ _ q811 q835 :); have q840 := (fun (q839 : Tropic.Good q14 true true (Tropic.Op.sub q14 (right s
        (q743 q759)) (left s (q743 q759)))) => Iff.mp q779 q780 (@Iff.mpr _ _ q798 q839) :); have q868 := (Tropic.checked q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h => Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6 (fun h => right s (q743 q759)) q29)) }) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl :);
        have q870 := (fun (q760 : ¬Scale.Mod G (left s (q743 q759))) => have q786 := (Tropic.Step.cmp_z q14 (Scale.v G) (left s (q743 q759)) q15 q760 :); have q792 := (fun (q785 : Tropic.Cmp q14 q19 (left s (q743 q759)) (hi s)) =>
        have q789 := (Tropic.Mag.weak _ _ _ _ _ _ q787 _ _ q788 (@hi_mod G s) (Tropic.Step.cmp_link _ _ _ _ q785 q786) (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q790 := (Tropic.Mag.weak _ _ _ _ _ _ q764 _ _ q787 q785 q786
        (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q791 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 0 q15 15 rfl rfl) _ _ q764 q760 q17 _ (Tropic.Mag.plus _ _ _ _ q789 _ q790) (@Tropic.checked q14 _ _ 15 rfl rfl) :);
        (Tropic.Mag.finish _ _ q791 :) :); have q810 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q787 q792 :); have q832 := (fun (q794 : Tropic.Promo q14 false (Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (lo s)) =>
        have q801 := (Tropic.Step.cmp_link _ q19 _ _ (@Tropic.Step.promo_cmp q14 _ _ _ q794) q800 :); have q802 := (Tropic.Mag.weak _ _ _ _ _ _ q772 _ _ q788 (@lo_mod G s) q801 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q807 := (fun
        (q804 : Tropic.Cmp q14 q19 (left s (q743 q759)) (Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759)))) => have q805 := (Tropic.Mag.plus _ _ _ _ q802 _ (@Tropic.Mag.plus q14 _ _ _
        (@Tropic.Mag.weak q14 _ _ q19 _ _ q763 _ _ q772 (@Tropic.Step.promo_cmp q14 _ _ _ q794) q800 (Tropic.Mag.twoMark q14 (Scale.v G))) _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q764 _ _ q763 q804 q786 (Tropic.Mag.twoMark q14
        (Scale.v G)))) :); have q806 := (Tropic.Mag.forceOut _ _ _ _ _ _ q788 _ _ q764 q760 q17 _ q805 (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q806 :) :);
        have q808 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q763 q807 :); have q809 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 _ _ _ _ q769) (Tropic.Pack.spot (Nat.pow 15 5)) q808 :); have q815 := (fun
        (q803 : ¬Tropic.Cmp q14 q19 (left s (q743 q759)) (Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) => have q812 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q811 q803 :); have q813 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 7))) q810 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q812 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h => Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6 (fun h => right s (q743 q759)) q29)) }) false (left s (q743 q759)) true
        (Tropic.Pack.spot (Nat.pow 15 1)) q764 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.spot
        (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q809 _ q813) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q786 :) :); have q816 := (Tropic.Mag.weak _ _ _ _ _ _ q764 _ _ (@Tropic.spot_intro q14 _ 3 _ 15 rfl rfl) (Classical.byContradiction q815) q786 (Tropic.Mag.twoMark q14 (Scale.v G)) :);
        have q819 := (fun (q796 : Tropic.Cmp q14 q19 (Tropic.Op.sub q14 (right s (q743 q759)) (hi s)) (lo s)) => have q817 := (Tropic.Mag.plus _ _ _ _ q816 _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q811 _ _ q772 q796
        (@Tropic.Step.cmp_link q14 q19 _ _ (Classical.byContradiction q815) q786) (Tropic.Mag.twoMark q14 (Scale.v G))) :); have q818 := (Tropic.Mag.forceOut _ _ _ _ _ _ q788 _ _ q764 q760 q17 _ (Tropic.Mag.plus _ _ _ _ q802 _ q817)
        (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q818 :) :); have q820 := (Tropic.Lin.ofSmall _ _ true _ false _ _ q772 q819 :); have q821 := (Tropic.Lin.plus _ _ _ _ _ q771 (Tropic.Pack.spot (Nat.pow 15 2)) q820 :);
        have q826 := (fun (q824 : Tropic.Good q14 true false (Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q815) q786 (@Tropic.Step.sign_zero q14 _ q824 (@Iff.mp _ _
        (@Tropic.Op.leSub q14 _ _) (@And.right _ _ (And.right (@cell_bounds G s (q743 q759)))))) :); have q828 := (fun (q795 : ¬Tropic.Promo q14 true (Tropic.Op.sub q14 (right s (q743 q759)) (hi s)) (hi s)) =>
        have q822 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q783 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (@Tropic.Lin.ofNotPromo q14 _ _ _ _ _ q787 q795) :); have q823 := (Tropic.Lin.plus _ _ _ _
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q777 _ q822 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h => Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6 (fun h => right s (q743 q759)) q29)) }) true (Tropic.Op.sub q14 (right s (q743 q759))
        (hi s)) false (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q14 _ 3 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot
        (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2)))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q821 _ q823) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q826 :) :); have q829 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q828) :); have q830 := (Tropic.Step.cmp_link _ q19 _ _ q829 (@Tropic.Step.cmp_link q14 q19 _ _
        (Classical.byContradiction q815) q786) :); have q831 := (Tropic.Mag.forceOut _ _ _ _ _ _ q787 _ _ q764 q792 q830 _ (@Tropic.Mag.plus q14 _ q19 _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q764 _ _ q811 (Classical.byContradiction q815) q786
        (Tropic.Mag.rootMark q14 q19)) _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q811 _ _ q787 q829 (@Tropic.Step.cmp_link q14 q19 _ _ (Classical.byContradiction q815) q786) (Tropic.Mag.rootMark q14 q19)))
        (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q831 :) :); have q833 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 _ _ _ _ q770) (Tropic.Pack.spot (Nat.pow 15 2))
        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q772 q832) :); have q842 := (fun (q793 : ¬Tropic.Promo q14 true (Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (hi s)) => have q837 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q787 q793) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q836 :); have q838 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 4))) (@Tropic.Lin.ofGood q14 _ _ _ _ _ _ q775 q776) _ q837 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h => Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6 (fun h => right s (q743 q759)) q29)) }) true (Tropic.Op.sub q14 (right s (q743 q759))
        (left s (q743 q759))) true (Tropic.Pack.spot (Nat.pow 15 5)) q763 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Lin.plus _ _ _ _ _ q833 _ q838) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q840 :) :); have q843 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q842) :); have q847 := (fun (q845 : Tropic.Cmp q14 q19 (left s (q743 q759)) (Tropic.Op.sub q14 (right s
        (q743 q759)) (left s (q743 q759)))) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q14 _ q19 q19 _ _ q787 _ _ q764 q792 (Tropic.Step.cmp_link _ q19 _ _ q843 q800) _ (@Tropic.Mag.plus q14 _ q19 _
        (@Tropic.Mag.weak q14 _ q19 q19 _ _ q763 _ _ q787 q843 q800 (Tropic.Mag.rootMark q14 q19)) _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q764 _ _ q763 q845 q786 (Tropic.Mag.rootMark q14 q19))) (@Tropic.checked q14 _ _ 15 rfl rfl)) :);
        have q848 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q763 q847 :); have q849 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 _ _ _ _ q769) (Tropic.Pack.spot (Nat.pow 15 5)) q848 :); have q853 := (fun
        (q844 : ¬Tropic.Cmp q14 q19 (left s (q743 q759)) (Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) => have q850 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q811 q844 :); have q851 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 7))) q810 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q850 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h => Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6 (fun h => right s (q743 q759)) q29)) }) false (left s (q743 q759)) true
        (Tropic.Pack.spot (Nat.pow 15 1)) q764 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.spot
        (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q849 _ q851) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q786 :) :); have q854 := (Tropic.Mag.weak _ _ _ _ _ _ q764 _ _ q811 (Classical.byContradiction q853) q786 (Tropic.Mag.rootMark q14 q19) :); have q857 := (fun (q784 : Tropic.Promo q14 true
        (Tropic.Op.sub q14 (right s (q743 q759)) (hi s)) (hi s)) => have q855 := (Tropic.Mag.plus _ _ _ _ q854 _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q811 _ _ q787 (@Tropic.Step.promo_cmp q14 _ _ _ q784) (@Tropic.Step.cmp_link q14 q19 _ _
        (Classical.byContradiction q853) q786) (Tropic.Mag.rootMark q14 q19)) :); have q856 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 7 _ 15 rfl rfl) _ _ q764 q792 (Tropic.Step.cmp_link _ q19 _ _ q843 q800) _ q855
        (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q856 :) :); have q858 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q783 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))
        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q787 q857) :); have q859 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q777 _ q858 :); have q862 := (fun (q860 : Tropic.Good q14 true false (Tropic.Op.sub q14
        (right s (q743 q759)) (hi s))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q853) q786 (@Tropic.Step.sign_zero q14 _ q860 q835) :); have q864 := (fun (q761 : ¬Tropic.Cmp q14 q19 (Tropic.Op.sub q14 (right s (q743 q759))
        (hi s)) (lo s)) => have q773 := (Tropic.Lin.ofSmall _ _ true _ false _ _ q772 q761 :); have q774 := (Tropic.Lin.plus _ _ _ _ _ q771 (Tropic.Pack.spot (Nat.pow 15 2)) q773 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q22 fun h => left s (q743 q759)) (Tropic.fork q14 2 q23 fun h => Tropic.Op.sub q14 (right s (q743 q759)) (hi s))) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q759))) fun h => Tropic.Op.sub q14 (right s (q743 q759)) (left s (q743 q759))) (Tropic.fork q14 6 (fun h => right s (q743 q759)) q29)) }) true (Tropic.Op.sub q14 (right s (q743 q759))
        (hi s)) false (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q14 _ 3 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot
        (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2)))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q774 _ q859) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q862 :) :); have q865 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q864) (@Tropic.Step.cmp_link q14 q19 _ _ (Classical.byContradiction q853) q786) :);
        have q866 := (Tropic.Mag.weak _ _ _ _ _ _ q772 _ _ q788 (@lo_mod G s) q865 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q867 := (Tropic.Mag.plus _ _ _ _ q866 _ (@Tropic.Mag.plus q14 _ _ _
        (@Tropic.Mag.weak q14 _ _ q19 _ _ q764 _ _ q811 (Classical.byContradiction q853) q786 (Tropic.Mag.twoMark q14 (Scale.v G))) _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q811 _ _ q772 (Classical.byContradiction q864)
        (@Tropic.Step.cmp_link q14 q19 _ _ (Classical.byContradiction q853) q786) (Tropic.Mag.twoMark q14 (Scale.v G)))) :); have q869 := (Tropic.Mag.forceOut _ _ _ _ _ _ q788 _ _ q764 q760 q17 _ q867 q868 :);
        (Tropic.Mag.finish _ _ q869 :) :); (Classical.byContradiction q870 :) :); have q872 := (@Plot.app _ _ _ _ _ _ _ _ q758 q871 (plot_proof q871) :); have q928 := (fun (q873 : Obj.El q741.obj) => have q877 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s (q743 q873)) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q873))) fun h => left s (q743 q873)) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s (q743 q873)) (left s (q743 q873)))) }) 0 (hi s) 15 rfl rfl :);
        have q878 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s (q743 q873)) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) q22))
                                                 (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q873))) fun h => left s (q743 q873)) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s
        (q743 q873)) (left s (q743 q873)))) }) 3 q15 15 rfl rfl :); have q881 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s (q743 q873)) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q873))) fun h => left s (q743 q873)) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s (q743 q873)) (left s (q743 q873)))) }) 1 (right s (q743 q873)) 15 rfl rfl :);
        have q882 := (Tropic.checked q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s (q743 q873)) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) q22))
                                              (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q873))) fun h => left s (q743 q873)) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s
        (q743 q873)) (left s (q743 q873)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl :); have q886 := (Tropic.Lin.rzPlus _ _ _
        (@Tropic.Lin.rzNeg q14 _ _ (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 7 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 5 _ 15 rfl rfl) _ _ q881 (@Tropic.Op.subRow q14 _ _))) _ (@Tropic.Lin.radd q14 _ _ _
        (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) _ _ q877 _ _ q881 (@Tropic.Op.subRow q14 _ _)) :); have q887 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 4 _ 15 rfl rfl) _ _
        (@Tropic.spot_intro q14 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 6 _ 15 rfl rfl) (@Tropic.Op.subRow q14 _ _)) _ q886 :); have q888 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) _ q887 :);
        have q891 := (Tropic.Lin.ofZero _ _ false (right s (q743 q873)) _ (@Tropic.Lin.rzNeg q14 _ _ (@Tropic.Lin.radd q14 _ _ _ (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) _ _ q877 _ _ q881 (@Tropic.Op.subRow q14 _ _))) :);
        have q893 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s (q743 q873)) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) q22))
                                                 (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q873))) fun h => left s (q743 q873)) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s
        (q743 q873)) (left s (q743 q873)))) }) 2 (Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) 15 rfl rfl :); have q904 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s (q743 q873)) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q873))) fun h => left s (q743 q873)) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s (q743 q873)) (left s (q743 q873)))) }) 6 (lo s) 15 rfl rfl :);
        have q906 := (Tropic.spot_intro q14 ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s (q743 q873)) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) q22))
                                                 (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q873))) fun h => left s (q743 q873)) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s
        (q743 q873)) (left s (q743 q873)))) }) 4 (Tropic.Op.sub q14 (lo s) (left s (q743 q873))) 15 rfl rfl :); have q907 := (@Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 (lo s) (left s (q743 q873)))) (Tropic.Op.leSub q14 (lo s)
        (left s (q743 q873))) (@And.left _ _ (@cell_bounds G s _)) :); have q908 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) _ _ _ q906 q907 :); have q910 := (Tropic.Op.ltNot q14 (left s (q743 q873))
        (right s (q743 q873)) :); have q911 := (And.left (And.right (@cell_bounds G s (q743 q873))) :); have q913 := (fun (q909 : ¬Tropic.Good q14 true false (Tropic.Op.sub q14 (right s (q743 q873)) (left s (q743 q873)))) =>
        Iff.mp q910 q911 (@Iff.mpr _ _ (@Tropic.Op.leSub q14 _ _) (@Tropic.Step.sign_cover q14 _ q909)) :); have q914 := (Tropic.spot_intro q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s (q743 q873)) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q873))) fun h => left s (q743 q873)) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s (q743 q873)) (left s (q743 q873)))) }) 7 (Tropic.Op.sub q14 (right s (q743 q873))
        (left s (q743 q873))) 15 rfl rfl :); have q915 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) _ _ _ q914 (Classical.byContradiction q913) :); have q925 := (Tropic.checked q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s (q743 q873)) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q873))) fun h => left s (q743 q873)) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s (q743 q873)) (left s (q743 q873)))) }) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl :); have q927 := (fun (q874 : ¬Scale.Mod G (right s (q743 q873))) => have q876 := (Tropic.Step.cmp_z q14 (Scale.v G) (right s
        (q743 q873)) q15 q874 :); have q884 := (fun (q875 : Tropic.Cmp q14 q19 (right s (q743 q873)) (hi s)) => have q879 := (Tropic.Mag.weak _ _ _ _ _ _ q877 _ _ q878 (@hi_mod G s) (Tropic.Step.cmp_link _ _ _ _ q875 q876)
        (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q880 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 1 _ 15 rfl rfl) _ _ q877 q875 q876 (Tropic.Mag.twoMark q14 (Scale.v G)) :);
        have q883 := (Tropic.Mag.forceOut _ _ _ _ _ _ q878 _ _ q881 q874 q17 _ (Tropic.Mag.plus _ _ _ _ q879 _ q880) q882 :); (Tropic.Mag.finish _ _ q883 :) :); have q892 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q877 q884 :);
        have q897 := (fun (q890 : ¬Tropic.Cmp q14 q19 (right s (q743 q873)) (Tropic.Op.sub q14 (right s (q743 q873)) (hi s))) => have q894 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q893 q890 :); have q895 := (Tropic.Lin.plus _ _ _ _
        (Tropic.Pack.spot (Nat.pow 15 0)) q892 (Tropic.Pack.spot (Nat.pow 15 2)) q894 :); (Tropic.Lin.finish _ _ _ _ false _ q881 _ (Tropic.Lin.plus _ _ _ _ _ q891 _ q895) 0 (@Tropic.checked q14 _ _ 15 rfl rfl) q876 :) :);
        have q898 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q897) q876 :); have q903 := (fun (q889 : Tropic.Promo q14 false (Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) (lo s)) =>
        have q899 := (Tropic.Step.cmp_link _ q19 _ _ (@Tropic.Step.promo_cmp q14 _ _ _ q889) q898 :); have q900 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 6 _ 15 rfl rfl) _ _ q878 (@lo_mod G s) q899 (Tropic.Mag.rootMark q14
        (Scale.v G)) :); have q901 := (Tropic.Mag.plus _ _ _ _ q900 _ (@Tropic.Mag.plus q14 _ _ _ (@Tropic.Mag.weak q14 _ _ q19 _ _ q881 _ _ q893 (Classical.byContradiction q897) q876 (Tropic.Mag.twoMark q14 (Scale.v G))) _
        (@Tropic.Mag.weak q14 _ _ q19 _ _ q893 _ _ (@Tropic.spot_intro q14 _ 6 _ 15 rfl rfl) (@Tropic.Step.promo_cmp q14 _ _ _ q889) q898 (Tropic.Mag.twoMark q14 (Scale.v G)))) :);
        have q902 := (Tropic.Mag.forceOut _ _ _ _ _ _ q878 _ _ q881 q874 q17 _ q901 (@Tropic.checked q14 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q902 :) :); have q905 := (Tropic.Lin.plus _ _ _ _ _ q888 (Tropic.Pack.spot (Nat.pow 15 6))
        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q904 q903) :); have q920 := (fun (q918 : Tropic.Good q14 true false (Tropic.Op.sub q14 (right s (q743 q873)) (hi s))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q897) q876
        (@Tropic.Step.sign_zero q14 _ q918 (@Iff.mp _ _ (@Tropic.Op.leSub q14 _ _) (@And.right _ _ (And.right (@cell_bounds G s (q743 q873)))))) :); have q922 := (fun (q885 : ¬Tropic.Promo q14 true (Tropic.Op.sub q14 (right s (q743 q873))
        (hi s)) (hi s)) => have q916 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) q915 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (@Tropic.Lin.ofNotPromo q14 _ _ _ _ _ q877 q885) :);
        have q917 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q908 _ q916 :); (Tropic.Lin.finish q14
        ({ base := 15, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 q29 fun h => right s (q743 q873)) (Tropic.fork q14 2 (fun h => Tropic.Op.sub q14 (right s (q743 q873)) (hi s)) q22)) (Tropic.fork q14 5 (Tropic.fork q14 4
        (fun h => Tropic.Op.sub q14 (lo s) (left s (q743 q873))) fun h => left s (q743 q873)) (Tropic.fork q14 6 q23 fun h => Tropic.Op.sub q14 (right s (q743 q873)) (left s (q743 q873)))) }) true (Tropic.Op.sub q14 (right s (q743 q873))
        (hi s)) false (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q14 _ 2 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot
        (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 6)))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))) (Tropic.Lin.plus _ _ _ _ _ q905 _ q917) 0
        (@Tropic.checked q14 _ _ 15 rfl rfl) q920 :) :); have q923 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q922) :); have q924 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q881 _ _ q893
        (Classical.byContradiction q897) q876 (Tropic.Mag.rootMark q14 q19)) _ (@Tropic.Mag.weak q14 _ q19 q19 _ _ q893 _ _ q877 q923 q898 (Tropic.Mag.rootMark q14 q19)) :); have q926 := (Tropic.Mag.forceOut _ _ _ _ _ _ q877 _ _ q881 q884
        (Tropic.Step.cmp_link _ q19 _ _ q923 q898) _ q924 q925 :); (Tropic.Mag.finish _ _ q926 :) :); (Classical.byContradiction q927 :) :); have q929 := (@Plot.app _ _ _ _ _ _ _ _ q872 q928 (plot_proof q928) :); have q932 := (fun
        (q930 : Obj.El q741.obj) (q931 : Probe) => l q931 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q929 (l q741)) q932 (@plot_proof _ (fun i => Legal f) q932) :) :);
        (@plot_fun q740 (fun i => Obj.El q9) (fun i x => Piece G) (internalSpace Dyn) Piece.space (fun i => instLawElInternalSpaceDyn q9) (fun i x => Piece.instLawSpace) (fun i i_1 => Piece.window (left s i_1) (right s i_1) (q675 i_1)
           (q732 i_1) f q351) q934 :)
      have q938 := fun (q737 : Obj.El (fixed ℝ)) => @id (@Piece.Layer.Rule.Goal G Eq _ q737 ((Piece.window (lo s) (hi s) q738 q739 f q351).val q737) (@Piece.val G (@Piece.mix G q9 (@HMeasure.count q9 (@HFinset.univ q9 q354)) _ _ (fun i =>
        Piece.window (left s i) (right s i) (q675 i) (q732 i) f q351) q936) q737)) (q0 q737)
      exact Eq.mpr (id q736) (Piece.Layer.both q938)); intro t)
  split
  · next h =>
      obtain ⟨i,hi⟩ := Inside.exists_has h
      refine (Scale.sum_spike i (f t)).symm.trans ?_
      (suffices q0 : ∀ (i_1 : Obj.El (cell s)), (if i = i_1 then f t else 0) = if left s i_1 < t ∧ t ≤ right s i_1 then f t else 0 from (by
          set_option backward.isDefEq.respectTransparency false in
          let q3 := cell s
          have q9 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El q3) (q4 : Plot q2) => have q5 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q3 q1 :); have q6 := (Plot.app (Plot.app (legal_internal_eq q1) q5)
            (@legal_auto _ _ _ (instAllLegalEl q3) i q1) :); have q7 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (f t) q1 :); (plot_ite (Plot.app q6 q4) q7 (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q1) :)
          have q10 := @legal_fun (Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 =>
            if i = i_1 then f t else 0) q9
          have q11 := @instSmallCell G s
          have q12 := @Scale.small_hFinite _ _ q11
          let q13 := @HFinset.univ q3 q12
          have q14 := @testable_sub _ (HFinset.pred q13) (@Scale.Small.testable _ _ q11)
          have q15 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q14
          have q16 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q11)
          have q17 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q13)) (fun i_1 => if i = i_1 then f t else 0) q10
          have q24 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Finset ℝ)))
          have q30 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
          let q35 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
          have q46 := fun (q18 : Probe) (q19 : Obj.El q18.obj → Obj.El q3) (q20 : Plot q19) => have q21 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q18 :); have q23 := (fun (q22 : Obj.El q18.obj) =>
            @left._proof_1 G s (q19 q22) :); have q25 := (@legal_auto _ _ _ q24 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) Transfer.Prog.empty s.points) q18 :); have q26 := (Transfer.Prog.plot_push _ (fun
            (ρ : (_ : PUnit.{1}) × Finset ℝ) => { i : ↥ρ.2 // low ρ.2 < i.val }) q25 q20 :); have q27 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => left s (q19 i)) q21 (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q26) :);
            have q28 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) t q18 :); have q29 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q27 q28) :); have q31 := (@legal_auto _ _ _ q30
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty t) q18 :); have q34 := (fun (q32 : Obj.El q18.obj) => @ival._proof_1 (fixed ℝ) (HFinset.pred s.points) (ival (q19 q32)) :); have q36 := (@legal_auto _ _ _
            (instAllLegalEl (fixed (Option (Sigma q35)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q35 (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ))
            (HFinset.pred s.points)) q18 :); have q38 := (fun (q37 : Obj.El q18.obj) => @ival._proof_1 (index s) (cellPred s) (q19 q37) :); have q39 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q35)))) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type) q35 (IPred (index s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (index s)) (cellPred s)) q18 :); have q40 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
            Subtype ρ.2) (fun i => ISub (cellPred s)) _ _ q39 q20 :); have q41 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred s.points)) _ (fun i => ival (q19 i)) q36
            (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q40) :); have q42 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => right s (q19 i)) q31 (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q41) :);
            have q43 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q42 :); have q44 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (f t) q18 :);
            (@plot_ite q18 (fun i => Scale.R G) (Space.witness (internalSpace Dyn)) _ (fun i => left s (q19 i) < t ∧ t ≤ right s (q19 i)) (fun i => instDecidableAnd) (fun i => f t) (fun i => 0) (Plot.app (Plot.app
               (legal_and q18) q29) q43) q44 (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q18) :)
          let q47 := fun i => if left s i < t ∧ t ≤ right s i then f t else 0
          have q48 := @legal_fun (Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) q47 q46
          have q49 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q13)) q47 q48
          have q50 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ (@instSupportCount q3 q13)
          have q51 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q17 q49 True.intro q0))
      intro j
      split
      · next e => cases e; exact (if_pos hi).symm
      · next e => exact (if_neg (fun g => e (hi.unique g))).symm
  · next h =>
      (suffices q0 : ∀ (i : Obj.El (cell s)), 0 = if left s i < t ∧ t ≤ right s i then f t else 0 from (by
          set_option backward.isDefEq.respectTransparency false in
          let q1 := cell s
          have q2 := @Scale.small_hFinite _ _ (@instSmallCell G s)
          let q3 := @HMeasure.count q1 (@HFinset.univ q1 q2)
          have q4 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ (@instSmallCell G s))
          let q5 : ((Obj.El q1 → Scale.R G) → Scale.R G) := reval q3
          have q6 := @testable_sub _ (@HFinset.pred q1 (@HFinset.univ q1 q2)) (@Scale.Small.testable _ _ (@instSmallCell G s))
          have q7 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q6
          have q8 := @Sums.zero (Scale.R G) Scale.instFieldR (Obj.El q1) q5 (instSummatorRElReval q3)
          have q15 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Finset ℝ)))
          have q21 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
          let q26 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
          have q37 := fun (q9 : Probe) (q10 : Obj.El q9.obj → Obj.El q1) (q11 : Plot q10) => have q12 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q9 :); have q14 := (fun (q13 : Obj.El q9.obj) =>
            @left._proof_1 G s (q10 q13) :); have q16 := (@legal_auto _ _ _ q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) Transfer.Prog.empty s.points) q9 :); have q17 := (Transfer.Prog.plot_push _ (fun
            (ρ : (_ : PUnit.{1}) × Finset ℝ) => { i : ↥ρ.2 // low ρ.2 < i.val }) q16 q11 :); have q18 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => left s (q10 i)) q12 (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q17) :);
            have q19 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) t q9 :); have q20 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q18 q19) :); have q22 := (@legal_auto _ _ _ q21
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty t) q9 :); have q25 := (fun (q23 : Obj.El q9.obj) => @ival._proof_1 (fixed ℝ) (HFinset.pred s.points) (ival (q10 q23)) :); have q27 := (@legal_auto _ _ _
            (instAllLegalEl (fixed (Option (Sigma q26)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q26 (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ))
            (HFinset.pred s.points)) q9 :); have q29 := (fun (q28 : Obj.El q9.obj) => @ival._proof_1 (index s) (cellPred s) (q10 q28) :); have q30 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q26)))) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type) q26 (IPred (index s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (index s)) (cellPred s)) q9 :); have q31 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
            Subtype ρ.2) (fun i => ISub (cellPred s)) _ _ q30 q11 :); have q32 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred s.points)) _ (fun i => ival (q10 i)) q27
            (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q31) :); have q33 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => right s (q10 i)) q22 (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q32) :);
            have q34 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q33 :); have q35 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (f t) q9 :);
            (@plot_ite q9 (fun i => Scale.R G) (Space.witness (internalSpace Dyn)) _ (fun i => left s (q10 i) < t ∧ t ≤ right s (q10 i)) (fun i => instDecidableAnd) (fun i => f t) (fun i => 0) (Plot.app (Plot.app
               (legal_and q9) q20) q34) q35 (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q9) :)
          let q38 := fun i => if left s i < t ∧ t ≤ right s i then f t else 0
          have q39 := @legal_fun (Obj.El q1) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q1) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) q38 q37
          have q40 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El q1) q5 (instSummatorRElReval q3) q38 q39
          have q41 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q7 q4 _ (@instSupportCount q1 (@HFinset.univ q1 q2))
          have q42 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq q5 false) _ _ _ _ q8 q40 True.intro q0))
      exact fun _ => (if_neg (fun g => h (Has.inside g))).symm

theorem lineInt_step (s : Grain G) (f : ℝˢ → G.R) (g : s.cell → G.R)
    (e : ∀ i t, s.Has i t → f t = g i) (l : Legal f) :
    lineInt (ma := by (set_option backward.isDefEq.respectTransparency false in
            have q2 := fun (q1 : ¬Scale.Mod G (lo s)) => q1 (@lo_mod G s)
            exact Classical.byContradiction q2)) (mb := by (set_option backward.isDefEq.respectTransparency false in
            have q2 := fun (q1 : ¬Scale.Mod G (hi s)) => q1 (@hi_mod G s)
            exact Classical.byContradiction q2)) s.lo s.hi f = Scale.sum (fun i => s.mass i * g i) := by
  rw [lineInt_cells (l := by exact fun I => l I) s f]
  congr 1; funext i
  rw [mass, ← lineInt_const (ma := s.left_mod i) (mb := s.right_mod i)
    (s.left_lt_right i).le]
  (suffices q0 : ∀ (t : Obj.El (fixed ℝ)), (if left s i < t ∧ t ≤ right s i then f t else 0) = if left s i < t ∧ t ≤ right s i then g i else 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q2 := left s i
      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
      let q6 := Tropic.Step.one q5
      have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
      let q10 := Tropic.Step.two q5
      let q11 := right s i
      let q12 := Tropic.Op.sub q5 q11 (hi s)
      let q13 := fun (h : ℕ) => q6
      let q14 := fun (h : ℕ) => q12
      let q15 := fun (h : ℕ) => Tropic.Op.sub q5 (lo s) q2
      let q16 := Tropic.Op.sub q5 q11 q2
      let q17 := fun (h : ℕ) => q16
      let q18 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 q13 fun h => q2) (Tropic.fork q5 2 (fun h => lo s) q14)) (Tropic.fork q5 5 (Tropic.fork q5 4 q15 q17) (Tropic.fork q5 6 (fun h =>
        q11) fun h => hi s)) }
      have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q18 5 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 6 q11 15 rfl rfl) (Tropic.Op.subRow q5 q11 q2)
      have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q18 3 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7 (hi s) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 6 q11 15 rfl rfl) (Tropic.Op.subRow q5 q11 (hi s))
      have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
      have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 15 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ q21
      have q25 := Tropic.spot_intro q5 q18 4 (Tropic.Op.sub q5 (lo s) q2) 15 rfl rfl
      have q26 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (lo s) q2)) (Tropic.Op.leSub q5 (lo s) q2) (@And.left _ _ (@cell_bounds G s i))
      have q29 := fun (q27 : ¬Tropic.Good q5 true false q16) => Iff.mp (Tropic.Op.ltNot q5 q2 q11) (And.left (@And.right _ _ (@cell_bounds G s i))) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q11 q2) (@Tropic.Step.sign_cover q5 q16 q27))
      have q30 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q18 5 q16 15 rfl rfl) (Classical.byContradiction q29)
      have q45 := fun (q42 : Tropic.Good q5 false false q16) => have q43 := (@Iff.mpr _ (Tropic.Good q5 true true q16) (Tropic.Op.leSub q5 q11 q2) (Tropic.Step.of_zero _ _ true q42) :);
        (Iff.mp (Tropic.Op.ltNot q5 q2 q11) (And.left (@And.right _ _ (@cell_bounds G s i))) q43 :)
      have q71 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q11 (hi s)) (And.right (@And.right _ _ (@cell_bounds G s i)))
      have q82 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q5 q18 3 q12 15 rfl rfl) q71
      have q87 := fun (q85 : Tropic.Good q5 true true q16) => Iff.mp (Tropic.Op.ltNot q5 q2 q11) (And.left (@And.right _ _ (@cell_bounds G s i))) (@Iff.mpr _ _ (Tropic.Op.leSub q5 q11 q2) q85)
      have q117 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
      have q119 := fun (q1 : ¬Scale.Mod G q2) => have q37 := (fun (q32 : Tropic.Cmp q5 q10 q2 (hi s)) => have q33 := (Tropic.Step.cmp_link _ _ _ _ q32 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
        (Tropic.spot_intro q5 q18 7 (hi s) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q6 15 rfl rfl) (@hi_mod G s) q33 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _
        (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7 (hi s) 15 rfl rfl) q32 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _
        (Tropic.spot_intro q5 q18 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) (@Tropic.checked q5 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :);
        have q54 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q18 7 (hi s) 15 rfl rfl) q37 :); have q78 := (fun (q39 : Tropic.Promo q5 false q16 (lo s)) => have q46 := (Tropic.Step.cmp_link _ q10 _ _
        (Tropic.Step.promo_cmp _ _ _ _ q39) q45 :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 (lo s) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q6 15 rfl rfl) (@lo_mod G s) q46 (Tropic.Mag.rootMark q5
        (Scale.v G)) :); have q51 := (fun (q49 : Tropic.Cmp q5 q10 q2 q16) => have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) q1 q8 _
        (@Tropic.Mag.plus q5 q18 _ _ q47 _ (@Tropic.Mag.plus q5 q18 _ _ (@Tropic.Mag.weak q5 q18 _ q10 q16 _ (Tropic.spot_intro q5 q18 5 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 (lo s) 15 rfl rfl)
        (Tropic.Step.promo_cmp _ _ _ _ q39) q45 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q18 _ q10 q2 _ (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) q16 _ (Tropic.spot_intro q5 q18 5 q16 15 rfl rfl) q49
        (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofSmall _ _ false _ false _ _
        (Tropic.spot_intro q5 q18 5 q16 15 rfl rfl) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q18 _ q2 _ q21) (Tropic.Pack.spot (Nat.pow 15 5)) q52 :); have q58 := (fun (q48 : ¬Tropic.Cmp q5 q10 q2 q12) =>
        have q55 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q18 3 q12 15 rfl rfl) q48 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q54 (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 3))) q55 :); (Tropic.Lin.finish q5 q18 false q2 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
        (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) 0 (@Tropic.checked q5 q18 _ 15 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
        (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q12 15 rfl rfl) (Classical.byContradiction q58) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
        have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q64 := (fun (q41 : Tropic.Cmp q5 q10 q12 (lo s)) => have q61 := (Tropic.Mag.weak _ _ _ _ _ _
        (Tropic.spot_intro q5 q18 3 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 (lo s) 15 rfl rfl) q41 q60 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q62 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q59 _ q61) :);
        have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) q1 q8 _ q62 (@Tropic.checked q5 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :);
        have q65 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q18 2 (lo s) 15 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q22) (Tropic.Pack.spot (Nat.pow 15 2)) q65 :);
        have q73 := (fun (q70 : Tropic.Good q5 true false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Step.sign_zero _ _ q70 q71) :); have q75 := (fun
        (q40 : ¬Tropic.Promo q5 true q12 (hi s)) => have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 7 (hi s) 15 rfl rfl) q40 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q30
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q25 q26) _ q68 :);
        (Tropic.Lin.finish q5 q18 true q12 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q18 3 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
        (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))
        (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))
        (Tropic.Lin.plus _ _ _ _ _ q66 _ q69) 0 (@Tropic.checked q5 q18 _ 15 rfl rfl) q73 :) :); have q76 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _
        (Tropic.spot_intro q5 q18 7 (hi s) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) q37 (Tropic.Step.cmp_link _ q10 _ _ q76 q60) _ (@Tropic.Mag.plus q5 q18 q10 _ (@Tropic.Mag.weak q5 q18 q10 q10 q2 _
        (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q18 3 q12 15 rfl rfl) (Classical.byContradiction q58) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.rootMark q5 q10)) _
        (@Tropic.Mag.weak q5 q18 q10 q10 q12 _ (Tropic.spot_intro q5 q18 3 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7 (hi s) 15 rfl rfl) q76 q60 (@Tropic.Mag.rootMark q5 q10))) (@Tropic.checked q5 q18 _ 15 rfl rfl) :);
        (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 (lo s) 15 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q18 _ q16 _ q22) (Tropic.Pack.spot
        (Nat.pow 15 2)) q79 :); have q89 := (fun (q38 : ¬Tropic.Promo q5 true q16 (hi s)) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 7 (hi s) 15 rfl rfl) q38 :); have q83 := (Tropic.Lin.plus _ _ _ _
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))
        (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q25 q26) _ q83 :); (Tropic.Lin.finish q5 q18 true q16 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q18 5 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q84) 0 (@Tropic.checked q5 q18 _ 15 rfl rfl) q87 :) :); have q90 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q89) :);
        have q94 := (fun (q92 : Tropic.Cmp q5 q10 q2 q16) => have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 7 (hi s) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) q37
        (Tropic.Step.cmp_link _ q10 _ _ q90 q45) _ (@Tropic.Mag.plus q5 q18 q10 _ (@Tropic.Mag.weak q5 q18 q10 q10 q16 _ (Tropic.spot_intro q5 q18 5 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7 (hi s) 15 rfl rfl) q90 q45
        (@Tropic.Mag.rootMark q5 q10)) _ (@Tropic.Mag.weak q5 q18 q10 q10 q2 _ (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) q16 _ (Tropic.spot_intro q5 q18 5 q16 15 rfl rfl) q92 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1)
        (@Tropic.Mag.rootMark q5 q10))) (@Tropic.checked q5 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :); have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q18 5 q16 15 rfl rfl) q94 :);
        have q96 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q18 _ q2 _ q21) (Tropic.Pack.spot (Nat.pow 15 5)) q95 :); have q100 := (fun (q91 : ¬Tropic.Cmp q5 q10 q2 q12) => have q97 := (Tropic.Lin.ofSmall _ _ false _ true _ _
        (Tropic.spot_intro q5 q18 3 q12 15 rfl rfl) q91 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q97 :);
        (Tropic.Lin.finish q5 q18 false q2 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))
        (Tropic.Lin.plus _ _ _ _ _ q96 _ q98) 0 (@Tropic.checked q5 q18 _ 15 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) _ _
        (Tropic.spot_intro q5 q18 3 q12 15 rfl rfl) (Classical.byContradiction q100) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.rootMark q5 q10) :); have q102 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q100)
        (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q105 := (fun (q31 : Tropic.Promo q5 true q12 (hi s)) => have q103 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q18 3 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7
        (hi s) 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q31) q102 (Tropic.Mag.rootMark q5 q10) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 7 (hi s) 15 rfl rfl) _ _
        (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) q37 (Tropic.Step.cmp_link _ q10 _ _ q90 q45) _ (Tropic.Mag.plus _ _ _ _ q101 _ q103) (@Tropic.checked q5 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :) :);
        have q106 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 7 (hi s) 15 rfl rfl) q105 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q30 (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 7))) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q25 q26) _ q107 :); have q111 := (fun (q109 : Tropic.Good q5 true false q12) =>
        Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q100) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Step.sign_zero _ _ q109 q71) :); have q113 := (fun (q9 : ¬Tropic.Cmp q5 q10 q12 (lo s)) =>
        have q23 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q18 2 (lo s) 15 rfl rfl) q9 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q22) (Tropic.Pack.spot (Nat.pow 15 2)) q23 :);
        (Tropic.Lin.finish q5 q18 true q12 false (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q5 _ 3 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
        (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))
        (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))
        (Tropic.Lin.plus _ _ _ _ _ q24 _ q108) 0 (@Tropic.checked q5 q18 _ 15 rfl rfl) q111 :) :); have q114 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q102 :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _
        (Tropic.spot_intro q5 q18 2 (lo s) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q6 15 rfl rfl) (@lo_mod G s) q114 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q116 := (Tropic.Mag.plus _ _ _ _ q115 _ (@Tropic.Mag.plus q5 q18 _ _
        (@Tropic.Mag.weak q5 q18 _ q10 q2 _ (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q18 3 q12 15 rfl rfl) (Classical.byContradiction q100) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5
        (Scale.v G))) _ (@Tropic.Mag.weak q5 q18 _ q10 q12 _ (Tropic.spot_intro q5 q18 3 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 (lo s) 15 rfl rfl) (Classical.byContradiction q113) q102 (Tropic.Mag.twoMark q5 (Scale.v G)))) :);
        have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) q1 q8 _ q116 q117 :); (Tropic.Mag.finish _ _ q118 :)
      have q123 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q11) (Tropic.fork q5 2 q14 q13)) (Tropic.fork q5 5 (Tropic.fork q5 4 q15 fun h => q2)
        (Tropic.fork q5 6 (fun h => lo s) q17)) }) 0 (hi s) 15 rfl rfl
      have q124 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q11) (Tropic.fork q5 2 q14 q13)) (Tropic.fork q5 5 (Tropic.fork q5 4 q15 fun h => q2)
        (Tropic.fork q5 6 (fun h => lo s) q17)) }) 3 q6 15 rfl rfl
      have q130 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q16 _ (@Tropic.spot_intro q5 _ 7 q16 15 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 5 q2 15 rfl rfl) q11 _ (@Tropic.spot_intro q5 _ 1 q11 15 rfl rfl)
        (Tropic.Op.subRow q5 q11 q2))) _ (@Tropic.Lin.radd q5 _ q12 _ (@Tropic.spot_intro q5 _ 2 q12 15 rfl rfl) _ _ q123 q11 _ (@Tropic.spot_intro q5 _ 1 q11 15 rfl rfl) (Tropic.Op.subRow q5 q11 (hi s)))
      have q131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 15 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 5 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ q130
      have q134 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q12 _ (@Tropic.spot_intro q5 _ 2 q12 15 rfl rfl) _ _ q123 q11 _ (@Tropic.spot_intro q5 _ 1 q11 15 rfl rfl) (Tropic.Op.subRow q5 q11
        (hi s))))
      have q136 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q11) (Tropic.fork q5 2 q14 q13)) (Tropic.fork q5 5 (Tropic.fork q5 4 q15 fun h => q2)
        (Tropic.fork q5 6 (fun h => lo s) q17)) }) 2 q12 15 rfl rfl
      have q147 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q11) (Tropic.fork q5 2 q14 q13)) (Tropic.fork q5 5 (Tropic.fork q5 4 q15 fun h => q2)
        (Tropic.fork q5 6 (fun h => lo s) q17)) }) 6 (lo s) 15 rfl rfl
      have q149 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q11) (Tropic.fork q5 2 q14 q13)) (Tropic.fork q5 5 (Tropic.fork q5 4 q15 fun h => q2)
        (Tropic.fork q5 6 (fun h => lo s) q17)) }) 4 (Tropic.Op.sub q5 (lo s) q2) 15 rfl rfl
      have q158 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q11) (Tropic.fork q5 2 q14 q13)) (Tropic.fork q5 5 (Tropic.fork q5 4 q15 fun h => q2)
        (Tropic.fork q5 6 (fun h => lo s) q17)) }) 1 q11 15 rfl rfl
      have q160 := Tropic.checked q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q11) (Tropic.fork q5 2 q14 q13)) (Tropic.fork q5 5 (Tropic.fork q5 4 q15 fun h => q2) (Tropic.fork q5 6
        (fun h => lo s) q17)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
      have q162 := fun (q120 : ¬Scale.Mod G q11) => have q128 := (fun (q121 : Tropic.Cmp q5 q10 q11 (hi s)) => have q122 := (Tropic.Step.cmp_link _ _ _ _ q121 (Tropic.Step.cmp_z q5 (Scale.v G) q11 q6 q120) :);
        have q125 := (Tropic.Mag.weak _ _ _ _ _ _ q123 _ _ q124 (@hi_mod G s) q122 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q11 15 rfl rfl) _ _ q123 q121
        (Tropic.Step.cmp_z q5 (Scale.v G) q11 q6 q120) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 q6 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 q11 15 rfl rfl) q120 q8 _
        (Tropic.Mag.plus _ _ _ _ q125 _ q126) (@Tropic.checked q5 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q127 :) :); have q135 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q123 q128 :); have q140 := (fun
        (q133 : ¬Tropic.Cmp q5 q10 q11 q12) => have q137 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q136 q133 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q135 (Tropic.Pack.spot (Nat.pow 15 2)) q137 :);
        (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q11 15 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q134 _ q138) 0 (@Tropic.checked q5 _ _ 15 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q11 q6 q120) :) :);
        have q141 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q140) (Tropic.Step.cmp_z q5 (Scale.v G) q11 q6 q120) :); have q146 := (fun (q132 : Tropic.Promo q5 false q12 (lo s)) =>
        have q142 := (Tropic.Step.cmp_link _ q10 _ _ (Tropic.Step.promo_cmp _ _ _ _ q132) q141 :); have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 6 _ 15 rfl rfl) _ _ q124 (@lo_mod G s) q142 (Tropic.Mag.rootMark q5
        (Scale.v G)) :); have q144 := (Tropic.Mag.plus _ _ _ _ q143 _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.weak q5 _ _ q10 q11 _ (@Tropic.spot_intro q5 _ 1 q11 15 rfl rfl) q12 _ q136 (Classical.byContradiction q140) (Tropic.Step.cmp_z q5
        (Scale.v G) q11 q6 q120) (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 _ _ q10 q12 _ q136 _ _ (@Tropic.spot_intro q5 _ 6 _ 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q132) q141 (Tropic.Mag.twoMark q5 (Scale.v G)))) :);
        have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ q124 _ _ (@Tropic.spot_intro q5 _ 1 q11 15 rfl rfl) q120 q8 _ q144 (@Tropic.checked q5 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q145 :) :); have q148 := (Tropic.Lin.plus _ _ _ _ _
        (Tropic.Lin.ofZero _ _ true q12 _ q131) (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q147 q146) :); have q154 := (fun (q152 : Tropic.Good q5 true false q12) => Tropic.Step.cmp_link _ _ _ _
        (Classical.byContradiction q140) (Tropic.Step.cmp_z q5 (Scale.v G) q11 q6 q120) (Tropic.Step.sign_zero _ _ q152 q71) :); have q156 := (fun (q129 : ¬Tropic.Promo q5 true q12 (hi s)) => have q150 := (Tropic.Lin.plus _ _ _ _
        (Tropic.Pack.spot (Nat.pow 15 7)) (@Tropic.Lin.ofGood q5 _ _ q12 _ q16 _ (@Tropic.spot_intro q5 _ 7 q16 15 rfl rfl) (Classical.byContradiction q29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))
        (@Tropic.Lin.ofNotPromo q5 _ q12 _ _ _ q123 q129) :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q149 q26) _ q150 :); (Tropic.Lin.finish q5
        ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hi s) fun h => q11) (Tropic.fork q5 2 q14 q13)) (Tropic.fork q5 5 (Tropic.fork q5 4 q15 fun h => q2) (Tropic.fork q5 6 (fun h =>
        lo s) q17)) }) true q12 false (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q5 _ 2 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
        (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))
        (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))))
        (Tropic.Lin.plus _ _ _ _ _ q148 _ q151) 0 (@Tropic.checked q5 _ _ 15 rfl rfl) q154 :) :); have q157 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q156) :); have q159 := (Tropic.Mag.plus _ _ _ _
        (@Tropic.Mag.weak q5 _ q10 q10 q11 _ q158 q12 _ q136 (Classical.byContradiction q140) (Tropic.Step.cmp_z q5 (Scale.v G) q11 q6 q120) (Tropic.Mag.rootMark q5 q10)) _ (@Tropic.Mag.weak q5 _ q10 q10 q12 _ q136 _ _ q123 q157 q141
        (Tropic.Mag.rootMark q5 q10)) :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _ q123 _ _ q158 q128 (Tropic.Step.cmp_link _ q10 _ _ q157 q141) _ q159 q160 :); (Tropic.Mag.finish _ _ q161 :)
      have q164 := lineInt_layer _ _ _ (Classical.byContradiction q119) (Classical.byContradiction q162) (fun (q163 : Probe) => l q163)
      let q169 := fixed ℝ
      have q174 := fun (q165 : Probe) => have q172 := (fun (q166 : Probe) (q167 : Obj.El (Arr q166.obj q165.obj)) (q168 : Obj.El q166.obj → Obj.El q169) (q170 : Plot q168) => @legal_auto _ _ _ (Scale.instAllLegalR G) (g i) q166 :);
        (@plot_fun q165 (fun i => Obj.El q169) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn q169) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 x =>
           g i) q172 :)
      have q175 := lineInt_layer _ _ _ (@left_mod G s i) (@right_mod G s i) q174
      have q176 := congr (@congrArg _ (Scale.R G → Prop) _ _ Eq q164) q175
      have q178 := Classical.byContradiction q119
      have q179 := Classical.byContradiction q162
      have q181 := fun (q180 : Probe) => l q180
      have q182 := @left_mod G s i
      have q183 := @right_mod G s i
      have q185 := fun (q177 : Obj.El q169) => @id (Piece.Layer.Rule.Goal Eq q177 ((Piece.window q2 q11 q178 q179 f q181).val q177) ((Piece.window q2 q11 q182 q183 (fun x => g i) q174).val q177)) (q0 q177)
      exact Eq.mpr (id q176) (Piece.Layer.both q185)); intro t)
  split
  · exact e i t ‹_›
  · rfl

theorem sum_mass (s : Grain G) :
    Scale.sum s.mass = G.res s.hi - G.res s.lo := by
  simpa [lineInt_const s.lo_le_hi] using
    (s.lineInt_step (l := by exact fun I => plot_fun fun J r x a => legal_auto 1 J) (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)).symm

end NSA.Grain

namespace HX.Obj.Flag
variable {C : HX G κ} {κ₁ : HX.Sig G} {D : HX G κ₁} {V : C.Obj} {W : D.Obj}
variable {s : Grain G} {X X' : V.Flag} {Y : W.Flag}

theorem On.cell (hx : X.On s) {i : s.cell} {t} (h : s.Has i t) :
    X.cut t = X.cut (s.right i) := by
  rw [← h.ceil]
  exact (hx.ceil h.inside.2).symm

theorem On.ext (hx : X.On s) (hx' : X'.On s)
    (e : ∀ i, X.cut (s.right i) = X'.cut (s.right i)) : X = X' := by
  ext1 t
  rcases s.cases t with h | h | ⟨i,h⟩
  · rw [hx.low h,hx'.low h]
  · rw [hx.high h,hx'.high h]
  · rw [hx.cell h,hx'.cell h,e]

theorem On.cross (hx : X.On s) (hy : Y.On s)
    (h : V.Sub → W.Sub → G.R) (l : Legal h) :
    X.cross Y h =
      G.res s.lo * h ⊤ ⊤ - G.res s.hi * h ⊥ ⊥ +
      Scale.sum (fun i => s.mass i * h (X.cut (s.right i)) (Y.cut (s.right i))) := by
  rw [hx.within.cross (l := by exact fun I => l I) (ma := by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := fun (q1 : ¬Scale.Mod G (Grain.lo s)) => q1 (@Grain.lo_mod G s)
                                                   exact Classical.byContradiction q2)) (mb := by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := fun (q1 : ¬Scale.Mod G (Grain.hi s)) => q1 (@Grain.hi_mod G s)
                                                   exact Classical.byContradiction q2)) hy.within s.lo_le_hi h]
  congr 1
  exact s.lineInt_step (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) (Plot.app (Plot.app (Plot.app (legal_cut J) (legal_auto V J)) (legal_auto X J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (legal_cut J)
    (legal_auto W J)) (legal_auto Y J)) ‹Plot x›)) _ _ (fun _ _ e => by rw [hx.cell e,hy.cell e])

theorem On.lift (hx : X.On s)
    (h : V.Sub → G.R) (l : Legal h) :
    X.lift h =
      G.res s.lo * h ⊤ - G.res s.hi * h ⊥ +
      Scale.sum (fun i => s.mass i * h (X.cut (s.right i))) :=
  hx.cross (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (l J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) hx (fun x _ => h x)

/-- Values on cells in antitone order. -/
def Nested (v : s.cell → V.Sub) : Prop :=
  ∀ i j, s.right i < s.right j → v j ≤ v i

variable (s) (v : s.cell → V.Sub)

open Classical in
def stepCuts (t : ℝˢ) : V.Sub :=
  if h : s.Inside t then v (s.cellAt t h) else if t ≤ s.lo then ⊤ else ⊥

theorem legal_stepCuts : Legal (@stepCuts G κ C) := by unfold stepCuts; exact fun I => plot_fun (α := fun i => HX.Obj C) (β := fun i x => (s : Grain G) → (NSA.Obj.El (Grain.cell s) → Obj.Sub x) → NSA.Obj.El (fixed ℝ) → Obj.Sub x)
                                                         fun J r x a => plot_fun (α := fun i => Grain G) (β := fun i x_1 => (NSA.Obj.El (Grain.cell x_1) → Obj.Sub (x i)) → NSA.Obj.El (fixed ℝ) → Obj.Sub (x i)) fun J_1 r x_1 a => plot_fun
                                                         (α := fun i => NSA.Obj.El (Grain.cell (x_1 i)) → Obj.Sub (x (ieval r i))) (β := fun i x_2 => NSA.Obj.El (fixed ℝ) → Obj.Sub (x (ieval r i))) fun J_2 r_1 x_2 a => plot_fun
                                                         (α := fun i => NSA.Obj.El (fixed ℝ)) (β := fun i x_3 => Obj.Sub (x (ieval r (ieval r_1 i)))) fun J_3 r_2 x_3 a => @plot_dite _ (fun i => Obj.Sub (x (ieval r (ieval r_1
                                                         (ieval r_2 i))))) _ _ (fun i => Grain.Inside (x_1 (ieval r_1 (ieval r_2 i))) (x_3 i)) (fun i => Classical.propDecidable (Grain.Inside (x_1 (ieval r_1 (ieval r_2 i))) (x_3 i))) _ _
                                                         (Plot.app (α := fun i => Prop) (β := fun i x => Prop) (f := fun i => And (Grain.lo (x_1 (ieval r_1 (ieval r_2 i))) < x_3 i)) (Plot.app (α := fun i => Prop) (β := fun i x =>
  Prop → Prop) (f := fun x => And) (legal_and J_3) (x := fun i => Grain.lo (x_1 (ieval r_1 (ieval r_2 i))) < x_3 i) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => LT.lt (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_3) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) (fun ρ => Grain.low ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Finset ℝ) (legal_auto Transfer.Prog.empty J_3) (Plot.app (α := fun i => Grain G) (β := fun i x => NSA.Obj.El (HFinset (fixed ℝ))) (Grain.legal_points J_3) (x := fun i => x_1 (ieval r_1
  (ieval r_2 i))) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => Grain G) (T := internalSpace Dyn) (f := fun x => x_1) (Plot.asLegal (α := fun i => Grain G) ‹Plot (α := fun i => Grain G) (S := internalSpace Dyn) x_1› J_3)
  (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))))) ‹Plot
  (α := fun i => NSA.Obj.El (fixed ℝ)) (S := internalSpace Dyn) x_3›))) (x := fun i => x_3 i ≤ Grain.hi (x_1 (ieval r_1 (ieval r_2 i)))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => LE.le (α := ℝ) ρ.1.2 ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_3) ‹Plot (α := fun i => NSA.Obj.El (fixed ℝ)) (S := internalSpace Dyn) x_3›)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) (fun ρ => Grain.high ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Finset ℝ) (legal_auto Transfer.Prog.empty J_3) (Plot.app (α := fun i => Grain G) (β := fun i x =>
  NSA.Obj.El (HFinset (fixed ℝ))) (Grain.legal_points J_3)
                                                                  (x := fun i => x_1 (ieval r_1 (ieval r_2 i))) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => Grain G) (T := internalSpace Dyn) (f := fun x => x_1) (Plot.asLegal
                                                                    (α := fun i => Grain G) ‹Plot (α := fun i => Grain G) (S := internalSpace Dyn) x_1› J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1)
                                                                    (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_3)
                                                                    (plot_id J_3)))))))))) (plot_fun (α := fun i => Grain.Inside (x_1 (ieval r_1 (ieval r_2 i))) (x_3 i)) (β := fun i x_4 => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 i))))) fun J_4 r_3 x_4 a => Plot.app (α := fun i => NSA.Obj.El (Grain.cell (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (β := fun i x_5 => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (T := C.zoneSpace) (f := fun i => x_2 (ieval r_2 (ieval r_3 i))) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x_5 => NSA.Obj.El (Grain.cell (x_1 (ieval r_1 x_5))) → Obj.Sub (x (ieval r (ieval r_1 x_5)))) (T := Space.hom (internalSpace Dyn) C.zoneSpace) (f := fun x => x_2) (Plot.asLegal (α := fun i => NSA.Obj.El (Grain.cell (x_1 (ieval r_1 i))) → Obj.Sub (x (ieval r (ieval r_1 i)))) ‹Plot (α := fun i => NSA.Obj.El (Grain.cell (x_1 (ieval r_1 i))) → Obj.Sub (x (ieval r (ieval r_1 i)))) (S := Space.hom (internalSpace Dyn) C.zoneSpace) x_2› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))) (x := fun i => Grain.cellAt (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_3 (ieval r_3 i)) (x_4 i)) (Plot.app (α := fun i => Grain.Inside (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_3 (ieval r_3 i))) (β := fun i x => NSA.Obj.El (Grain.cell (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (Plot.app (α := fun i => NSA.Obj.El (fixed ℝ)) (β := fun i x => Grain.Inside (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) x → NSA.Obj.El (Grain.cell (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (Plot.app (α := fun i => Grain G) (β := fun i x => (t : NSA.Obj.El (fixed ℝ)) → Grain.Inside x t → NSA.Obj.El (Grain.cell x)) (Grain.legal_cellAt J_4) (x := fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => Grain G) (T := internalSpace Dyn) (f := fun x => x_1) (Plot.asLegal (α := fun i => Grain G) ‹Plot (α := fun i => Grain G) (S := internalSpace Dyn) x_1› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (x := fun i => x_3 (ieval r_3 i)) (Plot.app (α := fun i => NSA.Obj.El ↑J_3)
                                                                  (β := fun i x => NSA.Obj.El (fixed ℝ)) (T := internalSpace Dyn) (f := fun x => x_3) (Plot.asLegal (α := fun i => NSA.Obj.El (fixed ℝ)) ‹Plot (α := fun i => NSA.Obj.El
                                                                    (fixed ℝ)) (S := internalSpace Dyn) x_3› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4)
                                                                    (plot_id J_4)))) (x := fun i => x_4 i) (plot_proof (p := fun i => Grain.Inside (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_3 (ieval r_3 i))) fun i => x_4 i))) (plot_fun (α := fun i => ¬Grain.Inside (x_1 (ieval r_1 (ieval r_2 i))) (x_3 i)) (β := fun i x_4 => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 i))))) fun J_4 r_3 x_4 a => plot_ite (α := fun i => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (c := fun i => x_3 (ieval r_3 i) ≤ Grain.lo (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => LE.le (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El (fixed ℝ)) (T := internalSpace Dyn) (f := fun x => x_3) (Plot.asLegal (α := fun i => NSA.Obj.El (fixed ℝ)) ‹Plot (α := fun i => NSA.Obj.El (fixed ℝ)) (S := internalSpace Dyn) x_3› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) (fun ρ => Grain.low ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Finset ℝ) (legal_auto Transfer.Prog.empty J_4) (Plot.app (α := fun i => Grain G) (β := fun i x => NSA.Obj.El (HFinset (fixed ℝ))) (Grain.legal_points J_4) (x := fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => Grain G) (T := internalSpace Dyn) (f := fun x => x_1) (Plot.asLegal (α := fun i => Grain G) ‹Plot (α := fun i => Grain G) (S := internalSpace Dyn) x_1› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))))))))) (Plot.app (α := fun i => HX.Obj C) (β := fun i => Obj.Sub) (Sub.legal_top J_4) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => HX.Obj C) (T := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (f := fun x_5 => x) (Plot.asLegal (α := fun i => HX.Obj C) ‹Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_4) (Plot.app (α := fun i =>
  NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (α := fun i => HX.Obj C) (β := fun i => Obj.Sub) (Sub.legal_bot J_4) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => HX.Obj C) (T := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (f := fun x_5 => x) (Plot.asLegal (α := fun i => HX.Obj C) ‹Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4))))))))

theorem stepCuts_cell {t i} (h : s.Has i t) : stepCuts s v t = v i := by
  rw [stepCuts,dif_pos h.inside,h.cellAt]

theorem stepCuts_low {t} (h : t ≤ s.lo) : stepCuts s v t = ⊤ := by
  rw [stepCuts,dif_neg (by (set_option backward.isDefEq.respectTransparency false in
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            have q4 := Tropic.Op.ltNot ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }) (Grain.lo s) t
                            have q5 := Tropic.Op.leSub ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }) t (Grain.lo s)
                            have q6 := @Iff.mpr _ (Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } true true
                              (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } t (Grain.lo s))) q5 (@Iff.mp _ _ q5 h)
                            have q7 := fun (q2 : Grain.lo s < t ∧ t ≤ Grain.hi s) => Iff.mp q4 (And.left q2) q6
                            have q8 := @Iff.mpr _ (¬(Grain.lo s < t ∧ t ≤ Grain.hi s)) (Iff.refl (¬Grain.Inside s t)) q7
                            exact Classical.byContradiction (fun (q1 : ¬¬Grain.Inside s t) => q1 q8))),if_pos h]

theorem stepCuts_high {t} (h : s.hi < t) : stepCuts s v t = ⊥ := by
  rw [stepCuts,dif_neg (by (set_option backward.isDefEq.respectTransparency false in
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            have q4 := Tropic.Op.ltNot ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }) (Grain.hi s) t
                            have q5 := Tropic.Op.leSub ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }) t (Grain.hi s)
                            have q7 := fun (q2 : Grain.lo s < t ∧ t ≤ Grain.hi s) => have q6 := (@Iff.mpr _ (Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } true true
                              (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } t (Grain.hi s))) q5 (@Iff.mp _ _ q5 (@And.right _ _ q2)) :); (Iff.mp q4 h q6 :)
                            have q8 := @Iff.mpr _ (¬(Grain.lo s < t ∧ t ≤ Grain.hi s)) (Iff.refl (¬Grain.Inside s t)) q7
                            exact Classical.byContradiction (fun (q1 : ¬¬Grain.Inside s t) => q1 q8))),if_neg (by 
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                             let q4 := Tropic.Op.sub q3 t (Grain.lo s)
                                             let q5 := Tropic.Op.sub q3 t (Grain.hi s)
                                             have q6 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => Grain.lo s) fun h => t)) (Tropic.fork q3 3 (fun h =>
                                               Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) (Tropic.fork q3 4 (fun h => Grain.hi s) fun h => q5)) }) 3 (Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) 13 rfl rfl
                                             have q7 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => Grain.lo s) fun h => t)) (Tropic.fork q3 3 (fun h =>
                                               Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) (Tropic.fork q3 4 (fun h => Grain.hi s) fun h => q5)) }) 4 (Grain.hi s) 13 rfl rfl
                                             have q8 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => Grain.lo s) fun h => t)) (Tropic.fork q3 3 (fun h =>
                                               Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) (Tropic.fork q3 4 (fun h => Grain.hi s) fun h => q5)) }) 1 (Grain.lo s) 13 rfl rfl
                                             have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q3 (Grain.lo s) (Grain.hi s))
                                             have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q5 _ (@Tropic.spot_intro q3 _ 5 q5 13 rfl rfl) _ _ q7 t _ (@Tropic.spot_intro q3 _ 2 t 13 rfl rfl) (@Tropic.Op.subRow q3 t _))
                                             have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 0 q4 13 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro q3 _ 2 t 13 rfl rfl) (Tropic.Op.subRow q3 t (Grain.lo s))
                                             have q12 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                                             have q16 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => Grain.lo s) fun h => t)) (Tropic.fork q3 3 (fun h =>
                                               Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) (Tropic.fork q3 4 (fun h => Grain.hi s) fun h => q5)) }) 0 q4 13 rfl rfl
                                             have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s))) (Tropic.Op.leSub q3 (Grain.lo s) (Grain.hi s)) (@Grain.lo_le_hi G s)
                                             have q22 := fun (q20 : Tropic.Good q3 true true q5) => Iff.mp (Tropic.Op.ltNot q3 (Grain.hi s) t) h (@Iff.mpr _ _ (@Tropic.Op.leSub q3 t _) q20)
                                             have q24 := fun (q1 : ¬¬t ≤ Grain.lo s) => have q14 := (fun (q13 : ¬t ≤ Grain.lo s) => q1 (Iff.mpr (Iff.refl (¬t ≤ Grain.lo s)) q13) :); have q15 := (@Iff.mp _ (Tropic.Good q3 true true q4)
                                               (Tropic.Op.leSub q3 t (Grain.lo s)) (Classical.byContradiction q14) :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))
                                               (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q16 q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q6 q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ _
                                               (Tropic.Lin.ofZero _ _ true q5 _ q12) _ q18 :); (Tropic.Lin.finish q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => Grain.lo s) fun h => t))
                                                                                                                          (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Grain.lo s) (Grain.hi s)) (Tropic.fork q3 4 (fun h => Grain.hi s)
                                                                                                  fun h => q5)) }) true q5 true (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro _ _ 5 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                                                                                  (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) q19 0 (@Tropic.checked q3 _ _ 13 rfl rfl) q22 :)
                                             exact Classical.byContradiction q24))]

theorem stepCuts_grained (m : Nested v) : Grained (stepCuts s v) s where
  full h := stepCuts_low s v (h _ s.lo_mem)
  empty h := stepCuts_high s v (h _ s.hi_mem)
  le := by
    intro t u k
    rcases s.cases t with lo|hi|⟨i,h⟩
    · rw [stepCuts_low _ _ (k _ s.lo_mem lo)]; exact le_top
    · rw [stepCuts_high _ _ hi]; exact bot_le
    · have e := k _ (s.right_mem i) h.2
      rcases s.cases u with lo|hi|⟨j,g⟩
      · rw [stepCuts_low _ _ lo]; exact le_top
      · exact False.elim (not_le.mpr hi (e.trans (s.right_le_hi i)))
      · rw [stepCuts_cell _ _ h, stepCuts_cell _ _ g]
        rcases (g.mono (s.has_right i) e).lt_or_eq with r|r
        · exact m j i r
        · rw [s.right_injective r]

/-- Make the flag supported on s with given cell cuts v. -/
def steps (m : Nested v) (l : Legal v) :=
  make (l := by exact fun I => Plot.app (Plot.app (Plot.app (legal_stepCuts I) (legal_auto V I)) (legal_auto s I)) (l I)) s (stepCuts s v) (stepCuts_grained s v m)

theorem legal_steps : Legal (@steps G κ C) := by unfold steps; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                   (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → Grain G) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → NSA.Obj.El (Grain.cell (x_1
                                                   (ieval r_1 j))) → Obj.Sub (x (ieval r (ieval r_1 j)))) (a : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : ∀ (j : NSA.Obj.El ↑J_3), Nested (x_2
                                                   (ieval r_2 j))) (a : Plot x_3) => plot_fun fun (J_4 : Probe) (r_3 : NSA.Obj.El (↑J_4 ⟶ᵢ ↑J_3)) (x_4 : ∀ (j : NSA.Obj.El ↑J_4), Legal (x_2 (ieval r_2 (ieval r_3 j)))) (a : Plot x_4) =>
                                                   Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_make J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                   (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                   (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (legal_stepCuts J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app
                                                   (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app
                                                   (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app
                                                   (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => stepCuts_grained (x_1
                                                   (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i))) (x_3 (ieval r_3 i)))) (plot_proof fun (i : NSA.Obj.El ↑J_4) =>
  (fun {G : Scale} {κ : Sig G} {C : HX G κ} {V : HX.Obj C} (s : Grain G) (v : NSA.Obj.El (Grain.cell s) → Obj.Sub V) (l : Legal v) (I : Probe) => Plot.app (Plot.app (Plot.app (legal_stepCuts I) (legal_auto V I)) (legal_auto s I)) (l I))
  (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i))) (x_4 i))

theorem steps_on (m l) : (steps s v m l).On s := stepCuts_grained s v m

theorem steps_cell {t i m l} (h : s.Has i t) : (steps s v m l).cut t = v i :=
  stepCuts_cell s v h

@[simp] theorem steps_cut_right {i m l} : (steps s v m l).cut (s.right i) = v i :=
  steps_cell s v (s.has_right i)

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
