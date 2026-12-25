-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Modify.PortalProd
public import OAI.NumberTheory.RankCircuits.Square.WC.Free

public import OAI.NumberTheory.RankCircuits.Rich.Mask

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

/-- Double-depth bar. -/
abbrev Roof.double {G : Scale} (t : Roof G) : Roof G :=
  { t with bar := 2 * t.bar, bar_bounds := by constructor <;> (first
                                                               | (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                  have q5 := Tropic.Op.scaleMul q4 2 t.bar (2 * t.bar) 1 2 rfl (Tropic.Op.castRow q4 2)
                                                                  have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => 2 * t.bar) fun h => t.bar }) 0 (2 * t.bar) 7 rfl rfl
                                                                  have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => 2 * t.bar) fun h => t.bar }) 1 t.bar 7 rfl rfl
                                                                  have q8 := Tropic.Lin.ofZero _ _ true t.bar _ (Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ q5)
                                                                  have q14 := fun (q1 : ¬0 < 2 * t.bar) => have q10 := (fun (q9 : ¬Tropic.Good q4 true true (2 * t.bar)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q9) :);
                                                                    have q11 := (Tropic.Lin.ofGood _ _ _ t.bar _ _ _ q6 (Classical.byContradiction q10) :); have q12 := (Tropic.Lin.plus _ _ _ _ _ q8 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 7 0))) q11 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => 2 * t.bar) fun h => t.bar }) true t.bar true (Tropic.Pack.spot (Nat.pow 7 1))
                                                                                               (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 1)
                                                                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) q12 1
                                                                                               (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@And.left _ _ (@bar_bounds G t))) :)
                                                                  exact Classical.byContradiction q14)
                                                               | (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                  let q3 := 2 * t.bar
                                                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                  have q8 := fun (q4 : Tropic.Good q6 false false t.bar) => @Iff.mp (0 < t.bar) (¬Tropic.Good q6 true true t.bar) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) t.bar) (And.left
                                                                    (@bar_bounds G t)) (Tropic.Step.of_zero q6 t.bar true q4)
                                                                  let q9 := Tropic.Step.one q6
                                                                  have q10 := Tropic.Step.cmp_link q6 (Scale.v t.r) t.bar q9 (And.right (@bar_bounds G t)) q8
                                                                  have q12 := Tropic.Op.scaleMul q6 2 t.bar q3 1 2 rfl (Tropic.Op.castRow q6 2)
                                                                  have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => q3) fun h => t.bar) }) 1 q3 7 rfl rfl
                                                                  have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => q3) fun h => t.bar) }) 2 t.bar 7 rfl rfl
                                                                  have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ q12)
                                                                  have q21 := Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q6 _ 0 q9 7 rfl rfl) (And.right (@bar_bounds G t)) q8 (Tropic.Mag.rootMark q6 (Scale.v t.r))
                                                                  have q22 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => q3) fun h => t.bar) }) 0 q9 7 rfl rfl
                                                                  have q23 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => q3) fun h => t.bar) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                  have q25 := fun (q1 : ¬Scale.Mod t.r q3) => have q19 := (fun (q11 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 t.bar) => have q16 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q11) 2 :); have q17 := (Tropic.Lin.plus _ _ _ _ _
                                                                    (Tropic.Lin.ofZero _ _ false q3 _ q15) _ q16 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ q17 0 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                                                    (Tropic.Step.cmp_z q6 (Scale.v t.r) q3 q9 q1) :) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q14 (Classical.byContradiction q19) (Tropic.Step.cmp_z q6
                                                                    (Scale.v t.r) q3 q9 q1) (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q13 q1 q10 _
                                                                    (Tropic.Mag.plus _ _ _ _ q21 _ q20) q23 :); (Tropic.Mag.finish _ _ q24 :)
                                                                  exact Classical.byContradiction q25)) }

theorem Roof.res_double {G : Scale} (t : Roof G) :
    G.res t.double.bar = 2 * G.res t.bar := by
  change G.res (2 * t.bar) = _
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := 2 * t.bar
   let q4 := Scale.res G q3
   let q5 := Scale.res G t.bar
   let q6 := 2 * q5
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   have q13 := fun (q11 : Tropic.Good q9 false false t.bar) => @Iff.mp (0 < t.bar) (¬Tropic.Good q9 true true t.bar) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) t.bar) (And.left (@bar_bounds G t)) (Tropic.Step.of_zero q9 t.bar true q11)
   have q14 := Tropic.Step.cmp_link q9 (Scale.v t.r) t.bar q10 (And.right (@bar_bounds G t)) q13
   let q15 := Scale.R.val q4
   let q16 := @Tropic.Op.sub q9 q15 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val q5))
   let q17 := q3 - q15
   let q18 := @Tropic.Basis.mk q9 (nat_lit 23) (@Tropic.fork q9 (nat_lit 5) (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => t.bar - Scale.R.val q5) (Tropic.fork q9 1 (fun h => q10) fun h => q16)) (Tropic.fork q9 3 (fun h => Scale.v G)
     (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 (Scale.v G)) fun h => t.bar))) (@Tropic.fork q9 (nat_lit 8) (@Tropic.fork q9 (nat_lit 6) (fun h => Scale.v t.h) (@Tropic.fork q9 (nat_lit 7) (fun h => Tropic.Step.cost q9 (Scale.v t.h))
     (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val q5)))) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => Scale.R.val q5) fun h => q15) (Tropic.fork q9 11
     (fun h => q3) fun h => q17))))
   have q19 := Tropic.spot_intro q9 q18 4 (Tropic.Step.cost q9 (Scale.v G)) 23 rfl rfl
   have q20 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v t.h) (Scale.v G)) (Scale.v t.r))
   have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
   have q22 := Tropic.spot_intro q9 q18 3 (Scale.v G) 23 rfl rfl
   have q23 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v t.h) (Scale.v G) q10) (Iff.refl (¬Grow (Scale.v t.h) (Scale.v G) 1)) (@And.left _ _ (@gaps_h G t))
   let q24 := Tropic.Step.two q9
   have q25 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v t.h) (Scale.v G)) (Scale.v t.r))
   have q26 := Tropic.Mag.weak _ _ _ q24 _ _ q22 _ _ q19 (Tropic.Step.cost_lb q9 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q23) q25
   have q27 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q19 q21) _ q26
   have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 1 q10 23 rfl rfl))) _ q27
   have q29 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
   have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q10 23 rfl rfl) _ _ q22 q23 q14 _ q28 q29
   have q32 := Tropic.spot_intro q9 q18 6 (Scale.v t.h) 23 rfl rfl
   have q33 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v t.r) (Scale.v t.h) q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_h G t)))
   have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 _ _ (@Tropic.Mag.ofOne q9 q18 _ (Tropic.spot_intro q9 q18 1 q10 23 rfl rfl))) _ (@Tropic.Mag.plus q9 q18 _ _ (@Tropic.Mag.marked q9 q18 _ _ _
     (@Tropic.spot_intro q9 q18 7 _ 23 rfl rfl) (@Tropic.Mag.leftMark q9 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20))) _ (@Tropic.Mag.weak q9 q18 _ q24 _ _ q32 _ _ (@Tropic.spot_intro q9 q18 7 _ 23 rfl rfl) (@Tropic.Step.cost_lb q9 _)
     (@Tropic.Step.cmp_z q9 _ _ q10 q33) q25))
   have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q10 23 rfl rfl) _ _ q32 q33 q14 _ q34 (@Tropic.checked q9 q18 _ 23 rfl rfl)
   have q37 := fun (q7 : ¬Tropic.Cmp q9 (Scale.v G) t.bar q10) => have q31 := (Tropic.Mag.joinOut _ _ _ _ q30 (@Tropic.Mag.forceOut q9 q18 _ _ q10 _ (Tropic.spot_intro q9 q18 1 q10 23 rfl rfl) _ _
     (@Tropic.spot_intro q9 q18 5 _ 23 rfl rfl) q7 q14 _ (@Tropic.Mag.weak q9 q18 _ _ _ _ (@Tropic.spot_intro q9 q18 5 _ 23 rfl rfl) q10 _ (Tropic.spot_intro q9 q18 1 q10 23 rfl rfl) (And.right (@bar_bounds G t)) q13
     (@Tropic.Mag.rightMark q9 _ _ _ q20)) (@Tropic.checked q9 q18 _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q35) :)
   have q38 := Tropic.Op.impApp _ _ (@Scale.res_approx G t.bar) (Classical.byContradiction q37)
   have q39 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 (t.bar - Scale.R.val q5)) (@Iff.refl _) q38
   have q41 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q9 q18 _ _ (@Tropic.spot_intro q9 q18 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 9 _ 23 rfl rfl) 1 2 (@Tropic.Op.scaleMul q9 _ _ _ 1 2 rfl (@Tropic.Op.castRow q9 2)))
   have q42 := Tropic.Lin.rzPlus _ _ _ q41 _ (@Tropic.Lin.radd q9 q18 q16 _ (Tropic.spot_intro q9 q18 2 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 8 _ 23 rfl rfl) q15 _ (@Tropic.spot_intro q9 q18 10 q15 23 rfl rfl)
     (@Tropic.Op.subRow q9 q15 _))
   have q43 := Tropic.Op.scaleMul q9 2 t.bar q3 1 2 rfl (Tropic.Op.castRow q9 2)
   have q44 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q18 11 q3 23 rfl rfl) _ _ (Tropic.spot_intro q9 q18 5 t.bar 23 rfl rfl) _ _ q43
   have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 12 q17 23 rfl rfl) _ _ (Tropic.spot_intro q9 q18 10 q15 23 rfl rfl) _ _ (Tropic.spot_intro q9 q18 11 q3 23 rfl rfl) (Tropic.Op.subRow q9 q3 q15)
   have q46 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 9 _ 23 rfl rfl) _ _ (Tropic.spot_intro q9 q18 5 t.bar 23 rfl rfl)
     (@Tropic.Op.subRow q9 _ _))) 2
   have q47 := Tropic.Lin.rzPlus _ _ _ q44 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q46)
   have q48 := Tropic.Lin.ofZero _ _ false q16 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q47)
   have q51 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v G) (Scale.v t.r)) (Scale.v t.h))
   have q52 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q51)
   have q53 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 5 t.bar 23 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q10 23 rfl rfl) (And.right (@bar_bounds G t)) q13 q52
   have q57 := fun (q55 : ¬Tropic.Promo q9 true t.bar q3) => Tropic.Lin.finish q9 q18 true t.bar true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q9 q18 5 t.bar 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (@Tropic.Lin.plus q9 q18 _ _ _
     (@Tropic.Lin.ofZero q9 q18 _ _ _ q44) _ (@Tropic.Lin.ofNotPromo q9 q18 _ _ q3 _ (Tropic.spot_intro q9 q18 11 q3 23 rfl rfl) q55)) 1 (@Tropic.checked q9 q18 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) t.bar)
     (And.left (@bar_bounds G t)))
   have q58 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q57)
   have q62 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 23 5)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) 1))) 23 rfl rfl
   have q64 := fun (q54 : ¬Tropic.Cmp q9 q24 q3 t.bar) => have q59 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 5 t.bar 23 rfl rfl) q54 :); have q60 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 5))) q59 2 :); have q61 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q3 _ (@Tropic.Lin.rzNeg q9 q18 _ q44)) _ q60 :);
     (Tropic.Lin.finish q9 q18 true q3 true (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q9 q18 11 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) 2)) q61 0 q62 q58 :)
   have q65 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
   have q66 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v G) (Scale.v t.r)) (Scale.v t.h))
   have q67 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 11 q3 23 rfl rfl) _ _ (Tropic.spot_intro q9 q18 5 t.bar 23 rfl rfl) (Classical.byContradiction q64) (Tropic.Step.cmp_link _ q24 _ _ q65 q13) q66
   have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 _ _ (@Tropic.Mag.ofOne q9 q18 _ (Tropic.spot_intro q9 q18 1 q10 23 rfl rfl))) _ (@Tropic.Mag.plus q9 q18 _ _ (@Tropic.Mag.marked q9 q18 _ _ _
     (@Tropic.spot_intro q9 q18 7 _ 23 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ _ q51)) _ (@Tropic.Mag.weak q9 q18 _ q24 _ _ q32 _ _ (@Tropic.spot_intro q9 q18 7 _ 23 rfl rfl) (@Tropic.Step.cost_lb q9 _)
     (@Tropic.Step.cmp_z q9 _ _ q10 q33) q66))
   have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q10 23 rfl rfl) _ _ q32 q33 q14 _ q69 (@Tropic.checked q9 q18 _ 23 rfl rfl)
   have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 _ _ (@Tropic.Mag.ofOne q9 q18 _ (Tropic.spot_intro q9 q18 1 q10 23 rfl rfl))) _ (@Tropic.Mag.plus q9 q18 _ _ (@Tropic.Mag.marked q9 q18 _ _ _ q19
     (@Tropic.Mag.leftMark q9 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q51))) _ (@Tropic.Mag.weak q9 q18 _ q24 _ _ q22 _ _ q19 (Tropic.Step.cost_lb q9 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q23) q66))
   have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q10 23 rfl rfl) _ _ q22 q23 q14 _ q71 q29
   have q74 := fun (q50 : ¬Tropic.Cmp q9 (Scale.v G) q3 q10) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q10 23 rfl rfl) _ _ (Tropic.spot_intro q9 q18 11 q3 23 rfl rfl) q50 q14 _
     (Tropic.Mag.plus _ _ _ _ q53 _ q67) (@Tropic.checked q9 q18 _ 23 rfl rfl) :); have q73 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q70) q72 :); (Tropic.Mag.finish _ _ q73 :)
   have q75 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q74)
   have q76 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q17) (@Iff.refl _) q75
   have q91 := Tropic.spot_intro q9 q18 0 (t.bar - Scale.R.val q5) 23 rfl rfl
   have q98 := fun (q1 : ¬q4 = q6) => have q79 := (fun (q77 : Tropic.Good q9 false false q16) => q1 (@Iff.mpr _ _ (@RTrop.eq G q4 q6) (@Iff.mpr _ _ (@Tropic.Op.eqSub q9 q15 _) q77)) :); have q82 := (fun (q81 : q15 = Scale.R.val q6) => q1
     (@Iff.mpr _ _ (@RTrop.eq G q4 q6) q81) :); have q83 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q4 q6) (Iff.mpr (@Iff.refl _) q82) :); have q85 := (fun (q80 : ¬Tropic.Cmp q9 (Scale.v G) q10 q16) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
     (q15 - Scale.R.val q6)) (@Iff.refl _) q83 (@Iff.mpr _ _ (@Iff.refl _) q80) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q10 23 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q16 23 rfl rfl)
     (Classical.byContradiction q85) q14 (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q89 := (fun (q49 : Tropic.Cmp q9 q24 q16 q17) => have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 2 q16 23 rfl rfl) _ _
     (Tropic.spot_intro q9 q18 12 q17 23 rfl rfl) q49 q79 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 12 q17 23 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q10 23 rfl rfl) q76
     (Tropic.Step.cmp_link _ _ _ _ q49 q79) _ (Tropic.Mag.plus _ _ _ _ q86 _ q87) (@Tropic.checked q9 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q9 q18 12 q17 23 rfl rfl) q89 :); have q95 := (fun (q40 : ¬Tropic.Cmp q9 q24 q16 (t.bar - Scale.R.val q5)) => have q92 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q91 q40) 2 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q90 _ q92 :); (Tropic.Lin.finish q9 q18 false q16 false (Tropic.Pack.spot
     (Nat.pow 23 2)) (Tropic.spot_intro q9 q18 2 q16 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 8)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2)))
     (Tropic.Lin.plus _ _ _ _ _ q48 _ q93) 0 (@Tropic.checked q9 q18 _ 23 rfl rfl) q79 :) :); have q96 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q95) q79 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q39 q96 _ (@Tropic.Mag.plus q9 q18 _ _ q86 _ (@Tropic.Mag.weak q9 q18 _ q24 q16 _ (Tropic.spot_intro q9 q18 2 q16 23 rfl rfl) _ _ q91
     (Classical.byContradiction q95) q79 (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q97 :)
   exact Classical.byContradiction q98)

namespace Curve
open Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls] {t : Roof G} {W : Curve C H t.double}
  {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj} {p : HPrime}

/-- Data for a new bundle: an old bundle and valid middle-lattice
portals at all retained primes. -/
structure Cover (W : Curve C H t.double) (X : C.Obj) (X' : HPrime → H.Obj) where
  hot : HPrime → H.Obj
  root : W.Bundle X hot
  way : ∀ p, Portal (hot p) (X' p)
  legal_out : Legal X'
  legal_way' : Legal way
  valid {p : HPrime} : p ∈ t.primes → (way p).Valid (G.res t.bar)

namespace Cover

abbrev space (W : Curve C H t.double) :=
  (lawSpace (HPrime → H.Obj)).prod
    (W.space.prod ((lawSpace HPrime).hom (Portal.space H)))

instance : Law (Cover W X X') (space W) :=
  Law.pull (β := Σ h, W.Bundle X h × (∀ p, Portal (h p) (X' p))) (fun a => ⟨a.hot,a.root,a.way⟩)

instance : AllLegal (Cover W X X') :=
  ⟨fun a I => ⟨a.root.legal_hot I, legal_all a.root I, a.legal_way' I⟩⟩

theorem legal_mk : Legal (@mk G _ C _ H _ t W) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x → ∀ (x_1 : NSA.Obj.El ↑I → HPrime → HX.Obj H), Plot (α := fun i =>
    HPrime → HX.Obj H) (S := Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace))) x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HPrime → HX.Obj H), Plot (α := fun i => HPrime → HX.Obj H) (S := Space.hom
    (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace))) x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → W.Bundle (x i) (x_2 i)), Plot (α := fun i => W.Bundle (x i) (x_2 i))
    (S := W.space) x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → (p : HPrime) → Portal (x_2 i p) (x_1 i p)), Plot (α := fun i => (p : HPrime) → Portal (x_2 i p) (x_1 i p)) (S := Space.hom (internalSpace Dyn)
    (Portal.space H)) x_4 → ∀ (x_5 : ∀ (i : NSA.Obj.El ↑I), Legal (x_1 i)), Plot (α := fun i => Legal (x_1 i)) (S := trivialSpace Unit) x_5 → ∀ (x_6 : ∀ (i : NSA.Obj.El ↑I), Legal (x_4 i)), Plot (α := fun i => Legal (x_4 i))
    (S := trivialSpace Unit) x_6 → ∀ (x_7 : ∀ (i : NSA.Obj.El ↑I) {p : HPrime}, p ∈ t.primes → Portal.Valid (x_4 i p) (Scale.res G t.bar)), Plot (α := fun i => ∀ {p : HPrime}, p ∈ t.primes → Portal.Valid (x_4 i p) (Scale.res G t.bar))
    (S := trivialSpace Unit) x_7 → Plot (α := fun i => Cover W (x i) (x_1 i)) (S := space W) fun i => { hot := x_2 i, root := x_3 i, way := x_4 i, legal_out := x_5 i, legal_way' := x_6 i, valid := @x_7 i } from fun I => plot_fun
    (α := fun i => HX.Obj C) (β := fun i x => {X' : HPrime → HX.Obj H} → (hot : HPrime → HX.Obj H) → W.Bundle x hot → (way : (p : HPrime) → Portal (hot p) (X' p)) → Legal X' → Legal way → (∀ {p : HPrime}, p ∈ t.primes → Portal.Valid (way p)
    (Scale.res G t.bar)) → Cover W x X') fun J r x a => plot_fun (α := fun i => HPrime → HX.Obj H) (β := fun i x_1 => (hot : HPrime → HX.Obj H) → W.Bundle (x i) hot → (way : (p : HPrime) → Portal (hot p)
    (x_1 p)) → Legal x_1 → Legal way → (∀ {p : HPrime}, p ∈ t.primes → Portal.Valid (way p) (Scale.res G t.bar)) → Cover W (x i) x_1) fun J_1 r x_1 a_1 => plot_fun (α := fun i => HPrime → HX.Obj H) (β := fun i x_2 => W.Bundle (x
    (ieval r i)) x_2 → (way : (p : HPrime) → Portal (x_2 p) (x_1 i p)) → Legal (x_1 i) → Legal way → (∀ {p : HPrime}, p ∈ t.primes → Portal.Valid (way p) (Scale.res G t.bar)) → Cover W (x (ieval r i)) (x_1 i)) fun J_2 r_1 x_2 a_2 =>
    plot_fun (α := fun i => W.Bundle (x (ieval r (ieval r_1 i))) (x_2 i)) (β := fun i x_3 => (way : (p : HPrime) → Portal (x_2 i p) (x_1 (ieval r_1 i) p)) → Legal (x_1
    (ieval r_1 i)) → Legal way → (∀ {p : HPrime}, p ∈ t.primes → Portal.Valid (way p) (Scale.res G t.bar)) → Cover W (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i))) fun J_3 r_2 x_3 a_3 => plot_fun (α := fun i => (p : HPrime) → Portal (x_2
    (ieval r_2 i) p) (x_1 (ieval r_1 (ieval r_2 i)) p)) (β := fun i x_4 => Legal (x_1 (ieval r_1 (ieval r_2 i))) → Legal x_4 → (∀ {p : HPrime}, p ∈ t.primes → Portal.Valid
    (x_4 p) (Scale.res G t.bar)) → Cover W (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i)))) fun J_4 r_3 x_4 a_4 => plot_fun (α := fun i => Legal (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (β := fun i x_5 => Legal (x_4 i) → (∀ {p : HPrime}, p ∈ t.primes → Portal.Valid (x_4 i p) (Scale.res G t.bar)) → Cover W (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) fun J_5 r_4 x_5 a_5 => plot_fun (α := fun i => Legal (α := (p : HPrime) → Portal (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))) p) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))) p)) (x_4 (ieval r_4 i))) (β := fun i x_6 => (∀ {p : HPrime}, p ∈ t.primes → Portal.Valid (X := x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))) p) (x_4 (ieval r_4 i) p) (Scale.res G t.bar)) → Cover W (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) fun J_6 r_5 x_6 a_6 => plot_fun (α := fun i => ∀ {p : HPrime}, p ∈ t.primes → Portal.Valid (X := x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))) p) (x_4 (ieval r_4 (ieval r_5 i)) p) (Scale.res G t.bar)) (β := fun i x_7 => Cover W (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) fun J_7 r_6 x_7 a_7 => h J_7 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j)))))))) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun i => HX.Obj C) a r) r_1) r_2) r_3) r_4) r_5) r_6) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j))))))) (Plot.reindex (α := fun j => HPrime → HX.Obj H) (Plot.reindex (α := fun j => HPrime → HX.Obj H) (Plot.reindex (α := fun j => HPrime → HX.Obj H) (Plot.reindex (α := fun j => HPrime → HX.Obj H) (Plot.reindex (α := fun j => HPrime → HX.Obj H) (Plot.reindex (α := fun i => HPrime → HX.Obj H) a_1 r_1) r_2) r_3) r_4) r_5) r_6) (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j)))))) (Plot.reindex (α := fun j => HPrime → HX.Obj H) (Plot.reindex (α := fun j => HPrime → HX.Obj H) (Plot.reindex (α := fun j => HPrime → HX.Obj H) (Plot.reindex (α := fun j => HPrime → HX.Obj H) (Plot.reindex (α := fun i => HPrime → HX.Obj H) a_2 r_2) r_3) r_4) r_5) r_6) (fun j => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j))))) (Plot.reindex (α := fun j => W.Bundle (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j)))))) (Plot.reindex (α := fun j => W.Bundle (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 j))))) (Plot.reindex (α := fun j => W.Bundle (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (x_2 (ieval r_2
    (ieval r_3 j)))) (Plot.reindex (α := fun i => W.Bundle (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_2 (ieval r_2 i))) a_3 r_3) r_4) r_5) r_6) (fun j => x_4 (ieval r_4 (ieval r_5 (ieval r_6 j)))) (Plot.reindex (α := fun j => (p : HPrime) → Portal (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j)))) p) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))) p)) (Plot.reindex (α := fun j => (p : HPrime) → Portal (x_2 (ieval r_2 (ieval r_3 (ieval r_4 j))) p) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))) p)) (Plot.reindex (α := fun i => (p : HPrime) → Portal (x_2 (ieval r_2 (ieval r_3 i)) p) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))) p)) a_4 r_4) r_5) r_6) (fun j => x_5 (ieval r_5 (ieval r_6 j))) (Plot.reindex (α := fun j => Legal (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))))) (Plot.reindex (α := fun i => Legal (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) a_5 r_5) r_6) (fun j => x_6 (ieval r_6 j)) (Plot.reindex (α := fun i => Legal (α := (p : HPrime) → Portal (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))) p) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) p)) (x_4 (ieval r_4 (ieval r_5 i)))) a_6 r_6) x_7 a_7
  refine fun I X hX X' hX' hot hhot a ha P hP l hl r hr v hv => (?_ : Plot (α := fun i => Cover W (X i) (X' i)) (S := space W) fun i => { hot := hot i, root := a i, way := P i, legal_out := l i, legal_way' := r i, valid := @v i })
  exact ⟨hhot,ha,hP⟩

theorem legal_hot : Legal (@hot G _ C _ H _ t W) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HPrime → HX.Obj H), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Cover W (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).hot from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun I X hX X' hX' P hP => (?_ : Plot fun i => (P i).hot)
  exact hP.1

theorem legal_root : Legal (@root G _ C _ H _ t W) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HPrime → HX.Obj H), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Cover W (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).root from fun I =>
    plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun I X hX X' hX' P hP => (?_ : Plot fun i => (P i).root)
  exact hP.2.1

theorem legal_way : Legal (@way G _ C _ H _ t W) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HPrime → HX.Obj H), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Cover W (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).way from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun I X hX X' hX' P hP => (?_ : Plot fun i => (P i).way)
  exact hP.2.2

variable (a : Cover W X X') (b : Cover W Y Y')

abbrev prod : Cover W (X ×ₕ Y) (fun p => X' p ×ₕ Y' p) := by
  have : Legal X' := a.legal_out
  have : Legal Y' := b.legal_out
  exact
    { hot := fun p => a.hot p ×ₕ b.hot p
      root := a.root ×ᵥ b.root
      way := fun p => (a.way p).prod (b.way p)
      legal_out := by (rename_i p4_1; exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (p4_1 J) a :) :) (Plot.app (this J) a :) :))
      legal_way' := by (rename_i p4_1; exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Portal.legal_prod J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hot J) (legal_auto X J))
                          (p4_1 J)) (legal_auto a J)) a_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hot J) (legal_auto Y J)) (this J)) (legal_auto b J)) a_1)) (Plot.app (p4_1 J) a_1)) (Plot.app (this J) a_1)) (Plot.app (Plot.app
                          (Plot.app (Plot.app (legal_way J) (legal_auto X J)) (p4_1 J)) (legal_auto a J)) a_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_way J) (legal_auto Y J)) (this J)) (legal_auto b J)) a_1))
      valid := fun hp => (a.valid hp).prod (b.valid hp) }

def gainAt (U : X.Sub) (p : HPrime) :=
  ((a.way p).cross (a.root.red p U)).dim - (3 * G.res t.bar / 2) * U.dim

def gain (U : X.Sub) := Scale.sumOn t.pays (a.gainAt U)

def mark' (U : X.Sub) := a.root.mark U + a.gain U

def red' (p : HPrime) (U : X.Sub) := (a.way p).send (a.root.red p U)

set_option maxRecDepth 100000 in
theorem legal_prod : Legal (@prod G _ C _ H _ t W) := by unfold prod; (set_option backward.isDefEq.respectTransparency false in
                                                                                rename_i qi1
                                                                                let q6 := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)
                                                                                let q15 := internalSpace Dyn
                                                                                let q16 := Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace)
                                                                                let q17 := Space.hom q15 q16
                                                                                let q219 := Space.hom (space W) (space W)
                                                                                have q220 := @legal_out G κC C κH H qi1 t W
                                                                                have q233 := fun {q221 : HPrime → HX.Obj H} {q222 : HPrime → HX.Obj H} (q223 : Legal q221) (q224 : Legal q222) (q225 : Probe) => have q231 := (fun
                                                                                  (q226 : Probe) (q227 : NSA.Obj.El (Arr q226.obj q225.obj)) (q228 : NSA.Obj.El q226.obj → HPrime) (q229 : Plot q228) => have q230 := (Plot.app
                                                                                  (@Obj.legal_prod G κH H q226) (Plot.app (q223 q226) q229) :); (Plot.app q230 (Plot.app (q224 q226) q229) :) :);
                                                                                  (@plot_fun q225 (fun i => HPrime) (fun i x => HX.Obj H) q15 q16 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawProdInternalSpaceDynZoneSpace)
                                                                                     (fun i p => Obj.prod (q221 p) (q222 p)) q231 :)
                                                                                have q262 := fun {q234 : HX.Obj C} {q235 : HX.Obj C} {q236 : HPrime → HX.Obj H} {q237 : HPrime → HX.Obj H} (q238 : Cover W q234 q236) (q239 : Cover W q235 q237)
                                                                                  (q240 : Legal q236) (q241 : Legal q237) (q242 : Probe) => have q260 := (fun (q243 : Probe) (q244 : NSA.Obj.El (Arr q243.obj q242.obj))
                                                                                  (q245 : NSA.Obj.El q243.obj → HPrime) (q246 : Plot q245) => have q247 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) q234 q243 :); have q248 := (Plot.app
                                                                                  (@legal_hot G κC C κH H qi1 t W q243) q247 :); have q249 := (@legal_auto _ _ _ (@instAllLegal G κC C κH H qi1 t W q234 q236) q238 q243 :);
                                                                                  have q250 := (Plot.app (Plot.app (Plot.app q248 (q240 q243)) q249) q246 :); have q251 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) q235 q243 :);
                                                                                  have q252 := (Plot.app (@legal_hot G κC C κH H qi1 t W q243) q251 :); have q253 := (@legal_auto _ _ _
                                                                                  (@instAllLegal G κC C κH H qi1 t W q235 q237) q239 q243 :); have q254 := (Plot.app (Plot.app (Plot.app q252 (q241 q243)) q253) q246 :); have q255 := (Plot.app
                                                                                  (Plot.app (@Portal.legal_prod G κH H q243) q250) q254 :); have q256 := (Plot.app (Plot.app q255 (Plot.app (q240 q243) q246)) (Plot.app (q241 q243) q246) :);
                                                                                  have q257 := (Plot.app (@legal_way G κC C κH H qi1 t W q243) q247 :); have q258 := (Plot.app (Plot.app (Plot.app q257 (q240 q243)) q249) q246 :);
                                                                                  have q259 := (Plot.app (@Plot.app q243 _ _ _ _ _ _ _ (@Plot.app q243 _ _ q17 _ _ _ _ (@Plot.app q243 _ _ q6 _ _ _ _
                                                                                  (@legal_way G κC C κH H qi1 t W q243) _ q251) _ (q241 q243)) _ q253) q246 :); (Plot.app (Plot.app q256 q258) q259 :) :);
                                                                                  (@plot_fun q242 (fun i => HPrime) (fun i x => Portal (Obj.prod (q238.hot x) (q239.hot x)) (Obj.prod (q236 x) (q237 x))) q15 (Portal.space H) (fun i =>
                                                                                     instLawElInternalSpaceDyn hPrimes) (fun i x => Portal.instLawSpace) (fun i p => Portal.prod (q238.way p) (q239.way p)) q260 :)
                                                                                have q272 := fun {q263 : HX.Obj C} {q264 : HX.Obj C} {q265 : HPrime → HX.Obj H} {q266 : HPrime → HX.Obj H} (q267 : Cover W q263 q265)
                                                                                  (q268 : Cover W q264 q266) {q269 : HPrime} (q270 : q269 ∈ t.primes) => Portal.Valid.prod (@valid _ κC C κH H qi1 _ W q263 q265 q267 _ q270)
                                                                                  (@valid _ κC C κH H qi1 _ W q264 q266 q268 _ q270)
                                                                                let q277 := Space.hom q17 (Space.hom (space W) q219)
                                                                                let q280 := Space.hom q17 q277
                                                                                exact fun (q1 : Probe) => have q282 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                                  have q279 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HX.Obj C) (q10 : Plot q9) => have q276 := (fun (q11 : Probe)
                                                                                  (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → HPrime → HX.Obj H) (q14 : Plot q13) => have q274 := (fun (q18 : Probe) (q19 : NSA.Obj.El
                                                                                  (Arr q18.obj q11.obj)) (q20 : NSA.Obj.El q18.obj → HPrime → HX.Obj H) (q21 : Plot q20) => have q218 := (fun (q22 : Probe) (q23 : NSA.Obj.El
                                                                                  (Arr q22.obj q18.obj)) (q24 : (j : NSA.Obj.El q22.obj) → Cover W (q4 (ieval q8 (ieval q12 (ieval q19 (ieval q23 j))))) (q13 (ieval q19 (ieval q23 j))))
                                                                                  (q25 : Plot q24) => have q162 := (fun (q26 : Probe) (q27 : NSA.Obj.El (Arr q26.obj q22.obj)) (q28 : (j : NSA.Obj.El q26.obj) → Cover W (q9 (ieval q12
                                                                                  (ieval q19 (ieval q23 (ieval q27 j))))) (q20 (ieval q23 (ieval q27 j)))) (q29 : Plot q28) => have q30 := (Plot.app
                                                                                  (@legal_ieval_const q26.obj q22.obj q27 q26) (plot_id q26) :); have q31 := (Plot.app (@legal_ieval_const q22.obj q18.obj q23 q26) q30 :);
                                                                                  have q32 := (Plot.app (@legal_ieval_const q18.obj q11.obj q19 q26) q31 :); have q33 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q26) q32 :);
                                                                                  have q34 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q26) q33 :); have q35 := (Plot.app (@Obj.legal_prod G κC C q26) (Plot.app
                                                                                  (Plot.asLegal q5 q26) q34) :); have q36 := (Plot.app q35 (Plot.app (Plot.asLegal q10 q26) q33) :); have q48 := (fun (q37 : Probe) (q38 : NSA.Obj.El
                                                                                  (Arr q37.obj q26.obj)) (q39 : NSA.Obj.El q37.obj → HPrime) (q40 : Plot q39) => have q41 := (Plot.app (@legal_ieval_const q37.obj q26.obj q38 q37)
                                                                                  (plot_id q37) :); have q42 := (Plot.app (@legal_ieval_const q26.obj q22.obj q27 q37) q41 :); have q43 := (Plot.app
                                                                                  (@legal_ieval_const q22.obj q18.obj q23 q37) q42 :); have q44 := (Plot.app (@legal_ieval_const q18.obj q11.obj q19 q37) q43 :); have q45 := (Plot.app
                                                                                  (Plot.app (Plot.asLegal q14 q37) q44) q40 :); have q46 := (Plot.app (Plot.app (Plot.asLegal q21 q37) q43) q40 :); (Plot.app (Plot.app
                                                                                  (@Obj.legal_prod G κH H q37) q45) q46 :) :); have q49 := (@plot_fun q26 (fun i => HPrime) (fun i x => HX.Obj H) q15 q16 (fun i =>
                                                                                  instLawElInternalSpaceDyn hPrimes) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i p => Obj.prod (q13 (ieval q19 (ieval q23 (ieval q27 i))) p) (q20
                                                                                  (ieval q23 (ieval q27 i)) p)) q48 :); have q50 := (Plot.app (Plot.app (@legal_mk G κC C κH H qi1 t W q26) q36) q49 :); have q68 := (fun (q51 : Probe)
                                                                                  (q52 : NSA.Obj.El (Arr q51.obj q26.obj)) (q53 : NSA.Obj.El q51.obj → HPrime) (q54 : Plot q53) => have q55 := (Plot.app
                                                                                  (@legal_ieval_const q51.obj q26.obj q52 q51) (plot_id q51) :); have q56 := (Plot.app (@legal_ieval_const q26.obj q22.obj q27 q51) q55 :);
                                                                                  have q57 := (Plot.app (@legal_ieval_const q22.obj q18.obj q23 q51) q56 :); have q58 := (Plot.app (@legal_ieval_const q18.obj q11.obj q19 q51) q57 :);
                                                                                  have q59 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q51) q58 :); have q60 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q51) q59 :);
                                                                                  have q61 := (Plot.app (@legal_hot G κC C κH H qi1 t W q51) (Plot.app (Plot.asLegal q5 q51) q60) :); have q62 := (Plot.app q61 (Plot.app
                                                                                  (Plot.asLegal q14 q51) q58) :); have q63 := (Plot.app q62 (Plot.app (Plot.asLegal q25 q51) q56) :); have q64 := (Plot.app (@Obj.legal_prod G κH H q51)
                                                                                  (Plot.app q63 q54) :); have q65 := (Plot.app (@legal_hot G κC C κH H qi1 t W q51) (Plot.app (Plot.asLegal q10 q51) q59) :); have q66 := (Plot.app q65
                                                                                  (Plot.app (Plot.asLegal q21 q51) q57) :); have q67 := (Plot.app q66 (Plot.app (Plot.asLegal q29 q51) q55) :); (Plot.app q64 (Plot.app q67 q54) :) :);
                                                                                  have q69 := (@plot_fun q26 (fun i => HPrime) (fun i x => HX.Obj H) q15 q16 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x =>
                                                                                  instLawProdInternalSpaceDynZoneSpace) (fun i p => Obj.prod ((q24 (ieval q27 i)).hot p) ((q28 i).hot p)) q68 :); have q70 := (@Bundle.legal_prod G κC C κH H
                                                                                  (Roof.double t) W q26 :); have q71 := (Plot.app q70 (Plot.app (Plot.asLegal q5 q26) q34) :); have q72 := (Plot.app q71 (Plot.app
                                                                                  (Plot.asLegal q10 q26) q33) :); have q73 := (Plot.app (@legal_hot G κC C κH H qi1 t W q26) (Plot.app (Plot.asLegal q5 q26) q34) :); have q74 := (Plot.app q73
                                                                                  (Plot.app (Plot.asLegal q14 q26) q32) :); have q75 := (Plot.app q74 (Plot.app (Plot.asLegal q25 q26) q30) :); have q76 := (Plot.app
                                                                                  (@Plot.app q26 _ _ q6 _ _ _ _ (@legal_hot G κC C κH H qi1 t W q26) _ (Plot.app (Plot.asLegal q10 q26) q33)) (Plot.app (Plot.asLegal q21 q26) q31) :);
                                                                                  have q77 := (Plot.app (@legal_root G κC C κH H qi1 t W q26) (Plot.app (Plot.asLegal q5 q26) q34) :); have q78 := (Plot.app q77 (Plot.app
                                                                                  (Plot.asLegal q14 q26) q32) :); have q79 := (Plot.app q78 (Plot.app (Plot.asLegal q25 q26) q30) :); have q80 := (Plot.app (Plot.app (Plot.app q72 q75)
                                                                                  (Plot.app q76 q29)) q79 :); have q81 := (Plot.app q80 (@Plot.app q26 _ _ _ _ _ _ _ (@Plot.app q26 _ _ q17 _ _ _ _ (@Plot.app q26 _ _ q6 _ _ _ _
                                                                                  (@legal_root G κC C κH H qi1 t W q26) _ (Plot.app (Plot.asLegal q10 q26) q33)) _ (Plot.app (Plot.asLegal q21 q26) q31)) _ q29) :); have q106 := (fun
                                                                                  (q82 : Probe) (q83 : NSA.Obj.El (Arr q82.obj q26.obj)) (q84 : NSA.Obj.El q82.obj → HPrime) (q85 : Plot q84) => have q86 := (Plot.app
                                                                                  (@legal_ieval_const q82.obj q26.obj q83 q82) (plot_id q82) :); have q87 := (Plot.app (@legal_ieval_const q26.obj q22.obj q27 q82) q86 :);
                                                                                  have q88 := (Plot.app (@legal_ieval_const q22.obj q18.obj q23 q82) q87 :); have q89 := (Plot.app (@legal_ieval_const q18.obj q11.obj q19 q82) q88 :);
                                                                                  have q90 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q82) q89 :); have q91 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q82) q90 :);
                                                                                  have q92 := (Plot.app (@legal_hot G κC C κH H qi1 t W q82) (Plot.app (Plot.asLegal q5 q82) q91) :); have q93 := (Plot.app q92 (Plot.app
                                                                                  (Plot.asLegal q14 q82) q89) :); have q94 := (Plot.app q93 (Plot.app (Plot.asLegal q25 q82) q87) :); have q95 := (Plot.app (@Portal.legal_prod G κH H q82)
                                                                                  (Plot.app q94 q85) :); have q96 := (Plot.app (@legal_hot G κC C κH H qi1 t W q82) (Plot.app (Plot.asLegal q10 q82) q90) :); have q97 := (Plot.app q96
                                                                                  (Plot.app (Plot.asLegal q21 q82) q88) :); have q98 := (Plot.app q97 (Plot.app (Plot.asLegal q29 q82) q86) :); have q99 := (Plot.app (Plot.app q95
                                                                                  (Plot.app q98 q85)) (@Plot.app q82 _ _ q15 q16 _ _ _ (Plot.app (Plot.asLegal q14 q82) q89) _ q85) :); have q100 := (Plot.app (Plot.app
                                                                                  (Plot.asLegal q21 q82) q88) q85 :); have q101 := (Plot.app (@legal_way G κC C κH H qi1 t W q82) (Plot.app (Plot.asLegal q5 q82) q91) :);
                                                                                  have q102 := (Plot.app q101 (Plot.app (Plot.asLegal q14 q82) q89) :); have q103 := (Plot.app q102 (Plot.app (Plot.asLegal q25 q82) q87) :);
                                                                                  have q104 := (Plot.app (@Plot.app q82 _ _ _ _ _ _ _ (@Plot.app q82 _ _ q17 _ _ _ _ (@Plot.app q82 _ _ q6 _ _ _ _ (@legal_way G κC C κH H qi1 t W q82) _
                                                                                  (Plot.app (Plot.asLegal q10 q82) q90)) _ (Plot.app (Plot.asLegal q21 q82) q88)) _ (Plot.app (Plot.asLegal q29 q82) q86)) q85 :); (Plot.app (Plot.app
                                                                                  (Plot.app q99 q100) (Plot.app q103 q85)) q104 :) :); have q107 := (@plot_fun q26 (fun i => HPrime) (fun i x => Portal (Obj.prod ((q24 (ieval q27 i)).hot x)
                                                                                  ((q28 i).hot x)) (Obj.prod (q13 (ieval q19 (ieval q23 (ieval q27 i))) x) (q20 (ieval q23 (ieval q27 i)) x))) q15 (Portal.space H) (fun i =>
                                                                                  instLawElInternalSpaceDyn hPrimes) (fun i x => Portal.instLawSpace) (fun i p => Portal.prod ((q24 (ieval q27 i)).way p) ((q28 i).way p)) q106 :);
                                                                                  have q121 : (∀ (q108 : NSA.Obj.El q26.obj) (q109 : Probe), Plot fun (i : NSA.Obj.El q109.obj) (p : HPrime) => Obj.prod (q13 (ieval q19 (ieval q23
                                                                                    (ieval q27 q108))) p) (q20 (ieval q23 (ieval q27 q108)) p)) := (fun (q108 : NSA.Obj.El q26.obj) => let q114 := (ieval q19 (ieval q23 (ieval q27 q108)) :);
                                                                                  (fun (q109 : Probe) => have q118 := (fun (q110 : Probe) (q111 : NSA.Obj.El (Arr q110.obj q109.obj)) (q112 : NSA.Obj.El q110.obj → HPrime)
                                                                                  (q113 : Plot q112) => have q115 := (@legal_out G κC C κH H qi1 t W (q4 (ieval q8 (ieval q12 q114))) (q13 q114) (q24 (ieval q27 q108)) q110 :);
                                                                                  have q116 := (Plot.app (@Obj.legal_prod G κH H q110) (Plot.app q115 q113) :); have q117 := (@legal_out G κC C κH H qi1 t W (q9 (ieval q12 q114)) (q20
                                                                                  (ieval q23 (ieval q27 q108))) (q28 q108) q110 :); (Plot.app q116 (Plot.app q117 q113) :) :); (@plot_fun q109 (fun i => HPrime) (fun i x => HX.Obj H) q15 q16
                                                                                  (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i p => Obj.prod (q13 q114 p) (q20 (ieval q23
                                                                                  (ieval q27 q108)) p)) q118 :) :) :); have q122 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (Plot.app q50 q69) q81) q107) q121
                                                                                  (@plot_proof q26 _ q121) :); have q152 : (∀ (q123 : NSA.Obj.El q26.obj) (q124 : Probe), Plot fun (i : NSA.Obj.El q124.obj) (p : HPrime) => Portal.prod ((q24
                                                                                                                 (ieval q27 q123)).way p) ((q28 q123).way p)) := (fun (q123 : NSA.Obj.El q26.obj) => let q129 := (ieval q27 q123 :);
                                                                                  let q130 := (ieval q19 (ieval q23 q129) :); let q131 := (ieval q12 q130 :); let q132 := (q4 (ieval q8 q131) :);
                                                                                  have q136 := (@instAllLegal G κC C κH H qi1 t W q132 (q13 q130) :); (fun (q124 : Probe) => have q149 := (fun (q125 : Probe) (q126 : NSA.Obj.El
                                                                                  (Arr q125.obj q124.obj)) (q127 : NSA.Obj.El q125.obj → HPrime) (q128 : Plot q127) => have q133 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) q132 q125 :);
                                                                                  have q134 := (Plot.app (@legal_hot G κC C κH H qi1 t W q125) q133 :); have q135 := (@legal_out G κC C κH H qi1 t W q132 (q13 q130) (q24 q129) q125 :);
                                                                                  have q137 := (Plot.app (Plot.app q134 q135) (@legal_auto _ _ _ q136 (q24 q129) q125) :); have q138 := (Plot.app (@Portal.legal_prod G κH H q125)
                                                                                  (Plot.app q137 q128) :); have q139 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) (q9 q131) q125 :); have q140 := (Plot.app
                                                                                  (@legal_hot G κC C κH H qi1 t W q125) q139 :); have q141 := (@legal_out G κC C κH H qi1 t W (q9 q131) (q20 (ieval q23 q129)) (q28 q123) q125 :);
                                                                                  have q142 := (@legal_auto _ _ _ (@instAllLegal G κC C κH H _ t W _ _) (q28 q123) q125 :); have q143 := (Plot.app (Plot.app (Plot.app q140 q141) q142) q128 :);
                                                                                  have q144 := (Plot.app (Plot.app q138 q143) (Plot.app q135 q128) :); have q145 := (Plot.app (@legal_way G κC C κH H qi1 t W q125) q133 :);
                                                                                  have q146 := (Plot.app (Plot.app q145 q135) (@legal_auto _ _ _ q136 (q24 q129) q125) :); have q147 := (Plot.app (Plot.app q144 (Plot.app q141 q128))
                                                                                  (Plot.app q146 q128) :); have q148 := (Plot.app (@Plot.app q125 _ _ _ _ _ _ _ (@Plot.app q125 _ _ q17 _ _ _ _ (@Plot.app q125 _ _ q6 _ _ _ _
                                                                                  (@legal_way G κC C κH H qi1 t W q125) _ q139) _ q141) _ q142) q128 :); (Plot.app q147 q148 :) :); (@plot_fun q124 (fun i => HPrime) (fun i x => Portal
                                                                                  (Obj.prod ((q24 q129).hot x) ((q28 q123).hot x)) (Obj.prod (q13 q130 x) (q20 (ieval q23 q129) x))) q15 (Portal.space H) (fun i =>
                                                                                  instLawElInternalSpaceDyn hPrimes) (fun i x => Portal.instLawSpace) (fun i p => Portal.prod ((q24 q129).way p) ((q28 q123).way p)) q149 :) :) :);
                                                                                  have q153 := (@Plot.app _ _ _ _ _ _ _ _ q122 q152 (@plot_proof q26 _ q152) :); have q160 := (fun (q154 : NSA.Obj.El q26.obj) =>
                                                                                  have q159 := (fun {q155 : HPrime} (q156 : q155 ∈ t.primes) => have q157 := (@valid _ κC C κH H qi1 _ W (q4 (ieval q8 (ieval q12 (ieval q19 (ieval q23
                                                                                  (ieval q27 q154)))))) (q13 (ieval q19 (ieval q23 (ieval q27 q154)))) (q24 (ieval q27 q154)) _ q156 :); have q158 := (@valid _ κC C κH H qi1 _ W (q9 (ieval q12
                                                                                  (ieval q19 (ieval q23 (ieval q27 q154))))) (q20 (ieval q23 (ieval q27 q154))) (q28 q154) _ q156 :); (Portal.Valid.prod q157 q158 :) :); (@q159 :) :);
                                                                                  (@Plot.app _ _ _ _ _ _ _ _ q153 q160 (@plot_proof q26 _ q160) :) :); have q165 := (fun (q163 : NSA.Obj.El q22.obj) => @legal_out G κC C κH H qi1 t W (q4
                                                                                  (ieval q8 (ieval q12 (ieval q19 (ieval q23 q163))))) (q13 (ieval q19 (ieval q23 q163))) (q24 q163) :); have q169 := (fun (q166 : NSA.Obj.El q22.obj)
                                                                                  (q167 : Cover W (q9 (ieval q12 (ieval q19 (ieval q23 q166)))) (q20 (ieval q23 q166))) => @legal_out G κC C κH H qi1 t W (q9 (ieval q12 (ieval q19
                                                                                  (ieval q23 q166)))) (q20 (ieval q23 q166)) q167 :); have q182 := (fun (q170 : NSA.Obj.El q22.obj) (q171 : Legal (q13 (ieval q19 (ieval q23 q170))))
                                                                                  (q172 : Legal (q20 (ieval q23 q170))) => fun (q173 : Probe) => have q179 := (fun (q174 : Probe) (q175 : NSA.Obj.El (Arr q174.obj q173.obj))
                                                                                  (q176 : NSA.Obj.El q174.obj → HPrime) (q177 : Plot q176) => have q178 := (Plot.app (@Obj.legal_prod G κH H q174) (Plot.app (q171 q174) q177) :);
                                                                                  (Plot.app q178 (Plot.app (q172 q174) q177) :) :); (@plot_fun q173 (fun i => HPrime) (fun i x => HX.Obj H) q15 q16 (fun i => instLawElInternalSpaceDyn hPrimes)
                                                                                  (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i p => Obj.prod (q13 (ieval q19 (ieval q23 q170)) p) (q20 (ieval q23 q170) p)) q179 :) :);
                                                                                  have q208 := (fun (q183 : NSA.Obj.El q22.obj) (q184 : Cover W (q9 (ieval q12 (ieval q19 (ieval q23 q183)))) (q20 (ieval q23 q183))) (q185 : Legal (q13
                                                                                  (ieval q19 (ieval q23 q183)))) (q186 : Legal (q20 (ieval q23 q183))) => have q198 := (@instAllLegal G κC C κH H qi1 t W (q9 (ieval q12 (ieval q19
                                                                                  (ieval q23 q183)))) (q20 (ieval q23 q183)) :); (fun (q187 : Probe) => have q205 := (fun (q188 : Probe) (q189 : NSA.Obj.El (Arr q188.obj q187.obj))
                                                                                  (q190 : NSA.Obj.El q188.obj → HPrime) (q191 : Plot q190) => have q192 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) (q4 (ieval q8 (ieval q12 (ieval q19
                                                                                  (ieval q23 q183))))) q188 :); have q193 := (Plot.app (@legal_hot G κC C κH H qi1 t W q188) q192 :); have q194 := (@legal_auto _ _ _
                                                                                  (@instAllLegal G κC C κH H _ t W _ _) (q24 q183) q188 :); have q195 := (Plot.app (Plot.app (Plot.app q193 (q185 q188)) q194) q191 :);
                                                                                  have q196 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) (q9 (ieval q12 (ieval q19 (ieval q23 q183)))) q188 :); have q197 := (Plot.app
                                                                                  (@legal_hot G κC C κH H qi1 t W q188) q196 :); have q199 := (Plot.app (Plot.app q197 (q186 q188)) (@legal_auto _ _ _ q198 q184 q188) :);
                                                                                  have q200 := (Plot.app (Plot.app (@Portal.legal_prod G κH H q188) q195) (Plot.app q199 q191) :); have q201 := (Plot.app (Plot.app q200 (Plot.app
                                                                                  (q185 q188) q191)) (Plot.app (q186 q188) q191) :); have q202 := (Plot.app (@legal_way G κC C κH H qi1 t W q188) q192 :); have q203 := (Plot.app (Plot.app
                                                                                  (Plot.app q202 (q185 q188)) q194) q191 :); have q204 := (Plot.app (@Plot.app q188 _ _ _ _ _ _ _ (@Plot.app q188 _ _ q17 _ _ _ _ (@Plot.app q188 _ _ q6 _ _ _ _
                                                                                  (@legal_way G κC C κH H qi1 t W q188) _ q196) _ (q186 q188)) _ (@legal_auto _ _ _ q198 q184 q188)) q191 :); (Plot.app (Plot.app q201 q203) q204 :) :);
                                                                                  (@plot_fun q187 (fun i => HPrime) (fun i x => Portal (Obj.prod ((q24 q183).hot x) (q184.hot x)) (Obj.prod (q13 (ieval q19 (ieval q23 q183)) x) (q20
                                                                                  (ieval q23 q183) x))) q15 (Portal.space H) (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => Portal.instLawSpace) (fun i p => Portal.prod
                                                                                  ((q24 q183).way p) (q184.way p)) q205 :) :) :); have q216 := (fun (q209 : NSA.Obj.El q22.obj) (q210 : Cover W (q9 (ieval q12 (ieval q19 (ieval q23 q209))))
                                                                                  (q20 (ieval q23 q209))) => have q215 := (fun {q211 : HPrime} (q212 : q211 ∈ t.primes) => have q213 := (@valid _ κC C κH H qi1 _ W (q9 (ieval q12 (ieval q19
                                                                                  (ieval q23 q209)))) (q20 (ieval q23 q209)) q210 _ q212 :); have q214 := (@valid _ κC C κH H qi1 _ W (q4 (ieval q8 (ieval q12 (ieval q19 (ieval q23 q209)))))
                                                                                  (q13 (ieval q19 (ieval q23 q209))) (q24 q209) _ q212 :); (Portal.Valid.prod q214 q213 :) :); (@q215 :) :); (@plot_fun q22 (fun i => Cover W (q9 (ieval q12
                                                                                  (ieval q19 (ieval q23 i)))) (q20 (ieval q23 i))) (fun i x => Cover W (Obj.prod (q4 (ieval q8 (ieval q12 (ieval q19 (ieval q23 i))))) (q9 (ieval q12 (ieval q19
                                                                                  (ieval q23 i))))) fun p => Obj.prod (q13 (ieval q19 (ieval q23 i)) p) (q20 (ieval q23 i) p)) (space W) (space W) (fun i => instLawSpace) (fun i x =>
                                                                                  instLawSpace) (fun i b => have this := q165 i; have this_1 := q169 i b;
                                                                                  { hot := fun p => Obj.prod ((q24 i).hot p) (b.hot p), root := Bundle.prod (q24 i).root b.root, way := fun p => Portal.prod ((q24 i).way p)
                                                                                      (b.way p), legal_out := q182 i this this_1, legal_way' := q208 i b this this_1, valid := @q216 i b }) q162 :) :); (@plot_fun q18 (fun i => Cover W (q4
                                                                                  (ieval q8 (ieval q12 (ieval q19 i)))) (q13 (ieval q19 i))) (fun i x => Cover W (q9 (ieval q12 (ieval q19 i))) (q20 i) → Cover W (Obj.prod (q4 (ieval q8
                                                                                  (ieval q12 (ieval q19 i)))) (q9 (ieval q12 (ieval q19 i)))) fun p => Obj.prod (q13 (ieval q19 i) p) (q20 i p)) (space W) q219 (fun i => instLawSpace)
                                                                                  (fun i x => instLawForallHom) (fun i a b => have this := q220 a; have this_1 := q220 b;
                                                                                  { hot := fun p => Obj.prod (a.hot p) (b.hot p), root := Bundle.prod a.root b.root, way := fun p => Portal.prod (a.way p)
                                                                                      (b.way p), legal_out := q233 this this_1, legal_way' := q262 a b this this_1, valid := @q272 (q4 (ieval q8 (ieval q12 (ieval q19 i)))) (q9 (ieval q12
                                                                                      (ieval q19 i))) (q13 (ieval q19 i)) (q20 i) a b }) q218 :) :); (@plot_fun q11 (fun i => HPrime → HX.Obj H) (fun i x => Cover W (q4 (ieval q8
                                                                                  (ieval q12 i))) (q13 i) → Cover W (q9 (ieval q12 i)) x → Cover W (Obj.prod (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))) fun p => Obj.prod (q13 i p)
                                                                                  (x p)) q17 (Space.hom (space W) q219) (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i {Y'} a b => have this := q220 a; have this_1 := q220 b;
                                                                                  { hot := fun p => Obj.prod (a.hot p) (b.hot p), root := Bundle.prod a.root b.root, way := fun p => Portal.prod (a.way p)
                                                                                      (b.way p), legal_out := q233 this this_1, legal_way' := q262 a b this this_1, valid := @q272 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))
                                                                                      (q13 i) Y' a b }) q274 :) :); (@plot_fun q7 (fun i => HPrime → HX.Obj H) (fun i x => {Y' : HPrime → HX.Obj H} → Cover W (q4 (ieval q8 i)) x → Cover W
                                                                                  (q9 i) Y' → Cover W (Obj.prod (q4 (ieval q8 i)) (q9 i)) fun p => Obj.prod (x p) (Y' p)) q17 q277 (fun i => instLawForallHom) (fun i x => instLawForallHom)
                                                                                  (fun i {X' Y'} a b => have this := q220 a; have this_1 := q220 b;
                                                                                  { hot := fun p => Obj.prod (a.hot p) (b.hot p), root := Bundle.prod a.root b.root, way := fun p => Portal.prod (a.way p)
                                                                                      (b.way p), legal_out := q233 this this_1, legal_way' := q262 a b this this_1, valid := @q272 (q4 (ieval q8 i)) (q9 i) X' Y' a b }) q276 :) :);
                                                                                  (@plot_fun q2 (fun i => HX.Obj C) (fun i x => {X' Y' : HPrime → HX.Obj H} → Cover W (q4 i) X' → Cover W x Y' → Cover W (Obj.prod (q4 i) x) fun p => Obj.prod
                                                                                  (X' p) (Y' p)) q6 q280 (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {Y} {X' Y'} a b => have this := q220 a;
                                                                                  have this_1 := q220 b; { hot := fun p => Obj.prod (a.hot p) (b.hot p), root := Bundle.prod a.root b.root, way := fun p => Portal.prod (a.way p)
                                                                                                             (b.way p), legal_out := q233 this this_1, legal_way' := q262 a b this this_1, valid := @q272 (q4 i) Y X' Y' a b }) q279 :) :);
                                                                                  (@plot_fun q1 (fun i => HX.Obj C) (fun i x => {Y : HX.Obj C} → {X' Y' : HPrime → HX.Obj H} → Cover W x X' → Cover W Y Y' → Cover W (Obj.prod x Y) fun p =>
                                                                                     Obj.prod (X' p) (Y' p)) q6 (Space.hom q6 q280) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {X Y} {X' Y'} a b =>
                                                                                     have this := q220 a; have this_1 := q220 b; { hot := fun p => Obj.prod (a.hot p) (b.hot p), root := Bundle.prod a.root b.root, way := fun p => Portal.prod
                                                                                                                                     (a.way p) (b.way p), legal_out := q233 this this_1, legal_way' := q262 a b this this_1, valid := @q272 X Y X' Y' a b }) q282 :))
theorem legal_gainAt : Legal (@gainAt G _ C _ H _ t W) := by unfold gainAt; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                               Plot.app (Plot.app (Scale.legal_sub J_4) (Plot.app (Plot.app (Sub.legal_dim J_4) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hot J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app
  (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_4)) (Plot.app
  (Plot.app (Plot.app (Plot.app (Portal.legal_cross J_4) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hot J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_4)) (Plot.app (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_4)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_way J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
  (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_4)) (Plot.app (Plot.app (Plot.app (Plot.app
  (Plot.app (legal_red J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app
  (Plot.app (Plot.app (legal_hot J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))
  (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4)
                                                                        (Plot.app (legal_ieval_const r_3 J_4)
                                                                           (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (legal_root J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) a_4) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Scale.legal_mul J_4) (legal_auto (3 * Scale.res G t.bar / 2) J_4)) (Plot.app (Plot.app (Sub.legal_dim J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))
theorem legal_gain : Legal (@gain G _ C _ H _ t W) := by unfold gain; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app
                                                           (Plot.app (Scale.legal_sumOn J_3) (legal_auto hPrimes J_3)) (legal_auto t.pays J_3)) (plot_proof fun i => Roof.pays_light t)) (Plot.app (Plot.app (Plot.app (Plot.app
  (legal_gainAt J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)
theorem legal_mark' : Legal (@mark' G _ C _ H _ t W) := by unfold mark'; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app
                                                             (Scale.legal_add J_3) (Plot.app (Plot.app (Plot.app (Plot.app (legal_mark J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                             (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_hot J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                             (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app
                                                             (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                                                             (Plot.app (Plot.app (Plot.app (legal_root J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                             (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                                                             (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) a_3)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_gain J_3) (Plot.app
  (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)
theorem legal_red' : Legal (@red' G _ C _ H _ t W) := by unfold red'; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                           Plot.app (Plot.app (Plot.app (Plot.app (Portal.legal_send J_4) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hot J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app
                                                           (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app
                                                           (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app
                                                           (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app
                                                           (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                           (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app (Plot.app
                                                           (legal_way J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                           (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                           (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))
                                                           (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_red J_4) (Plot.app
  (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Plot.app (legal_hot J_4)
  (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4)
  (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (legal_root J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
  (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
    (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a_4)

theorem legal_gains (U : X.Sub) : Legal (a.gainAt U) := by
  have : Legal X' := a.legal_out
  exact fun I =>
          Plot.app
            (Plot.app (Plot.app (Plot.app (legal_gainAt I) (legal_auto X I)) (this I)) (legal_auto a I))
            (legal_auto U I)

def Passes (g : ∀ p, a.hot p ⟶ₕ b.hot p) (f' : ∀ p, X' p ⟶ₕ Y' p) :=
  ∀ p ∈ t.primes, (a.way p).Maps (b.way p) (g p) (f' p)


variable {I : NSA.Obj.{3}} {x : I → C.Obj} {y : I → HPrime → H.Obj}
  {f : ∀ i, Cover W (x i) (y i)} {U : ∀ i, (x i).Sub}

set_option maxHeartbeats 4000000 in
theorem twoway_gainAt {p : I → HPrime} (hx : Petit x) (hy : Petit y)
    (hf : Petit f) (hp : Petit p) (hu : Richly U) :
    TwoWay (fun i => (f i).gainAt (U i) (p i)) := by
  have := W.fertile
  have := W.warm
  unfold gainAt
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q23 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : x q1 ≍ x q2) (q4 : y q1 ≍ y q2) (q5 : f q1 ≍ f q2) (q6 : p q1 ≍ p q2) => have q21 := (fun (q7 : HPrime → HX.Obj H) (q8 : HPrime → HX.Obj H) (q9 : q7 = q8) => have q19 := (fun
     (q10 : Cover W (x q1) q7) (q11 : Cover W (x q1) q7) (q12 : q10 ≍ q11) => have q17 := (fun (q13 : HPrime) (q14 : HPrime) (q15 : q13 = q14) => @Eq.ndrec HPrime q13 (fun a' => q10.hot q13 ≍ q10.hot a') (@HEq.refl (HX.Obj H)
     (q10.hot q13)) q14 q15 :); (@Eq.ndrec _ _ (fun self' => ∀ (a a' : HPrime), a = a' → q10.hot a ≍ self'.hot a') q17 _ (eq_of_heq q12) :) :); (@Eq.ndrec _ _ (fun X'' => ∀ (self : Cover W (x q1) q7) (self' : Cover W
     (x q1) X''), self ≍ self' → ∀ (a a' : HPrime), a = a' → self.hot a ≍ self'.hot a') q19 _ q9 :) :);
     (@Eq.ndrec (HX.Obj C) (x q1) (fun X' => ∀ (X'_1 X'' : HPrime → HX.Obj H), X'_1 = X'' → ∀ (self : Cover W (x q1) X'_1) (self' : Cover W X' X''), self ≍ self' → ∀ (a a' : HPrime), a = a' → self.hot a ≍ self'.hot a') q21 (x q2)
        (eq_of_heq q3) (y q1) (y q2) (eq_of_heq q4) (f q1) (f q2) q5 (p q1) (p q2) (eq_of_heq q6) :)
   have q24 := RichMeta.Knot.plug (OnKernel.all q23) (@Petit.knotted I _ _ _ x hx)
   have q25 := RichMeta.Knot.plug q24 (@Petit.knotted I _ _ _ y hy)
   have q26 := RichMeta.Knot.plug (RichMeta.Knot.plug q25 (Petit.knotted hf)) (Petit.knotted hp)
   have q36 := fun (q27 : Probe) => have q34 := (fun (q28 : Probe) (q29 : NSA.Obj.El (Arr q28.obj q27.obj)) (q30 : NSA.Obj.El q28.obj → NSA.Obj.El I) (q31 : Plot q30) => have q32 := (Plot.app (@legal_hot G κC C κH H qi1 t W q28) (Plot.app
     (Petit.legal hx q28) q31) :); have q33 := (Plot.app (Plot.app q32 (Plot.app (Petit.legal hy q28) q31)) (Plot.app (Petit.legal hf q28) q31) :); (Plot.app q33 (Plot.app (Petit.legal hp q28) q31) :) :);
     (@plot_fun q27 (fun i => NSA.Obj.El I) (fun i x => HX.Obj H) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κH H) (@zoneSpace G κH H))) (fun i => instLawElInternalSpaceDyn I)
        (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => (f i_1).hot (p i_1)) q34 :)
   have q53 := fun (q37 : NSA.Obj.El I) (q38 : NSA.Obj.El I) (q39 : x q37 ≍ x q38) (q40 : y q37 ≍ y q38) (q41 : f q37 ≍ f q38) => have q51 := (fun (q42 : HPrime → HX.Obj H) (q43 : HPrime → HX.Obj H) (q44 : q42 = q43) => have q49 := (fun
     (q45 : Cover W (x q37) q42) (q46 : Cover W (x q37) q42) (q47 : q45 ≍ q46) => @Eq.ndrec (Cover W (x q37) q42) q45 (fun self' => q45.hot ≍ self'.hot) (@HEq.refl (HPrime → HX.Obj H) q45.hot) q46 (eq_of_heq q47) :); (@Eq.ndrec _ _
     (fun X'' => ∀ (self : Cover W (x q37) q42) (self' : Cover W (x q37) X''), self ≍ self' → self.hot ≍ self'.hot) q49 _ q44 :) :);
     (@Eq.ndrec (HX.Obj C) (x q37) (fun X' => ∀ (X'_1 X'' : HPrime → HX.Obj H), X'_1 = X'' → ∀ (self : Cover W (x q37) X'_1) (self' : Cover W X' X''), self ≍ self' → self.hot ≍ self'.hot) q51 (x q38) (eq_of_heq q39) (y q37) (y q38)
        (eq_of_heq q40) (f q37) (f q38) q41 :)
   have q54 := RichMeta.Knot.plug (OnKernel.all q53) (@Petit.knotted I _ _ _ x hx)
   have q55 := RichMeta.Knot.plug q54 (@Petit.knotted I _ _ _ y hy)
   have q65 := fun (q56 : Probe) => have q63 := (fun (q57 : Probe) (q58 : NSA.Obj.El (Arr q57.obj q56.obj)) (q59 : NSA.Obj.El q57.obj → NSA.Obj.El I) (q60 : Plot q59) => have q61 := (Plot.app (@legal_hot G κC C κH H qi1 t W q57) (Plot.app
     (Petit.legal hx q57) q60) :); (Plot.app (Plot.app q61 (Plot.app (Petit.legal hy q57) q60)) (Plot.app (Petit.legal hf q57) q60) :) :);
     (@plot_fun q56 (fun i => NSA.Obj.El I) (fun i x => HPrime → HX.Obj H) (internalSpace Dyn) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κH H)
        (@zoneSpace G κH H)))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawForallHom) (fun i i_1 => (f i_1).hot) q63 :)
   have q66 := Petit.of_knotted (RichMeta.Knot.plug q55 (Petit.knotted hf)) q65
   have q83 := fun (q67 : NSA.Obj.El I) (q68 : NSA.Obj.El I) (q69 : x q67 ≍ x q68) (q70 : y q67 ≍ y q68) (q71 : f q67 ≍ f q68) => have q81 := (fun (q72 : HPrime → HX.Obj H) (q73 : HPrime → HX.Obj H) (q74 : q72 = q73) => have q79 := (fun
     (q75 : Cover W (x q67) q72) (q76 : Cover W (x q67) q72) (q77 : q75 ≍ q76) => @Eq.ndrec (Cover W (x q67) q72) q75 (fun self' => q75.root ≍ self'.root) (@HEq.refl (W.Bundle (x q67) q75.hot) q75.root) q76 (eq_of_heq q77) :);
     (@Eq.ndrec _ _ (fun X'' => ∀ (self : Cover W (x q67) q72) (self' : Cover W (x q67) X''), self ≍ self' → self.root ≍ self'.root) q79 _ q74 :) :);
     (@Eq.ndrec (HX.Obj C) (x q67) (fun X' => ∀ (X'_1 X'' : HPrime → HX.Obj H), X'_1 = X'' → ∀ (self : Cover W (x q67) X'_1) (self' : Cover W X' X''), self ≍ self' → self.root ≍ self'.root) q81 (x q68) (eq_of_heq q69) (y q67) (y q68)
        (eq_of_heq q70) (f q67) (f q68) q71 :)
   have q84 := RichMeta.Knot.plug (OnKernel.all q83) (@Petit.knotted I _ _ _ x hx)
   have q85 := RichMeta.Knot.plug q84 (@Petit.knotted I _ _ _ y hy)
   have q95 := fun (q86 : Probe) => have q93 := (fun (q87 : Probe) (q88 : NSA.Obj.El (Arr q87.obj q86.obj)) (q89 : NSA.Obj.El q87.obj → NSA.Obj.El I) (q90 : Plot q89) => have q91 := (Plot.app (@legal_root G κC C κH H qi1 t W q87) (Plot.app
     (Petit.legal hx q87) q90) :); (Plot.app (Plot.app q91 (Plot.app (Petit.legal hy q87) q90)) (Plot.app (Petit.legal hf q87) q90) :) :);
     (@plot_fun q86 (fun i => NSA.Obj.El I) (fun i x_1 => W.Bundle (x x_1) (f x_1).hot) (internalSpace Dyn) W.space (fun i => instLawElInternalSpaceDyn I) (fun i x_1 => W.law (x x_1) (f x_1).hot) (fun i i_1 => (f i_1).root) q93 :)
   have q96 := Petit.of_knotted (RichMeta.Knot.plug q85 (Petit.knotted hf)) q95
   have q113 := fun (q97 : NSA.Obj.El I) (q98 : NSA.Obj.El I) (q99 : (f q97).hot (p q97) ≍ (f q98).hot (p q98)) (q100 : y q97 (p q97) ≍ y q98 (p q98)) (q101 : (f q97).way (p q97) ≍ (f q98).way (p q98)) => have q111 := (fun (q102 : HX.Obj H)
     (q103 : HX.Obj H) (q104 : q102 = q103) => have q109 := (fun (q105 : Portal ((f q97).hot (p q97)) q102) (q106 : Portal ((f q97).hot (p q97)) q102) (q107 : q105 ≍ q106) => @Eq.ndrec (Portal ((f q97).hot (p q97)) q102) q105 (fun self' =>
     q105.src ≍ self'.src) (@HEq.refl (HX.Obj H) q105.src) q106 (eq_of_heq q107) :); (@Eq.ndrec _ _ (fun X'' => ∀ (self : Portal ((f q97).hot (p q97)) q102) (self' : Portal ((f q97).hot
     (p q97)) X''), self ≍ self' → self.src ≍ self'.src) q109 _ q104 :) :); (@Eq.ndrec (HX.Obj H) ((f q97).hot (p q97)) (fun X' => ∀ (X'_1 X'' : HX.Obj H), X'_1 = X'' → ∀ (self : Portal ((f q97).hot (p q97)) X'_1)
                                                                               (self' : Portal X' X''), self ≍ self' → self.src ≍ self'.src) q111 ((f q98).hot (p q98)) (eq_of_heq q99) (y q97 (p q97)) (y q98 (p q98)) (eq_of_heq q100)
                                                                               ((f q97).way (p q97)) ((f q98).way (p q98)) q101 :)
   have q121 := fun (q118 : HPrime) (q119 : HPrime) (q120 : q118 ≍ q119) => @HEq.refl (Type 1) (HX.Obj H)
   have q123 := fun (q114 : NSA.Obj.El I) (q115 : NSA.Obj.El I) (q116 : y q114 ≍ y q115) (q117 : p q114 ≍ p q115) => RichMeta.Knot.applyEq _ _ _ _ _ _ _ _ q116 q117 q121
   have q124 := RichMeta.Knot.plug (OnKernel.all q123) (@Petit.knotted I _ _ _ y hy)
   have q125 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q113) q26) (RichMeta.Knot.plug q124 (Petit.knotted hp))
   have q149 := fun (q126 : NSA.Obj.El I) (q127 : NSA.Obj.El I) (q128 : x q126 ≍ x q127) (q129 : y q126 ≍ y q127) (q130 : f q126 ≍ f q127) (q131 : p q126 ≍ p q127) => have q147 := (fun (q132 : HPrime → HX.Obj H) (q133 : HPrime → HX.Obj H)
     (q134 : q132 = q133) => have q145 := (fun (q135 : Cover W (x q126) q132) (q136 : Cover W (x q126) q132) (q137 : q135 ≍ q136) => have q143 := (fun (q138 : HPrime) (q139 : HPrime) (q140 : q138 = q139) => have q141 := (@HEq.refl (Portal
     (q135.hot q138) (q132 q138)) (q135.way q138) :); (@Eq.ndrec HPrime q138 (fun p' => q135.way q138 ≍ q135.way p') q141 q139 q140 :) :); (@Eq.ndrec _ _ (fun self' => ∀ (p p' : HPrime), p = p' → q135.way p ≍ self'.way p') q143 _
     (eq_of_heq q137) :) :); (@Eq.ndrec _ _ (fun X'' => ∀ (self : Cover W (x q126) q132) (self' : Cover W (x q126) X''), self ≍ self' → ∀ (p p' : HPrime), p = p' → self.way p ≍ self'.way p') q145 _ q134 :) :);
     (@Eq.ndrec (HX.Obj C) (x q126) (fun X' => ∀ (X'_1 X'' : HPrime → HX.Obj H), X'_1 = X'' → ∀ (self : Cover W (x q126) X'_1) (self' : Cover W X' X''), self ≍ self' → ∀ (p p' : HPrime), p = p' → self.way p ≍ self'.way p') q147 (x q127)
        (eq_of_heq q128) (y q126) (y q127) (eq_of_heq q129) (f q126) (f q127) q130 (p q126) (p q127) (eq_of_heq q131) :)
   have q150 := RichMeta.Knot.plug (OnKernel.all q149) (@Petit.knotted I _ _ _ x hx)
   have q151 := RichMeta.Knot.plug q150 (@Petit.knotted I _ _ _ y hy)
   have q152 := RichMeta.Knot.plug (RichMeta.Knot.plug q151 (Petit.knotted hf)) (Petit.knotted hp)
   have q169 := fun (q153 : Probe) => have q167 := (fun (q154 : Probe) (q155 : NSA.Obj.El (Arr q154.obj q153.obj)) (q156 : NSA.Obj.El q154.obj → NSA.Obj.El I) (q157 : Plot q156) => have q158 := (Plot.app
     (@legal_hot G κC C κH H qi1 t W q154) (Plot.app (Petit.legal hx q154) q157) :); have q159 := (Plot.app q158 (Plot.app (Petit.legal hy q154) q157) :); have q160 := (Plot.app q159 (Plot.app (Petit.legal hf q154) q157) :);
     have q161 := (Plot.app q160 (Plot.app (Petit.legal hp q154) q157) :); have q162 := (Plot.app (Plot.app (@Portal.legal_src G κH H q154) q161) (@Plot.app q154 _ _ _ _ _ _ _ (Plot.app (Petit.legal hy q154) q157) _ (Plot.app
     (Petit.legal hp q154) q157)) :); have q163 := (Plot.app (@legal_way G κC C κH H qi1 t W q154) (Plot.app (Petit.legal hx q154) q157) :); have q164 := (Plot.app q163 (Plot.app (Petit.legal hy q154) q157) :); have q165 := (Plot.app q164
     (Plot.app (Petit.legal hf q154) q157) :); have q166 := (Plot.app q165 (Plot.app (Petit.legal hp q154) q157) :); (Plot.app q162 q166 :) :);
     (@plot_fun q153 (fun i => NSA.Obj.El I) (fun i x => HX.Obj H) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κH H) (@zoneSpace G κH H))) (fun i => instLawElInternalSpaceDyn I)
        (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => ((f i_1).way (p i_1)).src) q167 :)
   have q170 := Petit.of_knotted (RichMeta.Knot.plug q125 q152) q169
   have q194 := fun (q171 : NSA.Obj.El I) (q172 : NSA.Obj.El I) (q173 : Knobs.prod ((f q171).way (p q171)).src.wire ((f q171).hot (p q171)).wire ≍ Knobs.prod ((f q172).way (p q172)).src.wire ((f q172).hot (p q172)).wire) (q174 : Zone.prod
     ((f q171).way (p q171)).src.num ((f q171).hot (p q171)).num ≍ Zone.prod ((f q172).way (p q172)).src.num ((f q172).hot (p q172)).num) (q175 : Zone.prod ((f q171).way (p q171)).src.den ((f q171).hot (p q171)).den ≍ Zone.prod
     ((f q172).way (p q172)).src.den ((f q172).hot (p q172)).den) => have q190 := (fun (q176 : H.Zone (Knobs.prod ((f q171).way (p q171)).src.wire ((f q171).hot (p q171)).wire)) (q177 : H.Zone (Knobs.prod ((f q171).way (p q171)).src.wire
     ((f q171).hot (p q171)).wire)) (q178 : q176 ≍ q177) => have q188 := (fun (q179 : H.Zone (Knobs.prod ((f q171).way (p q171)).src.wire ((f q171).hot (p q171)).wire)) (q180 : H.Zone (Knobs.prod ((f q171).way (p q171)).src.wire
     ((f q171).hot (p q171)).wire)) (q181 : q179 ≍ q180) => have q186 := (fun (q182 : q179 ≤ q176) (q183 : q179 ≤ q176) (q184 : q182 ≍ q183) => @Eq.ndrec _ q182 (fun (le' : q179 ≤ q176) =>
     { wire := Knobs.prod (Portal.src (X := (f q171).hot (p q171)) ((f q171).way (p q171))).wire ((f q171).hot
         (p q171)).wire, num := q176, den := q179, le := q182 : HX.Obj H } ≍ { wire := Knobs.prod (Portal.src (X := (f q171).hot (p q171)) ((f q171).way (p q171))).wire ((f q171).hot
                                                                                 (p q171)).wire, num := q176, den := q179, le := le' : HX.Obj H }) (@HEq.refl _ _) q183 (@eq_of_heq _ q182 q183 q184) :); (@Eq.ndrec _ _ (fun (den' : H.Zone
     (Knobs.prod (Portal.src (X := (f q171).hot (p q171)) ((f q171).way (p q171))).wire ((f q171).hot (p q171)).wire)) => ∀ (le : q179 ≤ q176)
     (le' : den' ≤ q176), le ≍ le' → { wire := Knobs.prod (Portal.src (X := (f q171).hot (p q171)) ((f q171).way (p q171))).wire ((f q171).hot
                                         (p q171)).wire, num := q176, den := q179, le := le : HX.Obj H } ≍ { wire := Knobs.prod (Portal.src (X := (f q171).hot (p q171)) ((f q171).way (p q171))).wire ((f q171).hot
                                                                                                               (p q171)).wire, num := q176, den := den', le := le' : HX.Obj H }) q186 _ (@eq_of_heq _ q179 q180 q181) :) :); (@Eq.ndrec _ _ (fun
     (num' : H.Zone (Knobs.prod (Portal.src (X := (f q171).hot (p q171)) ((f q171).way (p q171))).wire ((f q171).hot (p q171)).wire)) => ∀ (den den' : H.Zone (Knobs.prod (Portal.src (X := (f q171).hot (p q171)) ((f q171).way (p q171))).wire
     ((f q171).hot (p q171)).wire)), den ≍ den' → ∀ (le : den ≤ q176)
     (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (Portal.src (X := (f q171).hot (p q171)) ((f q171).way (p q171))).wire ((f q171).hot
                                         (p q171)).wire, num := q176, den := den, le := le : HX.Obj H } ≍ { wire := Knobs.prod (Portal.src (X := (f q171).hot (p q171)) ((f q171).way (p q171))).wire ((f q171).hot
                                                                                                              (p q171)).wire, num := num', den := den', le := le' : HX.Obj H }) q188 _ (@eq_of_heq _ q176 q177 q178) :) :);
     have q191 := (@Obj.prod._proof_1 G κH H (((f q171).way (p q171)).src) ((f q171).hot (p q171)) :); have q192 := (@Obj.prod._proof_1 G κH H (((f q172).way (p q172)).src) ((f q172).hot (p q172)) :);
     (@Eq.ndrec κH.Wire (Knobs.prod ((f q171).way (p q171)).src.wire ((f q171).hot (p q171)).wire) (fun (wire' : κH.Wire) => ∀ (num : H.Zone (Knobs.prod (Portal.src (X := (f q171).hot (p q171)) ((f q171).way (p q171))).wire ((f q171).hot
        (p q171)).wire)) (num' : H.Zone wire'), num ≍ num' → ∀ (den : H.Zone (Knobs.prod (Portal.src (X := (f q171).hot (p q171)) ((f q171).way (p q171))).wire ((f q171).hot (p q171)).wire))
        (den' : H.Zone wire'), den ≍ den' → ∀ (le : den ≤ num) (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (Portal.src (X := (f q171).hot (p q171)) ((f q171).way (p q171))).wire ((f q171).hot
                                                                                                   (p q171)).wire, num := num, den := den, le := le : HX.Obj H } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj H }) q190
        (Knobs.prod ((f q172).way (p q172)).src.wire ((f q172).hot (p q172)).wire) (@eq_of_heq _ _ _ q173) (Zone.prod ((f q171).way (p q171)).src.num ((f q171).hot (p q171)).num) (Zone.prod ((f q172).way (p q172)).src.num ((f q172).hot
        (p q172)).num) q174 (Zone.prod ((f q171).way (p q171)).src.den ((f q171).hot (p q171)).den) (Zone.prod ((f q172).way (p q172)).src.den ((f q172).hot (p q172)).den) q175 q191 q192 (@RichMeta.Knot.proof _ _ q191 q192) :)
   have q206 := fun (q195 : NSA.Obj.El I) (q196 : NSA.Obj.El I) (q197 : ((f q195).way (p q195)).src.wire ≍ ((f q196).way (p q196)).src.wire) (q198 : ((f q195).hot (p q195)).wire ≍ ((f q196).hot (p q196)).wire) => have q204 := (fun
     (q199 : κH.Wire) (q200 : κH.Wire) (q201 : q199 = q200) => have q202 := (@HEq.refl κH.Wire (Knobs.prod ((f q195).way (p q195)).src.wire q199) :); (@Eq.ndrec _ q199 (fun a' => Knobs.prod ((f q195).way (p q195)).src.wire q199 ≍ Knobs.prod
     ((f q195).way (p q195)).src.wire a') q202 q200 q201 :) :); (@Eq.ndrec κH.Wire (((f q195).way (p q195)).src.wire) (fun a' => ∀ (a a'_1 : κH.Wire), a = a'_1 → Knobs.prod ((f q195).way (p q195)).src.wire a ≍ Knobs.prod a' a'_1) q204
                                                                   (((f q196).way (p q196)).src.wire) (eq_of_heq q197) (((f q195).hot (p q195)).wire) (((f q196).hot (p q196)).wire) (eq_of_heq q198) :)
   have q212 := fun (q207 : NSA.Obj.El I) (q208 : NSA.Obj.El I) (q209 : ((f q207).way (p q207)).src ≍ ((f q208).way (p q208)).src) => have q210 := (@HEq.refl κH.Wire (((f q207).way (p q207)).src.wire) :);
     (@Eq.ndrec (HX.Obj H) (((f q207).way (p q207)).src) (fun self' => ((f q207).way (p q207)).src.wire ≍ self'.wire) q210 (((f q208).way (p q208)).src) (eq_of_heq q209) :)
   have q213 := RichMeta.Knot.plug (OnKernel.all q212) (RichMeta.Knot.plug q125 q152)
   have q218 := fun (q214 : NSA.Obj.El I) (q215 : NSA.Obj.El I) (q216 : (f q214).hot (p q214) ≍ (f q215).hot (p q215)) => @Eq.ndrec (HX.Obj H) ((f q214).hot (p q214)) (fun self' => ((f q214).hot (p q214)).wire ≍ self'.wire)
     (@HEq.refl κH.Wire (((f q214).hot (p q214)).wire)) ((f q215).hot (p q215)) (eq_of_heq q216)
   have q219 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q206) q213) (RichMeta.Knot.plug (OnKernel.all q218) q26)
   have q242 := fun (q220 : NSA.Obj.El I) (q221 : NSA.Obj.El I) (q222 : ((f q220).way (p q220)).src.wire ≍ ((f q221).way (p q221)).src.wire) (q223 : ((f q220).hot (p q220)).wire ≍ ((f q221).hot (p q221)).wire) (q224 : ((f q220).way
     (p q220)).src.num ≍ ((f q221).way (p q221)).src.num) (q225 : ((f q220).hot (p q220)).num ≍ ((f q221).hot (p q221)).num) => have q240 := (fun (q226 : κH.Wire) (q227 : κH.Wire) (q228 : q226 = q227) => have q238 := (fun (q229 : H.Zone
     ((f q220).way (p q220)).src.wire) (q230 : H.Zone ((f q220).way (p q220)).src.wire) (q231 : q229 ≍ q230) => have q236 := (fun (q232 : H.Zone q226) (q233 : H.Zone q226) (q234 : q232 ≍ q233) => @Eq.ndrec (H.Zone q226) q232 (fun V' =>
     Zone.prod q229 q232 ≍ Zone.prod q229 V') (@HEq.refl _ _) q233 (eq_of_heq q234) :); (@Eq.ndrec _ _ (fun U' => ∀ (V V' : H.Zone q226), V ≍ V' → Zone.prod q229 V ≍ Zone.prod U' V') q236 _ (eq_of_heq q231) :) :); (@Eq.ndrec _ _ (fun B' =>
     ∀ (U U' : H.Zone ((f q220).way (p q220)).src.wire), U ≍ U' → ∀ (V : H.Zone q226) (V' : H.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q238 _ q228 :) :);
     (@Eq.ndrec κH.Wire (((f q220).way (p q220)).src.wire) (fun A' => ∀ (B B' : κH.Wire), B = B' → ∀ (U : H.Zone ((f q220).way (p q220)).src.wire) (U' : H.Zone A'), U ≍ U' → ∀ (V : H.Zone B)
        (V' : H.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q240 (((f q221).way (p q221)).src.wire) (eq_of_heq q222) (((f q220).hot (p q220)).wire) (((f q221).hot (p q221)).wire) (eq_of_heq q223) (((f q220).way (p q220)).src.num)
        (((f q221).way (p q221)).src.num) q224 (((f q220).hot (p q220)).num) (((f q221).hot (p q221)).num) q225 :)
   have q243 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q242) q213) (RichMeta.Knot.plug (OnKernel.all q218) q26)
   have q249 := fun (q244 : NSA.Obj.El I) (q245 : NSA.Obj.El I) (q246 : ((f q244).way (p q244)).src ≍ ((f q245).way (p q245)).src) => have q247 := (@HEq.refl (H.Zone ((f q244).way (p q244)).src.wire) (((f q244).way (p q244)).src.num) :);
     (@Eq.ndrec (HX.Obj H) (((f q244).way (p q244)).src) (fun self' => ((f q244).way (p q244)).src.num ≍ self'.num) q247 (((f q245).way (p q245)).src) (eq_of_heq q246) :)
   have q250 := RichMeta.Knot.plug (OnKernel.all q249) (RichMeta.Knot.plug q125 q152)
   have q256 := fun (q251 : NSA.Obj.El I) (q252 : NSA.Obj.El I) (q253 : (f q251).hot (p q251) ≍ (f q252).hot (p q252)) => have q254 := (@HEq.refl (H.Zone ((f q251).hot (p q251)).wire) (((f q251).hot (p q251)).num) :);
     (@Eq.ndrec (HX.Obj H) ((f q251).hot (p q251)) (fun self' => ((f q251).hot (p q251)).num ≍ self'.num) q254 ((f q252).hot (p q252)) (eq_of_heq q253) :)
   have q257 := RichMeta.Knot.plug (RichMeta.Knot.plug q243 q250) (RichMeta.Knot.plug (OnKernel.all q256) q26)
   have q258 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q194) q219) q257
   have q281 := fun (q259 : NSA.Obj.El I) (q260 : NSA.Obj.El I) (q261 : ((f q259).way (p q259)).src.wire ≍ ((f q260).way (p q260)).src.wire) (q262 : ((f q259).hot (p q259)).wire ≍ ((f q260).hot (p q260)).wire) (q263 : ((f q259).way
     (p q259)).src.den ≍ ((f q260).way (p q260)).src.den) (q264 : ((f q259).hot (p q259)).den ≍ ((f q260).hot (p q260)).den) => have q279 := (fun (q265 : κH.Wire) (q266 : κH.Wire) (q267 : q265 = q266) => have q277 := (fun (q268 : H.Zone
     ((f q259).way (p q259)).src.wire) (q269 : H.Zone ((f q259).way (p q259)).src.wire) (q270 : q268 ≍ q269) => have q275 := (fun (q271 : H.Zone q265) (q272 : H.Zone q265) (q273 : q271 ≍ q272) => @Eq.ndrec (H.Zone q265) q271 (fun V' =>
     Zone.prod q268 q271 ≍ Zone.prod q268 V') (@HEq.refl _ _) q272 (eq_of_heq q273) :); (@Eq.ndrec _ _ (fun U' => ∀ (V V' : H.Zone q265), V ≍ V' → Zone.prod q268 V ≍ Zone.prod U' V') q275 _ (eq_of_heq q270) :) :); (@Eq.ndrec _ _ (fun B' =>
     ∀ (U U' : H.Zone ((f q259).way (p q259)).src.wire), U ≍ U' → ∀ (V : H.Zone q265) (V' : H.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q277 _ q267 :) :);
     (@Eq.ndrec κH.Wire (((f q259).way (p q259)).src.wire) (fun A' => ∀ (B B' : κH.Wire), B = B' → ∀ (U : H.Zone ((f q259).way (p q259)).src.wire) (U' : H.Zone A'), U ≍ U' → ∀ (V : H.Zone B)
        (V' : H.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q279 (((f q260).way (p q260)).src.wire) (eq_of_heq q261) (((f q259).hot (p q259)).wire) (((f q260).hot (p q260)).wire) (eq_of_heq q262) (((f q259).way (p q259)).src.den)
        (((f q260).way (p q260)).src.den) q263 (((f q259).hot (p q259)).den) (((f q260).hot (p q260)).den) q264 :)
   have q282 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q281) q213) (RichMeta.Knot.plug (OnKernel.all q218) q26)
   have q288 := fun (q283 : NSA.Obj.El I) (q284 : NSA.Obj.El I) (q285 : ((f q283).way (p q283)).src ≍ ((f q284).way (p q284)).src) => have q286 := (@HEq.refl (H.Zone ((f q283).way (p q283)).src.wire) (((f q283).way (p q283)).src.den) :);
     (@Eq.ndrec (HX.Obj H) (((f q283).way (p q283)).src) (fun self' => ((f q283).way (p q283)).src.den ≍ self'.den) q286 (((f q284).way (p q284)).src) (eq_of_heq q285) :)
   have q289 := RichMeta.Knot.plug (OnKernel.all q288) (RichMeta.Knot.plug q125 q152)
   have q295 := fun (q290 : NSA.Obj.El I) (q291 : NSA.Obj.El I) (q292 : (f q290).hot (p q290) ≍ (f q291).hot (p q291)) => have q293 := (@HEq.refl (H.Zone ((f q290).hot (p q290)).wire) (((f q290).hot (p q290)).den) :);
     (@Eq.ndrec (HX.Obj H) ((f q290).hot (p q290)) (fun self' => ((f q290).hot (p q290)).den ≍ self'.den) q293 ((f q291).hot (p q291)) (eq_of_heq q292) :)
   have q296 := RichMeta.Knot.plug (RichMeta.Knot.plug q282 q289) (RichMeta.Knot.plug (OnKernel.all q295) q26)
   have q325 := @Obj.prod._proof_1 G κH H
   have q327 := fun (q297 : Probe) => have q324 := (fun (q298 : Probe) (q299 : NSA.Obj.El (Arr q298.obj q297.obj)) (q300 : NSA.Obj.El q298.obj → NSA.Obj.El I) (q301 : Plot q300) => have q302 := (@Knobs.Coherent.legal_prod _
     (@Sig.coherent G κH) q298 :); have q303 := (Plot.app (@legal_hot G κC C κH H qi1 t W q298) (Plot.app (Petit.legal hx q298) q301) :); have q304 := (Plot.app q303 (Plot.app (Petit.legal hy q298) q301) :); have q305 := (Plot.app q304
     (Plot.app (Petit.legal hf q298) q301) :); have q306 := (Plot.app q305 (Plot.app (Petit.legal hp q298) q301) :); have q307 := (Plot.app (Plot.app (@Portal.legal_src G κH H q298) q306) (@Plot.app q298 _ _ _ _ _ _ _ (Plot.app
     (Petit.legal hy q298) q301) _ (Plot.app (Petit.legal hp q298) q301)) :); have q308 := (Plot.app (@legal_way G κC C κH H qi1 t W q298) (Plot.app (Petit.legal hx q298) q301) :); have q309 := (Plot.app q308 (Plot.app
     (Petit.legal hy q298) q301) :); have q310 := (Plot.app q309 (Plot.app (Petit.legal hf q298) q301) :); have q311 := (Plot.app q310 (Plot.app (Petit.legal hp q298) q301) :); have q312 := (Plot.app (@legal_wire G κH H q298)
     (Plot.app q307 q311) :); have q313 := (Plot.app (Plot.app q302 q312) (@Plot.app q298 _ _ _ _ _ _ _ (@legal_wire G κH H q298) _ q306) :); have q314 := (Plot.app (Plot.app (@Zone.legal_prod G κH H q298) q312)
     (@Plot.app q298 _ _ _ _ _ _ _ (@legal_wire G κH H q298) _ q306) :); have q315 := (Plot.app (@legal_num G κH H q298) (Plot.app q307 q311) :); have q316 := (Plot.app (Plot.app q314 q315) (@Plot.app q298 _ _ _ _ _ _ _
     (@legal_num G κH H q298) _ q306) :); have q317 := (Plot.app (Plot.app (@Obj.legal_mk G κH H q298) q313) q316 :); have q318 := (Plot.app (@legal_den G κH H q298) (Plot.app q307 q311) :); have q319 := (Plot.app (Plot.app q314 q318)
     (@Plot.app q298 _ _ _ _ _ _ _ (@legal_den G κH H q298) _ q306) :); have q322 := (fun (q320 : NSA.Obj.El q298.obj) => @Obj.prod._proof_1 G κH H (((f (q300 q320)).way (p (q300 q320))).src) ((f (q300 q320)).hot (p (q300 q320))) :);
     (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q317 q319) q322 (@plot_proof q298 _ q322) :) :);
     (@plot_fun q297 (fun i => NSA.Obj.El I) (fun i x => HX.Obj H) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κH H) (@zoneSpace G κH H))) (fun i => instLawElInternalSpaceDyn I)
        (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => { wire := Knobs.prod ((f i_1).way (p i_1)).src.wire ((f i_1).hot (p i_1)).wire, num := Zone.prod ((f i_1).way (p i_1)).src.num ((f i_1).hot
                                                                            (p i_1)).num, den := Zone.prod ((f i_1).way (p i_1)).src.den ((f i_1).hot (p i_1)).den, le := q325 ((f i_1).way (p i_1)).src ((f i_1).hot (p i_1)) }) q324 :)
   have q328 := Petit.of_knotted (RichMeta.Knot.plug q258 q296) q327
   have q346 := fun (q329 : NSA.Obj.El I) (q330 : NSA.Obj.El I) (q331 : ((f q329).way (p q329)).src ≍ ((f q330).way (p q330)).src) (q332 : (f q329).hot (p q329) ≍ (f q330).hot (p q330)) (q333 : ((f q329).way (p q329)).i ≍ ((f q330).way
     (p q330)).i) => have q344 := (fun (q334 : HX.Obj H) (q335 : HX.Obj H) (q336 : q334 = q335) => have q342 := (fun (q337 : Hom ((f q329).way (p q329)).src q334) (q338 : Hom ((f q329).way (p q329)).src q334) (q339 : q337 ≍ q338) =>
     have q340 := (@HEq.refl (Obj.Sub (Obj.prod ((f q329).way (p q329)).src q334)) q337.graph :); (@Eq.ndrec (Hom ((f q329).way (p q329)).src q334) q337 (fun self' => q337.graph ≍ self'.graph) q340 q338 (eq_of_heq q339) :) :);
     (@Eq.ndrec _ _ (fun Y' => ∀ (self : Hom ((f q329).way (p q329)).src q334) (self' : Hom ((f q329).way (p q329)).src Y'), self ≍ self' → self.graph ≍ self'.graph) q342 _ q336 :) :);
     (@Eq.ndrec (HX.Obj H) (((f q329).way (p q329)).src) (fun X' => ∀ (Y Y' : HX.Obj H), Y = Y' → ∀ (self : Hom ((f q329).way (p q329)).src Y) (self' : Hom X' Y'), self ≍ self' → self.graph ≍ self'.graph) q344 (((f q330).way (p q330)).src)
        (eq_of_heq q331) ((f q329).hot (p q329)) ((f q330).hot (p q330)) (eq_of_heq q332) (((f q329).way (p q329)).i) (((f q330).way (p q330)).i) q333 :)
   have q347 := RichMeta.Knot.plug (OnKernel.all q346) (RichMeta.Knot.plug q125 q152)
   have q365 := fun (q348 : NSA.Obj.El I) (q349 : NSA.Obj.El I) (q350 : (f q348).hot (p q348) ≍ (f q349).hot (p q349)) (q351 : y q348 (p q348) ≍ y q349 (p q349)) (q352 : (f q348).way (p q348) ≍ (f q349).way (p q349)) => have q363 := (fun
     (q353 : HX.Obj H) (q354 : HX.Obj H) (q355 : q353 = q354) => have q361 := (fun (q356 : Portal ((f q348).hot (p q348)) q353) (q357 : Portal ((f q348).hot (p q348)) q353) (q358 : q356 ≍ q357) => have q359 := (@HEq.refl (Hom q356.src
     ((f q348).hot (p q348))) q356.i :); (@Eq.ndrec (Portal ((f q348).hot (p q348)) q353) q356 (fun self' => q356.i ≍ self'.i) q359 q357 (eq_of_heq q358) :) :); (@Eq.ndrec _ _ (fun X'' => ∀ (self : Portal ((f q348).hot (p q348)) q353)
     (self' : Portal ((f q348).hot (p q348)) X''), self ≍ self' → self.i ≍ self'.i) q361 _ q355 :) :);
     (@Eq.ndrec (HX.Obj H) ((f q348).hot (p q348)) (fun X' => ∀ (X'_1 X'' : HX.Obj H), X'_1 = X'' → ∀ (self : Portal ((f q348).hot (p q348)) X'_1) (self' : Portal X' X''), self ≍ self' → self.i ≍ self'.i) q363 ((f q349).hot (p q349))
        (eq_of_heq q350) (y q348 (p q348)) (y q349 (p q349)) (eq_of_heq q351) ((f q348).way (p q348)) ((f q349).way (p q349)) q352 :)
   have q366 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q365) q26) (RichMeta.Knot.plug q124 (Petit.knotted hp))
   have q367 := RichMeta.Knot.plug (RichMeta.Knot.plug q347 q26) (RichMeta.Knot.plug q366 q152)
   have q387 := fun (q368 : Probe) => have q385 := (fun (q369 : Probe) (q370 : NSA.Obj.El (Arr q369.obj q368.obj)) (q371 : NSA.Obj.El q369.obj → NSA.Obj.El I) (q372 : Plot q371) => have q373 := (Plot.app
     (@legal_hot G κC C κH H qi1 t W q369) (Plot.app (Petit.legal hx q369) q372) :); have q374 := (Plot.app q373 (Plot.app (Petit.legal hy q369) q372) :); have q375 := (Plot.app q374 (Plot.app (Petit.legal hf q369) q372) :);
     have q376 := (Plot.app q375 (Plot.app (Petit.legal hp q369) q372) :); have q377 := (Plot.app (Plot.app (@Portal.legal_src G κH H q369) q376) (@Plot.app q369 _ _ _ _ _ _ _ (Plot.app (Petit.legal hy q369) q372) _ (Plot.app
     (Petit.legal hp q369) q372)) :); have q378 := (Plot.app (@legal_way G κC C κH H qi1 t W q369) (Plot.app (Petit.legal hx q369) q372) :); have q379 := (Plot.app q378 (Plot.app (Petit.legal hy q369) q372) :); have q380 := (Plot.app q379
     (Plot.app (Petit.legal hf q369) q372) :); have q381 := (Plot.app q380 (Plot.app (Petit.legal hp q369) q372) :); have q382 := (Plot.app (@Hom.legal_graph G κH H q369) (Plot.app q377 q381) :); have q383 := (Plot.app (Plot.app
     (@Portal.legal_i G κH H q369) q376) (@Plot.app q369 _ _ _ _ _ _ _ (Plot.app (Petit.legal hy q369) q372) _ (Plot.app (Petit.legal hp q369) q372)) :); (Plot.app (Plot.app q382 q376) (Plot.app q383 q381) :) :);
     (@plot_fun q368 (fun i => NSA.Obj.El I) (fun i x_1 => Obj.Sub (Obj.prod ((f x_1).way (p x_1)).src ((f x_1).hot (p x_1)))) (internalSpace Dyn) H.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x_1 => Sub.instLawZoneSpace)
        (fun i i_1 => ((f i_1).way (p i_1)).i.graph) q385 :)
   have q388 := @Sub.rich_petit _ _ _ this _ _ _ q328 (Petit.of_knotted q367 q387)
   have q389 := @Hom.rich_range _ _ _ this _ _ _ q170 (Petit.of_knotted q26 q36) _ q388
   have q390 := @Sub.rich_inf _ _ _ this _ _ _ _ (rich_red hx q66 q96 hp hu) q389
   have q391 := @Sub.twoway_dim _ _ _ this _ _ (fun i => Portal.cross ((f i).way (p i)) (red (f i).root (p i) (U i))) (Petit.of_knotted q26 q36) q390
   have q392 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q393 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q394 := RichRules.mul_twoway_left (@Global.const G I (3 * Scale.res G t.bar / 2)) (@Sub.twoway_dim _ _ _ qi2 _ _ _ hx hu)
   exact TwoWay.sub q391 q394)

theorem twoway_gain (hx : Petit x) (hy : Petit y)
    (hf : Petit f) (hu : Richly U) :
    TwoWay (fun i => (f i).gain (U i)) := by
  unfold gain Scale.sumOn
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Scale.instModMassCountOfLight _ _ _ (@Roof.pays_light G t)
   have q4 := @Scale.Small.testable _ _ (@Scale.light_small _ _ _ (@Roof.pays_small G t))
   have q5 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q4
   have q14 := fun (q6 : Probe) => have q12 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q6.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El I) (q10 : Plot q9) => @legal_auto _ _ _ (NSA.instAllLegalEl
     (GermKit.U.standard Type)) hPrimes q7 :); (@plot_fun q6 (fun i => NSA.Obj.El I) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn
                                                  (GermKit.U.standard Type)) (fun i i_1 => hPrimes) q12 :)
   have q15 := Petit.of_knotted (@Knotted.const I Obj hPrimes) q14
   have q16 := @Knotted.const I (NSA.Obj.El (HMeasure hPrimes)) (HMeasure.count t.pays)
   have q25 := fun (q17 : Probe) => have q23 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q17.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El I) (q21 : Plot q20) => @legal_auto _ _ _ (NSA.instAllLegalEl (HMeasure hPrimes))
     (HMeasure.count t.pays) q18 :); (@plot_fun q17 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El (HMeasure hPrimes)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn
                                        (HMeasure hPrimes)) (fun i i_1 => HMeasure.count t.pays) q23 :)
   have q32 := fun (q26 : Obj) (q27 : NSA.Obj.El q26 → NSA.Obj.El I) (q28 : IsInternal q27) (q29 : NSA.Obj.El q26 → NSA.Obj.El hPrimes) (q30 : Petit q29) => twoway_gainAt (@Petit.pull I _ _ _ x hx q26 q27 q28)
     (@Petit.pull I _ _ _ y hy q26 q27 q28) (Petit.pull hf _ q28) q30 (Richly.pull hu _ q28)
   exact @Mask.reval_twoway _ _ _ _ (fun (q1 : NSA.Obj.El I) => q2) (fun (q3 : NSA.Obj.El I) => q5) (fun i => gainAt (f i) (U i)) q15 (Petit.of_knotted q16 q25) q32)

end Cover

set_option maxHeartbeats 4000000 in
/-- Modification from depth 2B to B. Each new bundle locally
chooses middle lattices. -/
def modified (W : Curve C H t.double) : Curve C H t where
  Bundle := Cover W
  space := Cover.space W
  mark' := Cover.mark'
  red' := Cover.red'
  prod' := Cover.prod
  Arrow' a b f f' := ∃ g, a.root.Arrow b.root f g ∧ a.Passes b g f'
  legal_hot' := Cover.legal_out
  legal_mark' := Cover.legal_mark'
  legal_red' := Cover.legal_red'
  legal_prod' := Cover.legal_prod
  fertile := W.fertile
  warm := W.warm
  reward_mark' := by unfold Cover.mark'; (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1 _
                                          have q71 := fun {q1 : Obj} {q2 : NSA.Obj.El q1 → HX.Obj C} {q3 : NSA.Obj.El q1 → HPrime → HX.Obj H} {q4 : (i : NSA.Obj.El q1) → Cover W (q2 i)
                                                                                                                                                 (q3 i)} {q5 : (i : NSA.Obj.El q1) → Obj.Sub (q2 i)} (q6 : Petit q2) (q7 : Petit q3)
                                            (q8 : Petit q4) (q9 : Richly q5) => have q26 := (fun (q10 : NSA.Obj.El q1) (q11 : NSA.Obj.El q1) (q12 : q2 q10 ≍ q2 q11) (q13 : q3 q10 ≍ q3 q11) (q14 : q4 q10 ≍ q4 q11) => have q24 := (fun
                                            (q15 : HPrime → HX.Obj H) (q16 : HPrime → HX.Obj H) (q17 : q15 = q16) => have q22 := (fun (q18 : Cover W (q2 q10) q15) (q19 : Cover W (q2 q10) q15) (q20 : q18 ≍ q19) => @Eq.ndrec (Cover W
                                            (q2 q10) q15) q18 (fun self' => q18.hot ≍ self'.hot) (@HEq.refl (HPrime → HX.Obj H) q18.hot) q19 (eq_of_heq q20) :); (@Eq.ndrec _ _ (fun X'' => ∀ (self : Cover W (q2 q10) q15) (self' : Cover W
                                            (q2 q10) X''), self ≍ self' → self.hot ≍ self'.hot) q22 _ q17 :) :); (@Eq.ndrec (HX.Obj C) (q2 q10) (fun X' => ∀ (X'_1 X'' : HPrime → HX.Obj H), X'_1 = X'' → ∀ (self : Cover W (q2 q10) X'_1)
                                            (self' : Cover W X' X''), self ≍ self' → self.hot ≍ self'.hot) q24 (q2 q11) (eq_of_heq q12) (q3 q10) (q3 q11) (eq_of_heq q13) (q4 q10) (q4 q11) q14 :) :); have q27 := (RichMeta.Knot.plug
                                            (OnKernel.all q26) (@Petit.knotted q1 _ _ _ q2 q6) :); have q28 := (RichMeta.Knot.plug q27 (@Petit.knotted q1 _ _ _ q3 q7) :); have q38 := (fun (q29 : Probe) => have q36 := (fun (q30 : Probe)
                                            (q31 : NSA.Obj.El (Arr q30.obj q29.obj)) (q32 : NSA.Obj.El q30.obj → NSA.Obj.El q1) (q33 : Plot q32) => have q34 := (Plot.app (@Cover.legal_hot G κC C κH H qi1 t W q30) (Plot.app
                                            (Petit.legal q6 q30) q33) :); (Plot.app (Plot.app q34 (Plot.app (Petit.legal q7 q30) q33)) (Plot.app (Petit.legal q8 q30) q33) :) :); (@plot_fun q29 (fun i => NSA.Obj.El q1) (fun i x =>
                                            HPrime → HX.Obj H) (internalSpace Dyn) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κH H) (@zoneSpace G κH H))))
                                            (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawForallHom) (fun i i_1 => (q4 i_1).hot) q36 :) :); have q39 := (Petit.of_knotted (RichMeta.Knot.plug q28 (Petit.knotted q8)) q38 :);
                                            have q56 := (fun (q40 : NSA.Obj.El q1) (q41 : NSA.Obj.El q1) (q42 : q2 q40 ≍ q2 q41) (q43 : q3 q40 ≍ q3 q41) (q44 : q4 q40 ≍ q4 q41) => have q54 := (fun (q45 : HPrime → HX.Obj H)
                                            (q46 : HPrime → HX.Obj H) (q47 : q45 = q46) => have q52 := (fun (q48 : Cover W (q2 q40) q45) (q49 : Cover W (q2 q40) q45) (q50 : q48 ≍ q49) => @Eq.ndrec (Cover W (q2 q40) q45) q48 (fun self' =>
                                            q48.root ≍ self'.root) (@HEq.refl (W.Bundle (q2 q40) q48.hot) q48.root) q49 (eq_of_heq q50) :); (@Eq.ndrec _ _ (fun X'' => ∀ (self : Cover W (q2 q40) q45) (self' : Cover W
                                            (q2 q40) X''), self ≍ self' → self.root ≍ self'.root) q52 _ q47 :) :); (@Eq.ndrec (HX.Obj C) (q2 q40) (fun X' => ∀ (X'_1 X'' : HPrime → HX.Obj H), X'_1 = X'' → ∀ (self : Cover W (q2 q40) X'_1)
                                            (self' : Cover W X' X''), self ≍ self' → self.root ≍ self'.root) q54 (q2 q41) (eq_of_heq q42) (q3 q40) (q3 q41) (eq_of_heq q43) (q4 q40) (q4 q41) q44 :) :); have q57 := (RichMeta.Knot.plug
                                            (OnKernel.all q56) (@Petit.knotted q1 _ _ _ q2 q6) :); have q58 := (RichMeta.Knot.plug q57 (@Petit.knotted q1 _ _ _ q3 q7) :); have q68 := (fun (q59 : Probe) => have q66 := (fun (q60 : Probe)
                                            (q61 : NSA.Obj.El (Arr q60.obj q59.obj)) (q62 : NSA.Obj.El q60.obj → NSA.Obj.El q1) (q63 : Plot q62) => have q64 := (Plot.app (@Cover.legal_root G κC C κH H qi1 t W q60) (Plot.app
                                            (Petit.legal q6 q60) q63) :); (Plot.app (Plot.app q64 (Plot.app (Petit.legal q7 q60) q63)) (Plot.app (Petit.legal q8 q60) q63) :) :); (@plot_fun q59 (fun i => NSA.Obj.El q1) (fun i x => W.Bundle
                                            (q2 x) (q4 x).hot) (internalSpace Dyn) W.space (fun i => instLawElInternalSpaceDyn q1) (fun i x => W.law (q2 x) (q4 x).hot) (fun i i_1 => (q4 i_1).root) q66 :) :); have q69 := (Petit.of_knotted
                                            (RichMeta.Knot.plug q58 (Petit.knotted q8)) q68 :); (Reward.add (reward_mark q6 q39 q69 q9) (TwoWay.reward (Cover.twoway_gain q6 q7 q8 q9)) :)
                                          exact @q71)
  rich_red' := by
    have := W.warm
    unfold Cover.red'
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     have q62 := fun (q59 : HPrime) (q60 : HPrime) (q61 : q59 ≍ q60) => @HEq.refl (Type 1) (HX.Obj H)
     have q351 := @prod._proof_1 G κH H
     have q616 := fun {q1 : Obj} {q2 : NSA.Obj.El q1 → HX.Obj C} {q3 : NSA.Obj.El q1 → HPrime → HX.Obj H} {q4 : (i : NSA.Obj.El q1) → Cover W (q2 i)
                                                                                                             (q3 i)} {q5 : NSA.Obj.El q1 → HPrime} {q6 : (i : NSA.Obj.El q1) → Obj.Sub (q2 i)} (q7 : Petit q2) (q8 : Petit q3) (q9 : Petit q4)
       (q10 : Petit q5) (q11 : Richly q6) => have q28 := (fun (q12 : NSA.Obj.El q1) (q13 : NSA.Obj.El q1) (q14 : (q4 q12).hot (q5 q12) ≍ (q4 q13).hot (q5 q13)) (q15 : q3 q12 (q5 q12) ≍ q3 q13 (q5 q13)) (q16 : (q4 q12).way
       (q5 q12) ≍ (q4 q13).way (q5 q13)) => have q26 := (fun (q17 : HX.Obj H) (q18 : HX.Obj H) (q19 : q17 = q18) => have q24 := (fun (q20 : Portal ((q4 q12).hot (q5 q12)) q17) (q21 : Portal ((q4 q12).hot (q5 q12)) q17) (q22 : q20 ≍ q21) =>
       @Eq.ndrec (Portal ((q4 q12).hot (q5 q12)) q17) q20 (fun self' => q20.src ≍ self'.src) (@HEq.refl (HX.Obj H) q20.src) q21 (eq_of_heq q22) :); (@Eq.ndrec _ _ (fun X'' => ∀ (self : Portal ((q4 q12).hot (q5 q12)) q17) (self' : Portal
       ((q4 q12).hot (q5 q12)) X''), self ≍ self' → self.src ≍ self'.src) q24 _ q19 :) :); (@Eq.ndrec (HX.Obj H) ((q4 q12).hot (q5 q12)) (fun X' => ∀ (X'_1 X'' : HX.Obj H), X'_1 = X'' → ∀ (self : Portal ((q4 q12).hot (q5 q12)) X'_1)
       (self' : Portal X' X''), self ≍ self' → self.src ≍ self'.src) q26 ((q4 q13).hot (q5 q13)) (eq_of_heq q14) (q3 q12 (q5 q12)) (q3 q13 (q5 q13)) (eq_of_heq q15) ((q4 q12).way (q5 q12)) ((q4 q13).way (q5 q13)) q16 :) :); have q51 := (fun
       (q29 : NSA.Obj.El q1) (q30 : NSA.Obj.El q1) (q31 : q2 q29 ≍ q2 q30) (q32 : q3 q29 ≍ q3 q30) (q33 : q4 q29 ≍ q4 q30) (q34 : q5 q29 ≍ q5 q30) => have q49 := (fun (q35 : HPrime → HX.Obj H) (q36 : HPrime → HX.Obj H) (q37 : q35 = q36) =>
       have q47 := (fun (q38 : Cover W (q2 q29) q35) (q39 : Cover W (q2 q29) q35) (q40 : q38 ≍ q39) => have q45 := (fun (q41 : HPrime) (q42 : HPrime) (q43 : q41 = q42) => @Eq.ndrec HPrime q41 (fun a' => q38.hot q41 ≍ q38.hot a') (@HEq.refl
       (HX.Obj H) (q38.hot q41)) q42 q43 :); (@Eq.ndrec _ _ (fun self' => ∀ (a a' : HPrime), a = a' → q38.hot a ≍ self'.hot a') q45 _ (eq_of_heq q40) :) :); (@Eq.ndrec _ _ (fun X'' => ∀ (self : Cover W (q2 q29) q35) (self' : Cover W
       (q2 q29) X''), self ≍ self' → ∀ (a a' : HPrime), a = a' → self.hot a ≍ self'.hot a') q47 _ q37 :) :); (@Eq.ndrec (HX.Obj C) (q2 q29) (fun X' => ∀ (X'_1 X'' : HPrime → HX.Obj H), X'_1 = X'' → ∀ (self : Cover W (q2 q29) X'_1)
       (self' : Cover W X' X''), self ≍ self' → ∀ (a a' : HPrime), a = a' → self.hot a ≍ self'.hot a') q49 (q2 q30) (eq_of_heq q31) (q3 q29) (q3 q30) (eq_of_heq q32) (q4 q29) (q4 q30) q33 (q5 q29) (q5 q30) (eq_of_heq q34) :) :);
       have q52 := (RichMeta.Knot.plug (OnKernel.all q51) (@Petit.knotted q1 _ _ _ q2 q7) :); have q53 := (RichMeta.Knot.plug q52 (@Petit.knotted q1 _ _ _ q3 q8) :); have q54 := (RichMeta.Knot.plug (RichMeta.Knot.plug q53
       (Petit.knotted q9)) (Petit.knotted q10) :); have q64 := (fun (q55 : NSA.Obj.El q1) (q56 : NSA.Obj.El q1) (q57 : q3 q55 ≍ q3 q56) (q58 : q5 q55 ≍ q5 q56) => RichMeta.Knot.applyEq _ _ _ _ _ _ _ _ q57 q58 q62 :);
       have q65 := (RichMeta.Knot.plug (OnKernel.all q64) (@Petit.knotted q1 _ _ _ q3 q8) :); have q66 := (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q28) q54) (RichMeta.Knot.plug q65 (Petit.knotted q10)) :); have q90 := (fun
       (q67 : NSA.Obj.El q1) (q68 : NSA.Obj.El q1) (q69 : q2 q67 ≍ q2 q68) (q70 : q3 q67 ≍ q3 q68) (q71 : q4 q67 ≍ q4 q68) (q72 : q5 q67 ≍ q5 q68) => have q88 := (fun (q73 : HPrime → HX.Obj H) (q74 : HPrime → HX.Obj H) (q75 : q73 = q74) =>
       have q86 := (fun (q76 : Cover W (q2 q67) q73) (q77 : Cover W (q2 q67) q73) (q78 : q76 ≍ q77) => have q84 := (fun (q79 : HPrime) (q80 : HPrime) (q81 : q79 = q80) => have q82 := (@HEq.refl (Portal (q76.hot q79) (q73 q79))
       (q76.way q79) :); (@Eq.ndrec HPrime q79 (fun p' => q76.way q79 ≍ q76.way p') q82 q80 q81 :) :); (@Eq.ndrec _ _ (fun self' => ∀ (p p' : HPrime), p = p' → q76.way p ≍ self'.way p') q84 _ (eq_of_heq q78) :) :); (@Eq.ndrec _ _
       (fun X'' => ∀ (self : Cover W (q2 q67) q73) (self' : Cover W (q2 q67) X''), self ≍ self' → ∀ (p p' : HPrime), p = p' → self.way p ≍ self'.way p') q86 _ q75 :) :); (@Eq.ndrec (HX.Obj C) (q2 q67) (fun X' =>
       ∀ (X'_1 X'' : HPrime → HX.Obj H), X'_1 = X'' → ∀ (self : Cover W (q2 q67) X'_1) (self' : Cover W X' X''), self ≍ self' → ∀ (p p' : HPrime), p = p' → self.way p ≍ self'.way p') q88 (q2 q68) (eq_of_heq q69) (q3 q67) (q3 q68)
       (eq_of_heq q70) (q4 q67) (q4 q68) q71 (q5 q67) (q5 q68) (eq_of_heq q72) :) :); have q91 := (RichMeta.Knot.plug (OnKernel.all q90) (@Petit.knotted q1 _ _ _ q2 q7) :); have q92 := (RichMeta.Knot.plug q91
       (@Petit.knotted q1 _ _ _ q3 q8) :); have q93 := (RichMeta.Knot.plug (RichMeta.Knot.plug q92 (Petit.knotted q9)) (Petit.knotted q10) :); have q109 := (fun (q94 : Probe) => have q107 := (fun (q95 : Probe) (q96 : NSA.Obj.El
       (Arr q95.obj q94.obj)) (q97 : NSA.Obj.El q95.obj → NSA.Obj.El q1) (q98 : Plot q97) => have q99 := (Plot.app (@Cover.legal_hot G κC C κH H qi1 t W q95) (Plot.app (Petit.legal q7 q95) q98) :); have q100 := (Plot.app (Plot.app q99
       (Plot.app (Petit.legal q8 q95) q98)) (Plot.app (Petit.legal q9 q95) q98) :); have q101 := (Plot.app q100 (Plot.app (Petit.legal q10 q95) q98) :); have q102 := (Plot.app (Plot.app (@Portal.legal_src G κH H q95) q101)
       (@Plot.app q95 _ _ _ _ _ _ _ (Plot.app (Petit.legal q8 q95) q98) _ (Plot.app (Petit.legal q10 q95) q98)) :); have q103 := (Plot.app (@Cover.legal_way G κC C κH H qi1 t W q95) (Plot.app (Petit.legal q7 q95) q98) :);
       have q104 := (Plot.app q103 (Plot.app (Petit.legal q8 q95) q98) :); have q105 := (Plot.app q104 (Plot.app (Petit.legal q9 q95) q98) :); have q106 := (Plot.app q105 (Plot.app (Petit.legal q10 q95) q98) :); (Plot.app q102 q106 :) :);
       (@plot_fun q94 (fun i => NSA.Obj.El q1) (fun i x => HX.Obj H) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κH H) (@zoneSpace G κH H))) (fun i => instLawElInternalSpaceDyn q1)
       (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => ((q4 i_1).way (q5 i_1)).src) q107 :) :); have q110 := (Petit.of_knotted (RichMeta.Knot.plug q66 q93) q109 :); have q119 := (fun (q111 : Probe) => have q117 := (fun
       (q112 : Probe) (q113 : NSA.Obj.El (Arr q112.obj q111.obj)) (q114 : NSA.Obj.El q112.obj → NSA.Obj.El q1) (q115 : Plot q114) => Plot.app (Plot.app (Petit.legal q8 q112) q115) (Plot.app (Petit.legal q10 q112) q115) :); (@plot_fun q111
       (fun i => NSA.Obj.El q1) (fun i x => HX.Obj H) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κH H) (@zoneSpace G κH H))) (fun i => instLawElInternalSpaceDyn q1) (fun i x =>
       instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => q3 i_1 (q5 i_1)) q117 :) :); have q120 := (Petit.of_knotted (RichMeta.Knot.plug q65 (Petit.knotted q10)) q119 :); have q132 := (fun (q121 : Probe) => have q130 := (fun
       (q122 : Probe) (q123 : NSA.Obj.El (Arr q122.obj q121.obj)) (q124 : NSA.Obj.El q122.obj → NSA.Obj.El q1) (q125 : Plot q124) => have q126 := (Plot.app (@Cover.legal_hot G κC C κH H qi1 t W q122) (Plot.app
       (Petit.legal q7 q122) q125) :); have q127 := (Plot.app q126 (Plot.app (Petit.legal q8 q122) q125) :); have q128 := (Plot.app q127 (Plot.app (Petit.legal q9 q122) q125) :); (Plot.app q128 (Plot.app (Petit.legal q10 q122) q125) :) :);
       (@plot_fun q121 (fun i => NSA.Obj.El q1) (fun i x => HX.Obj H) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κH H) (@zoneSpace G κH H))) (fun i => instLawElInternalSpaceDyn q1)
       (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => (q4 i_1).hot (q5 i_1)) q130 :) :); have q149 := (fun (q133 : NSA.Obj.El q1) (q134 : NSA.Obj.El q1) (q135 : q2 q133 ≍ q2 q134) (q136 : q3 q133 ≍ q3 q134)
       (q137 : q4 q133 ≍ q4 q134) => have q147 := (fun (q138 : HPrime → HX.Obj H) (q139 : HPrime → HX.Obj H) (q140 : q138 = q139) => have q145 := (fun (q141 : Cover W (q2 q133) q138) (q142 : Cover W (q2 q133) q138) (q143 : q141 ≍ q142) =>
       @Eq.ndrec (Cover W (q2 q133) q138) q141 (fun self' => q141.hot ≍ self'.hot) (@HEq.refl (HPrime → HX.Obj H) q141.hot) q142 (eq_of_heq q143) :); (@Eq.ndrec _ _ (fun X'' => ∀ (self : Cover W (q2 q133) q138) (self' : Cover W
       (q2 q133) X''), self ≍ self' → self.hot ≍ self'.hot) q145 _ q140 :) :); (@Eq.ndrec (HX.Obj C) (q2 q133) (fun X' => ∀ (X'_1 X'' : HPrime → HX.Obj H), X'_1 = X'' → ∀ (self : Cover W (q2 q133) X'_1)
       (self' : Cover W X' X''), self ≍ self' → self.hot ≍ self'.hot) q147 (q2 q134) (eq_of_heq q135) (q3 q133) (q3 q134) (eq_of_heq q136) (q4 q133) (q4 q134) q137 :) :); have q150 := (RichMeta.Knot.plug (OnKernel.all q149)
       (@Petit.knotted q1 _ _ _ q2 q7) :); have q151 := (RichMeta.Knot.plug q150 (@Petit.knotted q1 _ _ _ q3 q8) :); have q162 := (fun (q152 : Probe) => have q160 := (fun (q153 : Probe) (q154 : NSA.Obj.El (Arr q153.obj q152.obj))
       (q155 : NSA.Obj.El q153.obj → NSA.Obj.El q1) (q156 : Plot q155) => have q157 := (Plot.app (@Cover.legal_hot G κC C κH H qi1 t W q153) (Plot.app (Petit.legal q7 q153) q156) :); have q158 := (Plot.app q157 (Plot.app
       (Petit.legal q8 q153) q156) :); (Plot.app q158 (Plot.app (Petit.legal q9 q153) q156) :) :); (@plot_fun q152 (fun i => NSA.Obj.El q1) (fun i x => HPrime → HX.Obj H) (internalSpace Dyn) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0})
       (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κH H) (@zoneSpace G κH H)))) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawForallHom) (fun i i_1 => (q4 i_1).hot) q160 :) :);
       have q163 := (Petit.of_knotted (RichMeta.Knot.plug q151 (Petit.knotted q9)) q162 :); have q181 := (fun (q164 : NSA.Obj.El q1) (q165 : NSA.Obj.El q1) (q166 : q2 q164 ≍ q2 q165) (q167 : q3 q164 ≍ q3 q165) (q168 : q4 q164 ≍ q4 q165) =>
       have q179 := (fun (q169 : HPrime → HX.Obj H) (q170 : HPrime → HX.Obj H) (q171 : q169 = q170) => have q177 := (fun (q172 : Cover W (q2 q164) q169) (q173 : Cover W (q2 q164) q169) (q174 : q172 ≍ q173) => have q175 := (@HEq.refl
       (W.Bundle (q2 q164) q172.hot) q172.root :); (@Eq.ndrec (Cover W (q2 q164) q169) q172 (fun self' => q172.root ≍ self'.root) q175 q173 (eq_of_heq q174) :) :); (@Eq.ndrec _ _ (fun X'' => ∀ (self : Cover W (q2 q164) q169)
       (self' : Cover W (q2 q164) X''), self ≍ self' → self.root ≍ self'.root) q177 _ q171 :) :); (@Eq.ndrec (HX.Obj C) (q2 q164) (fun X' => ∀ (X'_1 X'' : HPrime → HX.Obj H), X'_1 = X'' → ∀ (self : Cover W (q2 q164) X'_1)
       (self' : Cover W X' X''), self ≍ self' → self.root ≍ self'.root) q179 (q2 q165) (eq_of_heq q166) (q3 q164) (q3 q165) (eq_of_heq q167) (q4 q164) (q4 q165) q168 :) :); have q182 := (RichMeta.Knot.plug (OnKernel.all q181)
       (@Petit.knotted q1 _ _ _ q2 q7) :); have q183 := (RichMeta.Knot.plug q182 (@Petit.knotted q1 _ _ _ q3 q8) :); have q194 := (fun (q184 : Probe) => have q192 := (fun (q185 : Probe) (q186 : NSA.Obj.El (Arr q185.obj q184.obj))
       (q187 : NSA.Obj.El q185.obj → NSA.Obj.El q1) (q188 : Plot q187) => have q189 := (Plot.app (@Cover.legal_root G κC C κH H qi1 t W q185) (Plot.app (Petit.legal q7 q185) q188) :); have q190 := (Plot.app q189 (Plot.app
       (Petit.legal q8 q185) q188) :); (Plot.app q190 (Plot.app (Petit.legal q9 q185) q188) :) :); (@plot_fun q184 (fun i => NSA.Obj.El q1) (fun i x => W.Bundle (q2 x) (q4 x).hot) (internalSpace Dyn) W.space (fun i =>
       instLawElInternalSpaceDyn q1) (fun i x => W.law (q2 x) (q4 x).hot) (fun i i_1 => (q4 i_1).root) q192 :) :); have q195 := (Petit.of_knotted (RichMeta.Knot.plug q183 (Petit.knotted q9)) q194 :); have q219 := (fun (q196 : NSA.Obj.El q1)
       (q197 : NSA.Obj.El q1) (q198 : Knobs.prod ((q4 q196).way (q5 q196)).src.wire ((q4 q196).hot (q5 q196)).wire ≍ Knobs.prod ((q4 q197).way (q5 q197)).src.wire ((q4 q197).hot (q5 q197)).wire) (q199 : Zone.prod ((q4 q196).way
       (q5 q196)).src.num ((q4 q196).hot (q5 q196)).num ≍ Zone.prod ((q4 q197).way (q5 q197)).src.num ((q4 q197).hot (q5 q197)).num) (q200 : Zone.prod ((q4 q196).way (q5 q196)).src.den ((q4 q196).hot (q5 q196)).den ≍ Zone.prod
       ((q4 q197).way (q5 q197)).src.den ((q4 q197).hot (q5 q197)).den) => have q215 := (fun (q201 : H.Zone (Knobs.prod ((q4 q196).way (q5 q196)).src.wire ((q4 q196).hot (q5 q196)).wire)) (q202 : H.Zone (Knobs.prod ((q4 q196).way
       (q5 q196)).src.wire ((q4 q196).hot (q5 q196)).wire)) (q203 : q201 ≍ q202) => have q213 := (fun (q204 : H.Zone (Knobs.prod ((q4 q196).way (q5 q196)).src.wire ((q4 q196).hot (q5 q196)).wire)) (q205 : H.Zone (Knobs.prod ((q4 q196).way
       (q5 q196)).src.wire ((q4 q196).hot (q5 q196)).wire)) (q206 : q204 ≍ q205) => have q211 := (fun (q207 : q204 ≤ q201) (q208 : q204 ≤ q201) (q209 : q207 ≍ q208) => @Eq.ndrec _ q207 (fun (le' : q204 ≤ q201) =>
       { wire := Knobs.prod (Portal.src (X := (q4 q196).hot (q5 q196)) ((q4 q196).way (q5 q196))).wire ((q4 q196).hot
           (q5 q196)).wire, num := q201, den := q204, le := q207 : HX.Obj H } ≍ { wire := Knobs.prod (Portal.src (X := (q4 q196).hot (q5 q196)) ((q4 q196).way (q5 q196))).wire ((q4 q196).hot
                                                                                    (q5 q196)).wire, num := q201, den := q204, le := le' : HX.Obj H }) (@HEq.refl _ _) q208 (@eq_of_heq _ q207 q208 q209) :); (@Eq.ndrec _ _ (fun (den' : H.Zone
       (Knobs.prod (Portal.src (X := (q4 q196).hot (q5 q196)) ((q4 q196).way (q5 q196))).wire ((q4 q196).hot (q5 q196)).wire)) => ∀ (le : q204 ≤ q201)
       (le' : den' ≤ q201), le ≍ le' → { wire := Knobs.prod (Portal.src (X := (q4 q196).hot (q5 q196)) ((q4 q196).way (q5 q196))).wire ((q4 q196).hot
                                           (q5 q196)).wire, num := q201, den := q204, le := le : HX.Obj H } ≍ { wire := Knobs.prod (Portal.src (X := (q4 q196).hot (q5 q196)) ((q4 q196).way (q5 q196))).wire ((q4 q196).hot
                                                                                                                  (q5 q196)).wire, num := q201, den := den', le := le' : HX.Obj H }) q211 _ (@eq_of_heq _ q204 q205 q206) :) :); (@Eq.ndrec _ _
       (fun (num' : H.Zone (Knobs.prod (Portal.src (X := (q4 q196).hot (q5 q196)) ((q4 q196).way (q5 q196))).wire ((q4 q196).hot (q5 q196)).wire)) => ∀ (den den' : H.Zone (Knobs.prod (Portal.src (X := (q4 q196).hot (q5 q196)) ((q4 q196).way
       (q5 q196))).wire ((q4 q196).hot (q5 q196)).wire)), den ≍ den' → ∀ (le : den ≤ q201)
       (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (Portal.src (X := (q4 q196).hot (q5 q196)) ((q4 q196).way (q5 q196))).wire ((q4 q196).hot
                                           (q5 q196)).wire, num := q201, den := den, le := le : HX.Obj H } ≍ { wire := Knobs.prod (Portal.src (X := (q4 q196).hot (q5 q196)) ((q4 q196).way (q5 q196))).wire ((q4 q196).hot
                                                                                                                 (q5 q196)).wire, num := num', den := den', le := le' : HX.Obj H }) q213 _ (@eq_of_heq _ q201 q202 q203) :) :);
       have q216 := (@prod._proof_1 G κH H (((q4 q196).way (q5 q196)).src) ((q4 q196).hot (q5 q196)) :); have q217 := (@prod._proof_1 G κH H (((q4 q197).way (q5 q197)).src) ((q4 q197).hot (q5 q197)) :); (@Eq.ndrec κH.Wire (Knobs.prod
       ((q4 q196).way (q5 q196)).src.wire ((q4 q196).hot (q5 q196)).wire) (fun (wire' : κH.Wire) => ∀ (num : H.Zone (Knobs.prod (Portal.src (X := (q4 q196).hot (q5 q196)) ((q4 q196).way (q5 q196))).wire ((q4 q196).hot (q5 q196)).wire))
       (num' : H.Zone wire'), num ≍ num' → ∀ (den : H.Zone (Knobs.prod (Portal.src (X := (q4 q196).hot (q5 q196)) ((q4 q196).way (q5 q196))).wire ((q4 q196).hot (q5 q196)).wire)) (den' : H.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
       (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (Portal.src (X := (q4 q196).hot (q5 q196)) ((q4 q196).way (q5 q196))).wire ((q4 q196).hot
                                           (q5 q196)).wire, num := num, den := den, le := le : HX.Obj H } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj H }) q215 (Knobs.prod ((q4 q197).way (q5 q197)).src.wire
       ((q4 q197).hot (q5 q197)).wire) (@eq_of_heq _ _ _ q198) (Zone.prod ((q4 q196).way (q5 q196)).src.num ((q4 q196).hot (q5 q196)).num) (Zone.prod ((q4 q197).way (q5 q197)).src.num ((q4 q197).hot (q5 q197)).num) q199 (Zone.prod
       ((q4 q196).way (q5 q196)).src.den ((q4 q196).hot (q5 q196)).den) (Zone.prod ((q4 q197).way (q5 q197)).src.den ((q4 q197).hot (q5 q197)).den) q200 q216 q217 (@RichMeta.Knot.proof _ _ q216 q217) :) :); have q231 := (fun
       (q220 : NSA.Obj.El q1) (q221 : NSA.Obj.El q1) (q222 : ((q4 q220).way (q5 q220)).src.wire ≍ ((q4 q221).way (q5 q221)).src.wire) (q223 : ((q4 q220).hot (q5 q220)).wire ≍ ((q4 q221).hot (q5 q221)).wire) => have q229 := (fun
       (q224 : κH.Wire) (q225 : κH.Wire) (q226 : q224 = q225) => have q227 := (@HEq.refl κH.Wire (Knobs.prod ((q4 q220).way (q5 q220)).src.wire q224) :); (@Eq.ndrec _ q224 (fun a' => Knobs.prod ((q4 q220).way
       (q5 q220)).src.wire q224 ≍ Knobs.prod ((q4 q220).way (q5 q220)).src.wire a') q227 q225 q226 :) :); (@Eq.ndrec κH.Wire (((q4 q220).way (q5 q220)).src.wire) (fun a' => ∀ (a a'_1 : κH.Wire), a = a'_1 → Knobs.prod ((q4 q220).way
       (q5 q220)).src.wire a ≍ Knobs.prod a' a'_1) q229 (((q4 q221).way (q5 q221)).src.wire) (eq_of_heq q222) (((q4 q220).hot (q5 q220)).wire) (((q4 q221).hot (q5 q221)).wire) (eq_of_heq q223) :) :); have q237 := (fun (q232 : NSA.Obj.El q1)
       (q233 : NSA.Obj.El q1) (q234 : ((q4 q232).way (q5 q232)).src ≍ ((q4 q233).way (q5 q233)).src) => have q235 := (@HEq.refl κH.Wire (((q4 q232).way (q5 q232)).src.wire) :); (@Eq.ndrec (HX.Obj H) (((q4 q232).way (q5 q232)).src)
       (fun self' => ((q4 q232).way (q5 q232)).src.wire ≍ self'.wire) q235 (((q4 q233).way (q5 q233)).src) (eq_of_heq q234) :) :); have q238 := (RichMeta.Knot.plug (OnKernel.all q237) (RichMeta.Knot.plug q66 q93) :); have q244 := (fun
       (q239 : NSA.Obj.El q1) (q240 : NSA.Obj.El q1) (q241 : (q4 q239).hot (q5 q239) ≍ (q4 q240).hot (q5 q240)) => have q242 := (@HEq.refl κH.Wire (((q4 q239).hot (q5 q239)).wire) :); (@Eq.ndrec (HX.Obj H) ((q4 q239).hot (q5 q239))
       (fun self' => ((q4 q239).hot (q5 q239)).wire ≍ self'.wire) q242 ((q4 q240).hot (q5 q240)) (eq_of_heq q241) :) :); have q245 := (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q231) q238) (RichMeta.Knot.plug
       (OnKernel.all q244) q54) :); have q268 := (fun (q246 : NSA.Obj.El q1) (q247 : NSA.Obj.El q1) (q248 : ((q4 q246).way (q5 q246)).src.wire ≍ ((q4 q247).way (q5 q247)).src.wire) (q249 : ((q4 q246).hot (q5 q246)).wire ≍ ((q4 q247).hot
       (q5 q247)).wire) (q250 : ((q4 q246).way (q5 q246)).src.num ≍ ((q4 q247).way (q5 q247)).src.num) (q251 : ((q4 q246).hot (q5 q246)).num ≍ ((q4 q247).hot (q5 q247)).num) => have q266 := (fun (q252 : κH.Wire) (q253 : κH.Wire)
       (q254 : q252 = q253) => have q264 := (fun (q255 : H.Zone ((q4 q246).way (q5 q246)).src.wire) (q256 : H.Zone ((q4 q246).way (q5 q246)).src.wire) (q257 : q255 ≍ q256) => have q262 := (fun (q258 : H.Zone q252) (q259 : H.Zone q252)
       (q260 : q258 ≍ q259) => @Eq.ndrec (H.Zone q252) q258 (fun V' => Zone.prod q255 q258 ≍ Zone.prod q255 V') (@HEq.refl _ _) q259 (eq_of_heq q260) :); (@Eq.ndrec _ _ (fun U' =>
       ∀ (V V' : H.Zone q252), V ≍ V' → Zone.prod q255 V ≍ Zone.prod U' V') q262 _ (eq_of_heq q257) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : H.Zone ((q4 q246).way (q5 q246)).src.wire), U ≍ U' → ∀ (V : H.Zone q252)
       (V' : H.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q264 _ q254 :) :); (@Eq.ndrec κH.Wire (((q4 q246).way (q5 q246)).src.wire) (fun A' => ∀ (B B' : κH.Wire), B = B' → ∀ (U : H.Zone ((q4 q246).way (q5 q246)).src.wire)
       (U' : H.Zone A'), U ≍ U' → ∀ (V : H.Zone B) (V' : H.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q266 (((q4 q247).way (q5 q247)).src.wire) (eq_of_heq q248) (((q4 q246).hot (q5 q246)).wire) (((q4 q247).hot (q5 q247)).wire)
       (eq_of_heq q249) (((q4 q246).way (q5 q246)).src.num) (((q4 q247).way (q5 q247)).src.num) q250 (((q4 q246).hot (q5 q246)).num) (((q4 q247).hot (q5 q247)).num) q251 :) :); have q269 := (RichMeta.Knot.plug (RichMeta.Knot.plug
       (OnKernel.all q268) q238) (RichMeta.Knot.plug (OnKernel.all q244) q54) :); have q275 := (fun (q270 : NSA.Obj.El q1) (q271 : NSA.Obj.El q1) (q272 : ((q4 q270).way (q5 q270)).src ≍ ((q4 q271).way (q5 q271)).src) =>
       have q273 := (@HEq.refl (H.Zone ((q4 q270).way (q5 q270)).src.wire) (((q4 q270).way (q5 q270)).src.num) :); (@Eq.ndrec (HX.Obj H) (((q4 q270).way (q5 q270)).src) (fun self' => ((q4 q270).way (q5 q270)).src.num ≍ self'.num) q273
       (((q4 q271).way (q5 q271)).src) (eq_of_heq q272) :) :); have q276 := (RichMeta.Knot.plug (OnKernel.all q275) (RichMeta.Knot.plug q66 q93) :); have q282 := (fun (q277 : NSA.Obj.El q1) (q278 : NSA.Obj.El q1) (q279 : (q4 q277).hot
       (q5 q277) ≍ (q4 q278).hot (q5 q278)) => have q280 := (@HEq.refl (H.Zone ((q4 q277).hot (q5 q277)).wire) (((q4 q277).hot (q5 q277)).num) :); (@Eq.ndrec (HX.Obj H) ((q4 q277).hot (q5 q277)) (fun self' => ((q4 q277).hot
       (q5 q277)).num ≍ self'.num) q280 ((q4 q278).hot (q5 q278)) (eq_of_heq q279) :) :); have q283 := (RichMeta.Knot.plug (RichMeta.Knot.plug q269 q276) (RichMeta.Knot.plug (OnKernel.all q282) q54) :); have q284 := (RichMeta.Knot.plug
       (RichMeta.Knot.plug (OnKernel.all q219) q245) q283 :); have q307 := (fun (q285 : NSA.Obj.El q1) (q286 : NSA.Obj.El q1) (q287 : ((q4 q285).way (q5 q285)).src.wire ≍ ((q4 q286).way (q5 q286)).src.wire) (q288 : ((q4 q285).hot
       (q5 q285)).wire ≍ ((q4 q286).hot (q5 q286)).wire) (q289 : ((q4 q285).way (q5 q285)).src.den ≍ ((q4 q286).way (q5 q286)).src.den) (q290 : ((q4 q285).hot (q5 q285)).den ≍ ((q4 q286).hot (q5 q286)).den) => have q305 := (fun
       (q291 : κH.Wire) (q292 : κH.Wire) (q293 : q291 = q292) => have q303 := (fun (q294 : H.Zone ((q4 q285).way (q5 q285)).src.wire) (q295 : H.Zone ((q4 q285).way (q5 q285)).src.wire) (q296 : q294 ≍ q295) => have q301 := (fun
       (q297 : H.Zone q291) (q298 : H.Zone q291) (q299 : q297 ≍ q298) => @Eq.ndrec (H.Zone q291) q297 (fun V' => Zone.prod q294 q297 ≍ Zone.prod q294 V') (@HEq.refl _ _) q298 (eq_of_heq q299) :); (@Eq.ndrec _ _ (fun U' =>
       ∀ (V V' : H.Zone q291), V ≍ V' → Zone.prod q294 V ≍ Zone.prod U' V') q301 _ (eq_of_heq q296) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : H.Zone ((q4 q285).way (q5 q285)).src.wire), U ≍ U' → ∀ (V : H.Zone q291)
       (V' : H.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q303 _ q293 :) :); (@Eq.ndrec κH.Wire (((q4 q285).way (q5 q285)).src.wire) (fun A' => ∀ (B B' : κH.Wire), B = B' → ∀ (U : H.Zone ((q4 q285).way (q5 q285)).src.wire)
       (U' : H.Zone A'), U ≍ U' → ∀ (V : H.Zone B) (V' : H.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q305 (((q4 q286).way (q5 q286)).src.wire) (eq_of_heq q287) (((q4 q285).hot (q5 q285)).wire) (((q4 q286).hot (q5 q286)).wire)
       (eq_of_heq q288) (((q4 q285).way (q5 q285)).src.den) (((q4 q286).way (q5 q286)).src.den) q289 (((q4 q285).hot (q5 q285)).den) (((q4 q286).hot (q5 q286)).den) q290 :) :); have q308 := (RichMeta.Knot.plug (RichMeta.Knot.plug
       (OnKernel.all q307) q238) (RichMeta.Knot.plug (OnKernel.all q244) q54) :); have q314 := (fun (q309 : NSA.Obj.El q1) (q310 : NSA.Obj.El q1) (q311 : ((q4 q309).way (q5 q309)).src ≍ ((q4 q310).way (q5 q310)).src) =>
       have q312 := (@HEq.refl (H.Zone ((q4 q309).way (q5 q309)).src.wire) (((q4 q309).way (q5 q309)).src.den) :); (@Eq.ndrec (HX.Obj H) (((q4 q309).way (q5 q309)).src) (fun self' => ((q4 q309).way (q5 q309)).src.den ≍ self'.den) q312
       (((q4 q310).way (q5 q310)).src) (eq_of_heq q311) :) :); have q315 := (RichMeta.Knot.plug (OnKernel.all q314) (RichMeta.Knot.plug q66 q93) :); have q321 := (fun (q316 : NSA.Obj.El q1) (q317 : NSA.Obj.El q1) (q318 : (q4 q316).hot
       (q5 q316) ≍ (q4 q317).hot (q5 q317)) => have q319 := (@HEq.refl (H.Zone ((q4 q316).hot (q5 q316)).wire) (((q4 q316).hot (q5 q316)).den) :); (@Eq.ndrec (HX.Obj H) ((q4 q316).hot (q5 q316)) (fun self' => ((q4 q316).hot
       (q5 q316)).den ≍ self'.den) q319 ((q4 q317).hot (q5 q317)) (eq_of_heq q318) :) :); have q322 := (RichMeta.Knot.plug (RichMeta.Knot.plug q308 q315) (RichMeta.Knot.plug (OnKernel.all q321) q54) :); have q353 := (fun (q323 : Probe) =>
       have q350 := (fun (q324 : Probe) (q325 : NSA.Obj.El (Arr q324.obj q323.obj)) (q326 : NSA.Obj.El q324.obj → NSA.Obj.El q1) (q327 : Plot q326) => have q328 := (@Knobs.Coherent.legal_prod _ (@Sig.coherent G κH) q324 :);
       have q329 := (Plot.app (@Cover.legal_hot G κC C κH H qi1 t W q324) (Plot.app (Petit.legal q7 q324) q327) :); have q330 := (Plot.app q329 (Plot.app (Petit.legal q8 q324) q327) :); have q331 := (Plot.app q330 (Plot.app
       (Petit.legal q9 q324) q327) :); have q332 := (Plot.app q331 (Plot.app (Petit.legal q10 q324) q327) :); have q333 := (Plot.app (Plot.app (@Portal.legal_src G κH H q324) q332) (@Plot.app q324 _ _ _ _ _ _ _ (Plot.app
       (Petit.legal q8 q324) q327) _ (Plot.app (Petit.legal q10 q324) q327)) :); have q334 := (Plot.app (@Cover.legal_way G κC C κH H qi1 t W q324) (Plot.app (Petit.legal q7 q324) q327) :); have q335 := (Plot.app q334 (Plot.app
       (Petit.legal q8 q324) q327) :); have q336 := (Plot.app q335 (Plot.app (Petit.legal q9 q324) q327) :); have q337 := (Plot.app q336 (Plot.app (Petit.legal q10 q324) q327) :); have q338 := (Plot.app (@legal_wire G κH H q324)
       (Plot.app q333 q337) :); have q339 := (Plot.app (Plot.app q328 q338) (@Plot.app q324 _ _ _ _ _ _ _ (@legal_wire G κH H q324) _ q332) :); have q340 := (Plot.app (Plot.app (@Zone.legal_prod G κH H q324) q338)
       (@Plot.app q324 _ _ _ _ _ _ _ (@legal_wire G κH H q324) _ q332) :); have q341 := (Plot.app (@legal_num G κH H q324) (Plot.app q333 q337) :); have q342 := (Plot.app (Plot.app q340 q341) (@Plot.app q324 _ _ _ _ _ _ _
       (@legal_num G κH H q324) _ q332) :); have q343 := (Plot.app (Plot.app (@legal_mk G κH H q324) q339) q342 :); have q344 := (Plot.app (@legal_den G κH H q324) (Plot.app q333 q337) :); have q345 := (Plot.app (Plot.app q340 q344)
       (@Plot.app q324 _ _ _ _ _ _ _ (@legal_den G κH H q324) _ q332) :); have q348 := (fun (q346 : NSA.Obj.El q324.obj) => @prod._proof_1 G κH H (((q4 (q326 q346)).way (q5 (q326 q346))).src) ((q4 (q326 q346)).hot (q5 (q326 q346))) :);
       (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q343 q345) q348 (@plot_proof q324 _ q348) :) :); (@plot_fun q323 (fun i => NSA.Obj.El q1) (fun i x => HX.Obj H) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
       (Space.prod.{2, 2} (@zoneSpace G κH H) (@zoneSpace G κH H))) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
       { wire := Knobs.prod ((q4 i_1).way (q5 i_1)).src.wire ((q4 i_1).hot (q5 i_1)).wire, num := Zone.prod ((q4 i_1).way (q5 i_1)).src.num ((q4 i_1).hot (q5 i_1)).num, den := Zone.prod ((q4 i_1).way (q5 i_1)).src.den ((q4 i_1).hot
           (q5 i_1)).den, le := q351 ((q4 i_1).way (q5 i_1)).src ((q4 i_1).hot (q5 i_1)) }) q350 :) :); have q354 := (Petit.of_knotted (RichMeta.Knot.plug q284 q322) q353 :); have q372 := (fun (q355 : NSA.Obj.El q1) (q356 : NSA.Obj.El q1)
       (q357 : ((q4 q355).way (q5 q355)).src ≍ ((q4 q356).way (q5 q356)).src) (q358 : (q4 q355).hot (q5 q355) ≍ (q4 q356).hot (q5 q356)) (q359 : ((q4 q355).way (q5 q355)).i ≍ ((q4 q356).way (q5 q356)).i) => have q370 := (fun
       (q360 : HX.Obj H) (q361 : HX.Obj H) (q362 : q360 = q361) => have q368 := (fun (q363 : Hom ((q4 q355).way (q5 q355)).src q360) (q364 : Hom ((q4 q355).way (q5 q355)).src q360) (q365 : q363 ≍ q364) => have q366 := (@HEq.refl (Obj.Sub
       (Obj.prod ((q4 q355).way (q5 q355)).src q360)) q363.graph :); (@Eq.ndrec (Hom ((q4 q355).way (q5 q355)).src q360) q363 (fun self' => q363.graph ≍ self'.graph) q366 q364 (eq_of_heq q365) :) :); (@Eq.ndrec _ _ (fun Y' => ∀ (self : Hom
       ((q4 q355).way (q5 q355)).src q360) (self' : Hom ((q4 q355).way (q5 q355)).src Y'), self ≍ self' → self.graph ≍ self'.graph) q368 _ q362 :) :); (@Eq.ndrec (HX.Obj H) (((q4 q355).way (q5 q355)).src) (fun X' =>
       ∀ (Y Y' : HX.Obj H), Y = Y' → ∀ (self : Hom ((q4 q355).way (q5 q355)).src Y) (self' : Hom X' Y'), self ≍ self' → self.graph ≍ self'.graph) q370 (((q4 q356).way (q5 q356)).src) (eq_of_heq q357) ((q4 q355).hot (q5 q355)) ((q4 q356).hot
       (q5 q356)) (eq_of_heq q358) (((q4 q355).way (q5 q355)).i) (((q4 q356).way (q5 q356)).i) q359 :) :); have q373 := (RichMeta.Knot.plug (OnKernel.all q372) (RichMeta.Knot.plug q66 q93) :); have q391 := (fun (q374 : NSA.Obj.El q1)
       (q375 : NSA.Obj.El q1) (q376 : (q4 q374).hot (q5 q374) ≍ (q4 q375).hot (q5 q375)) (q377 : q3 q374 (q5 q374) ≍ q3 q375 (q5 q375)) (q378 : (q4 q374).way (q5 q374) ≍ (q4 q375).way (q5 q375)) => have q389 := (fun (q379 : HX.Obj H)
       (q380 : HX.Obj H) (q381 : q379 = q380) => have q387 := (fun (q382 : Portal ((q4 q374).hot (q5 q374)) q379) (q383 : Portal ((q4 q374).hot (q5 q374)) q379) (q384 : q382 ≍ q383) => have q385 := (@HEq.refl (Hom q382.src ((q4 q374).hot
       (q5 q374))) q382.i :); (@Eq.ndrec (Portal ((q4 q374).hot (q5 q374)) q379) q382 (fun self' => q382.i ≍ self'.i) q385 q383 (eq_of_heq q384) :) :); (@Eq.ndrec _ _ (fun X'' => ∀ (self : Portal ((q4 q374).hot (q5 q374)) q379)
       (self' : Portal ((q4 q374).hot (q5 q374)) X''), self ≍ self' → self.i ≍ self'.i) q387 _ q381 :) :); (@Eq.ndrec (HX.Obj H) ((q4 q374).hot (q5 q374)) (fun X' => ∀ (X'_1 X'' : HX.Obj H), X'_1 = X'' → ∀ (self : Portal ((q4 q374).hot
       (q5 q374)) X'_1) (self' : Portal X' X''), self ≍ self' → self.i ≍ self'.i) q389 ((q4 q375).hot (q5 q375)) (eq_of_heq q376) (q3 q374 (q5 q374)) (q3 q375 (q5 q375)) (eq_of_heq q377) ((q4 q374).way (q5 q374)) ((q4 q375).way
       (q5 q375)) q378 :) :); have q392 := (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q391) q54) (RichMeta.Knot.plug q65 (Petit.knotted q10)) :); have q393 := (RichMeta.Knot.plug (RichMeta.Knot.plug q373 q54)
       (RichMeta.Knot.plug q392 q93) :); have q413 := (fun (q394 : Probe) => have q411 := (fun (q395 : Probe) (q396 : NSA.Obj.El (Arr q395.obj q394.obj)) (q397 : NSA.Obj.El q395.obj → NSA.Obj.El q1) (q398 : Plot q397) =>
       have q399 := (Plot.app (@Cover.legal_hot G κC C κH H qi1 t W q395) (Plot.app (Petit.legal q7 q395) q398) :); have q400 := (Plot.app q399 (Plot.app (Petit.legal q8 q395) q398) :); have q401 := (Plot.app q400 (Plot.app
       (Petit.legal q9 q395) q398) :); have q402 := (Plot.app q401 (Plot.app (Petit.legal q10 q395) q398) :); have q403 := (Plot.app (Plot.app (@Portal.legal_src G κH H q395) q402) (@Plot.app q395 _ _ _ _ _ _ _ (Plot.app
       (Petit.legal q8 q395) q398) _ (Plot.app (Petit.legal q10 q395) q398)) :); have q404 := (Plot.app (@Cover.legal_way G κC C κH H qi1 t W q395) (Plot.app (Petit.legal q7 q395) q398) :); have q405 := (Plot.app q404 (Plot.app
       (Petit.legal q8 q395) q398) :); have q406 := (Plot.app q405 (Plot.app (Petit.legal q9 q395) q398) :); have q407 := (Plot.app q406 (Plot.app (Petit.legal q10 q395) q398) :); have q408 := (Plot.app (@Hom.legal_graph G κH H q395)
       (Plot.app q403 q407) :); have q409 := (Plot.app (Plot.app (@Portal.legal_i G κH H q395) q402) (@Plot.app q395 _ _ _ _ _ _ _ (Plot.app (Petit.legal q8 q395) q398) _ (Plot.app (Petit.legal q10 q395) q398)) :); (Plot.app
       (Plot.app q408 q402) (Plot.app q409 q407) :) :); (@plot_fun q394 (fun i => NSA.Obj.El q1) (fun i x => Obj.Sub (Obj.prod ((q4 x).way (q5 x)).src ((q4 x).hot (q5 x)))) (internalSpace Dyn) H.zoneSpace (fun i =>
       instLawElInternalSpaceDyn q1) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => ((q4 i_1).way (q5 i_1)).i.graph) q411 :) :); have q414 := (@Sub.rich_petit _ _ _ this _ _ _ q354 (Petit.of_knotted q393 q413) :);
       have q415 := (@Hom.rich_preimage _ _ _ this _ _ _ _ q110 (Petit.of_knotted q54 q132) (rich_red q7 q163 q195 q10 q11) _ q414 :); have q439 := (fun (q416 : NSA.Obj.El q1) (q417 : NSA.Obj.El q1) (q418 : Knobs.prod ((q4 q416).way
       (q5 q416)).src.wire (q3 q416 (q5 q416)).wire ≍ Knobs.prod ((q4 q417).way (q5 q417)).src.wire (q3 q417 (q5 q417)).wire) (q419 : Zone.prod ((q4 q416).way (q5 q416)).src.num (q3 q416 (q5 q416)).num ≍ Zone.prod ((q4 q417).way
       (q5 q417)).src.num (q3 q417 (q5 q417)).num) (q420 : Zone.prod ((q4 q416).way (q5 q416)).src.den (q3 q416 (q5 q416)).den ≍ Zone.prod ((q4 q417).way (q5 q417)).src.den (q3 q417 (q5 q417)).den) => have q435 := (fun (q421 : H.Zone
       (Knobs.prod ((q4 q416).way (q5 q416)).src.wire (q3 q416 (q5 q416)).wire)) (q422 : H.Zone (Knobs.prod ((q4 q416).way (q5 q416)).src.wire (q3 q416 (q5 q416)).wire)) (q423 : q421 ≍ q422) => have q433 := (fun (q424 : H.Zone (Knobs.prod
       ((q4 q416).way (q5 q416)).src.wire (q3 q416 (q5 q416)).wire)) (q425 : H.Zone (Knobs.prod ((q4 q416).way (q5 q416)).src.wire (q3 q416 (q5 q416)).wire)) (q426 : q424 ≍ q425) => have q431 := (fun (q427 : q424 ≤ q421)
       (q428 : q424 ≤ q421) (q429 : q427 ≍ q428) => @Eq.ndrec _ q427 (fun (le' : q424 ≤ q421) =>
       { wire := Knobs.prod (Portal.src (X := (q4 q416).hot (q5 q416)) ((q4 q416).way (q5 q416))).wire (q3 q416
           (q5 q416)).wire, num := q421, den := q424, le := q427 : HX.Obj H } ≍ { wire := Knobs.prod (Portal.src (X := (q4 q416).hot (q5 q416)) ((q4 q416).way (q5 q416))).wire (q3 q416
                                                                                    (q5 q416)).wire, num := q421, den := q424, le := le' : HX.Obj H }) (@HEq.refl _ _) q428 (@eq_of_heq _ q427 q428 q429) :); (@Eq.ndrec _ _ (fun (den' : H.Zone
       (Knobs.prod (Portal.src (X := (q4 q416).hot (q5 q416)) ((q4 q416).way (q5 q416))).wire (q3 q416 (q5 q416)).wire)) => ∀ (le : q424 ≤ q421)
       (le' : den' ≤ q421), le ≍ le' → { wire := Knobs.prod (Portal.src (X := (q4 q416).hot (q5 q416)) ((q4 q416).way (q5 q416))).wire (q3 q416
                                           (q5 q416)).wire, num := q421, den := q424, le := le : HX.Obj H } ≍ { wire := Knobs.prod (Portal.src (X := (q4 q416).hot (q5 q416)) ((q4 q416).way (q5 q416))).wire (q3 q416
                                                                                                                  (q5 q416)).wire, num := q421, den := den', le := le' : HX.Obj H }) q431 _ (@eq_of_heq _ q424 q425 q426) :) :); (@Eq.ndrec _ _
       (fun (num' : H.Zone (Knobs.prod (Portal.src (X := (q4 q416).hot (q5 q416)) ((q4 q416).way (q5 q416))).wire (q3 q416 (q5 q416)).wire)) => ∀ (den den' : H.Zone (Knobs.prod (Portal.src (X := (q4 q416).hot (q5 q416)) ((q4 q416).way
       (q5 q416))).wire (q3 q416 (q5 q416)).wire)), den ≍ den' → ∀ (le : den ≤ q421)
       (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (Portal.src (X := (q4 q416).hot (q5 q416)) ((q4 q416).way (q5 q416))).wire (q3 q416
                                           (q5 q416)).wire, num := q421, den := den, le := le : HX.Obj H } ≍ { wire := Knobs.prod (Portal.src (X := (q4 q416).hot (q5 q416)) ((q4 q416).way (q5 q416))).wire (q3 q416
                                                                                                                 (q5 q416)).wire, num := num', den := den', le := le' : HX.Obj H }) q433 _ (@eq_of_heq _ q421 q422 q423) :) :);
       have q436 := (@prod._proof_1 G κH H (((q4 q416).way (q5 q416)).src) (q3 q416 (q5 q416)) :); have q437 := (@prod._proof_1 G κH H (((q4 q417).way (q5 q417)).src) (q3 q417 (q5 q417)) :); (@Eq.ndrec κH.Wire (Knobs.prod ((q4 q416).way
       (q5 q416)).src.wire (q3 q416 (q5 q416)).wire) (fun (wire' : κH.Wire) => ∀ (num : H.Zone (Knobs.prod (Portal.src (X := (q4 q416).hot (q5 q416)) ((q4 q416).way (q5 q416))).wire (q3 q416 (q5 q416)).wire))
       (num' : H.Zone wire'), num ≍ num' → ∀ (den : H.Zone (Knobs.prod (Portal.src (X := (q4 q416).hot (q5 q416)) ((q4 q416).way (q5 q416))).wire (q3 q416 (q5 q416)).wire)) (den' : H.Zone wire'), den ≍ den' → ∀ (le : den ≤ num)
       (le' : den' ≤ num'), le ≍ le' → { wire := Knobs.prod (Portal.src (X := (q4 q416).hot (q5 q416)) ((q4 q416).way (q5 q416))).wire (q3 q416
                                           (q5 q416)).wire, num := num, den := den, le := le : HX.Obj H } ≍ { wire := wire', num := num', den := den', le := le' : HX.Obj H }) q435 (Knobs.prod ((q4 q417).way (q5 q417)).src.wire (q3 q417
       (q5 q417)).wire) (@eq_of_heq _ _ _ q418) (Zone.prod ((q4 q416).way (q5 q416)).src.num (q3 q416 (q5 q416)).num) (Zone.prod ((q4 q417).way (q5 q417)).src.num (q3 q417 (q5 q417)).num) q419 (Zone.prod ((q4 q416).way (q5 q416)).src.den
       (q3 q416 (q5 q416)).den) (Zone.prod ((q4 q417).way (q5 q417)).src.den (q3 q417 (q5 q417)).den) q420 q436 q437 (@RichMeta.Knot.proof _ _ q436 q437) :) :); have q451 := (fun (q440 : NSA.Obj.El q1) (q441 : NSA.Obj.El q1)
       (q442 : ((q4 q440).way (q5 q440)).src.wire ≍ ((q4 q441).way (q5 q441)).src.wire) (q443 : (q3 q440 (q5 q440)).wire ≍ (q3 q441 (q5 q441)).wire) => have q449 := (fun (q444 : κH.Wire) (q445 : κH.Wire) (q446 : q444 = q445) =>
       have q447 := (@HEq.refl κH.Wire (Knobs.prod ((q4 q440).way (q5 q440)).src.wire q444) :); (@Eq.ndrec _ q444 (fun a' => Knobs.prod ((q4 q440).way (q5 q440)).src.wire q444 ≍ Knobs.prod ((q4 q440).way
       (q5 q440)).src.wire a') q447 q445 q446 :) :); (@Eq.ndrec κH.Wire (((q4 q440).way (q5 q440)).src.wire) (fun a' => ∀ (a a'_1 : κH.Wire), a = a'_1 → Knobs.prod ((q4 q440).way (q5 q440)).src.wire a ≍ Knobs.prod a' a'_1) q449
       (((q4 q441).way (q5 q441)).src.wire) (eq_of_heq q442) ((q3 q440 (q5 q440)).wire) ((q3 q441 (q5 q441)).wire) (eq_of_heq q443) :) :); have q456 := (fun (q452 : NSA.Obj.El q1) (q453 : NSA.Obj.El q1) (q454 : q3 q452 (q5 q452) ≍ q3 q453
       (q5 q453)) => @Eq.ndrec (HX.Obj H) (q3 q452 (q5 q452)) (fun self' => (q3 q452 (q5 q452)).wire ≍ self'.wire) (@HEq.refl κH.Wire ((q3 q452 (q5 q452)).wire)) (q3 q453 (q5 q453)) (eq_of_heq q454) :); have q457 := (RichMeta.Knot.plug
       (OnKernel.all q456) (RichMeta.Knot.plug q65 (Petit.knotted q10)) :); have q458 := (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q451) q238) q457 :); have q481 := (fun (q459 : NSA.Obj.El q1) (q460 : NSA.Obj.El q1)
       (q461 : ((q4 q459).way (q5 q459)).src.wire ≍ ((q4 q460).way (q5 q460)).src.wire) (q462 : (q3 q459 (q5 q459)).wire ≍ (q3 q460 (q5 q460)).wire) (q463 : ((q4 q459).way (q5 q459)).src.num ≍ ((q4 q460).way (q5 q460)).src.num)
       (q464 : (q3 q459 (q5 q459)).num ≍ (q3 q460 (q5 q460)).num) => have q479 := (fun (q465 : κH.Wire) (q466 : κH.Wire) (q467 : q465 = q466) => have q477 := (fun (q468 : H.Zone ((q4 q459).way (q5 q459)).src.wire) (q469 : H.Zone
       ((q4 q459).way (q5 q459)).src.wire) (q470 : q468 ≍ q469) => have q475 := (fun (q471 : H.Zone q465) (q472 : H.Zone q465) (q473 : q471 ≍ q472) => @Eq.ndrec (H.Zone q465) q471 (fun V' => Zone.prod q468 q471 ≍ Zone.prod q468 V')
       (@HEq.refl _ _) q472 (eq_of_heq q473) :); (@Eq.ndrec _ _ (fun U' => ∀ (V V' : H.Zone q465), V ≍ V' → Zone.prod q468 V ≍ Zone.prod U' V') q475 _ (eq_of_heq q470) :) :); (@Eq.ndrec _ _ (fun B' => ∀ (U U' : H.Zone ((q4 q459).way
       (q5 q459)).src.wire), U ≍ U' → ∀ (V : H.Zone q465) (V' : H.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q477 _ q467 :) :); (@Eq.ndrec κH.Wire (((q4 q459).way (q5 q459)).src.wire) (fun A' =>
       ∀ (B B' : κH.Wire), B = B' → ∀ (U : H.Zone ((q4 q459).way (q5 q459)).src.wire) (U' : H.Zone A'), U ≍ U' → ∀ (V : H.Zone B) (V' : H.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q479 (((q4 q460).way (q5 q460)).src.wire)
       (eq_of_heq q461) ((q3 q459 (q5 q459)).wire) ((q3 q460 (q5 q460)).wire) (eq_of_heq q462) (((q4 q459).way (q5 q459)).src.num) (((q4 q460).way (q5 q460)).src.num) q463 ((q3 q459 (q5 q459)).num) ((q3 q460 (q5 q460)).num) q464 :) :);
       have q482 := (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q481) q238) q457 :); have q488 := (fun (q483 : NSA.Obj.El q1) (q484 : NSA.Obj.El q1) (q485 : q3 q483 (q5 q483) ≍ q3 q484 (q5 q484)) => have q486 := (@HEq.refl (H.Zone
       (q3 q483 (q5 q483)).wire) ((q3 q483 (q5 q483)).num) :); (@Eq.ndrec (HX.Obj H) (q3 q483 (q5 q483)) (fun self' => (q3 q483 (q5 q483)).num ≍ self'.num) q486 (q3 q484 (q5 q484)) (eq_of_heq q485) :) :); have q489 := (RichMeta.Knot.plug
       (OnKernel.all q488) (RichMeta.Knot.plug q65 (Petit.knotted q10)) :); have q490 := (RichMeta.Knot.plug (RichMeta.Knot.plug q482 q276) q489 :); have q491 := (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q439) q458) q490 :);
       have q514 := (fun (q492 : NSA.Obj.El q1) (q493 : NSA.Obj.El q1) (q494 : ((q4 q492).way (q5 q492)).src.wire ≍ ((q4 q493).way (q5 q493)).src.wire) (q495 : (q3 q492 (q5 q492)).wire ≍ (q3 q493 (q5 q493)).wire) (q496 : ((q4 q492).way
       (q5 q492)).src.den ≍ ((q4 q493).way (q5 q493)).src.den) (q497 : (q3 q492 (q5 q492)).den ≍ (q3 q493 (q5 q493)).den) => have q512 := (fun (q498 : κH.Wire) (q499 : κH.Wire) (q500 : q498 = q499) => have q510 := (fun (q501 : H.Zone
       ((q4 q492).way (q5 q492)).src.wire) (q502 : H.Zone ((q4 q492).way (q5 q492)).src.wire) (q503 : q501 ≍ q502) => have q508 := (fun (q504 : H.Zone q498) (q505 : H.Zone q498) (q506 : q504 ≍ q505) => @Eq.ndrec (H.Zone q498) q504
       (fun V' => Zone.prod q501 q504 ≍ Zone.prod q501 V') (@HEq.refl _ _) q505 (eq_of_heq q506) :); (@Eq.ndrec _ _ (fun U' => ∀ (V V' : H.Zone q498), V ≍ V' → Zone.prod q501 V ≍ Zone.prod U' V') q508 _ (eq_of_heq q503) :) :);
       (@Eq.ndrec _ _ (fun B' => ∀ (U U' : H.Zone ((q4 q492).way (q5 q492)).src.wire), U ≍ U' → ∀ (V : H.Zone q498) (V' : H.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q510 _ q500 :) :); (@Eq.ndrec κH.Wire (((q4 q492).way
       (q5 q492)).src.wire) (fun A' => ∀ (B B' : κH.Wire), B = B' → ∀ (U : H.Zone ((q4 q492).way (q5 q492)).src.wire) (U' : H.Zone A'), U ≍ U' → ∀ (V : H.Zone B) (V' : H.Zone B'), V ≍ V' → Zone.prod U V ≍ Zone.prod U' V') q512
       (((q4 q493).way (q5 q493)).src.wire) (eq_of_heq q494) ((q3 q492 (q5 q492)).wire) ((q3 q493 (q5 q493)).wire) (eq_of_heq q495) (((q4 q492).way (q5 q492)).src.den) (((q4 q493).way (q5 q493)).src.den) q496 ((q3 q492 (q5 q492)).den)
       ((q3 q493 (q5 q493)).den) q497 :) :); have q515 := (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q514) q238) q457 :); have q521 := (fun (q516 : NSA.Obj.El q1) (q517 : NSA.Obj.El q1) (q518 : q3 q516 (q5 q516) ≍ q3 q517
       (q5 q517)) => have q519 := (@HEq.refl (H.Zone (q3 q516 (q5 q516)).wire) ((q3 q516 (q5 q516)).den) :); (@Eq.ndrec (HX.Obj H) (q3 q516 (q5 q516)) (fun self' => (q3 q516 (q5 q516)).den ≍ self'.den) q519 (q3 q517 (q5 q517))
       (eq_of_heq q518) :) :); have q522 := (RichMeta.Knot.plug (OnKernel.all q521) (RichMeta.Knot.plug q65 (Petit.knotted q10)) :); have q523 := (RichMeta.Knot.plug (RichMeta.Knot.plug q515 q315) q522 :); have q553 := (fun
       (q524 : Probe) => have q551 := (fun (q525 : Probe) (q526 : NSA.Obj.El (Arr q525.obj q524.obj)) (q527 : NSA.Obj.El q525.obj → NSA.Obj.El q1) (q528 : Plot q527) => have q529 := (@Knobs.Coherent.legal_prod _
       (@Sig.coherent G κH) q525 :); have q530 := (Plot.app (@Cover.legal_hot G κC C κH H qi1 t W q525) (Plot.app (Petit.legal q7 q525) q528) :); have q531 := (Plot.app q530 (Plot.app (Petit.legal q8 q525) q528) :);
       have q532 := (Plot.app q531 (Plot.app (Petit.legal q9 q525) q528) :); have q533 := (Plot.app q532 (Plot.app (Petit.legal q10 q525) q528) :); have q534 := (Plot.app (Plot.app (@Portal.legal_src G κH H q525) q533)
       (@Plot.app q525 _ _ _ _ _ _ _ (Plot.app (Petit.legal q8 q525) q528) _ (Plot.app (Petit.legal q10 q525) q528)) :); have q535 := (Plot.app (@Cover.legal_way G κC C κH H qi1 t W q525) (Plot.app (Petit.legal q7 q525) q528) :);
       have q536 := (Plot.app q535 (Plot.app (Petit.legal q8 q525) q528) :); have q537 := (Plot.app q536 (Plot.app (Petit.legal q9 q525) q528) :); have q538 := (Plot.app q537 (Plot.app (Petit.legal q10 q525) q528) :); have q539 := (Plot.app
       (@legal_wire G κH H q525) (Plot.app q534 q538) :); have q540 := (Plot.app (Plot.app q529 q539) (@Plot.app q525 _ _ _ _ _ _ _ (@legal_wire G κH H q525) _ (@Plot.app q525 _ _ _ _ _ _ _ (Plot.app (Petit.legal q8 q525) q528) _ (Plot.app
       (Petit.legal q10 q525) q528))) :); have q541 := (Plot.app (Plot.app (@Zone.legal_prod G κH H q525) q539) (@Plot.app q525 _ _ _ _ _ _ _ (@legal_wire G κH H q525) _ (@Plot.app q525 _ _ _ _ _ _ _ (Plot.app (Petit.legal q8 q525) q528) _
       (Plot.app (Petit.legal q10 q525) q528))) :); have q542 := (Plot.app (@legal_num G κH H q525) (Plot.app q534 q538) :); have q543 := (Plot.app (Plot.app q541 q542) (@Plot.app q525 _ _ _ _ _ _ _ (@legal_num G κH H q525) _
       (@Plot.app q525 _ _ _ _ _ _ _ (Plot.app (Petit.legal q8 q525) q528) _ (Plot.app (Petit.legal q10 q525) q528))) :); have q544 := (Plot.app (Plot.app (@legal_mk G κH H q525) q540) q543 :); have q545 := (Plot.app
       (@legal_den G κH H q525) (Plot.app q534 q538) :); have q546 := (Plot.app (Plot.app q541 q545) (@Plot.app q525 _ _ _ _ _ _ _ (@legal_den G κH H q525) _ (@Plot.app q525 _ _ _ _ _ _ _ (Plot.app (Petit.legal q8 q525) q528) _ (Plot.app
       (Petit.legal q10 q525) q528))) :); have q549 := (fun (q547 : NSA.Obj.El q525.obj) => @prod._proof_1 G κH H (((q4 (q527 q547)).way (q5 (q527 q547))).src) (q3 (q527 q547) (q5 (q527 q547))) :); (@Plot.app _ _ _ _ _ _ _ _
       (Plot.app q544 q546) q549 (@plot_proof q525 _ q549) :) :); (@plot_fun q524 (fun i => NSA.Obj.El q1) (fun i x => HX.Obj H) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κH H)
       (@zoneSpace G κH H))) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 =>
       { wire := Knobs.prod ((q4 i_1).way (q5 i_1)).src.wire (q3 i_1 (q5 i_1)).wire, num := Zone.prod ((q4 i_1).way (q5 i_1)).src.num (q3 i_1 (q5 i_1)).num, den := Zone.prod ((q4 i_1).way (q5 i_1)).src.den (q3 i_1 (q5 i_1)).den, le := q351
           ((q4 i_1).way (q5 i_1)).src (q3 i_1 (q5 i_1)) }) q551 :) :); have q554 := (Petit.of_knotted (RichMeta.Knot.plug q491 q523) q553 :); have q572 := (fun (q555 : NSA.Obj.El q1) (q556 : NSA.Obj.El q1) (q557 : ((q4 q555).way
       (q5 q555)).src ≍ ((q4 q556).way (q5 q556)).src) (q558 : q3 q555 (q5 q555) ≍ q3 q556 (q5 q556)) (q559 : ((q4 q555).way (q5 q555)).j ≍ ((q4 q556).way (q5 q556)).j) => have q570 := (fun (q560 : HX.Obj H) (q561 : HX.Obj H)
       (q562 : q560 = q561) => have q568 := (fun (q563 : Hom ((q4 q555).way (q5 q555)).src q560) (q564 : Hom ((q4 q555).way (q5 q555)).src q560) (q565 : q563 ≍ q564) => have q566 := (@HEq.refl (Obj.Sub (Obj.prod ((q4 q555).way
       (q5 q555)).src q560)) q563.graph :); (@Eq.ndrec (Hom ((q4 q555).way (q5 q555)).src q560) q563 (fun self' => q563.graph ≍ self'.graph) q566 q564 (eq_of_heq q565) :) :); (@Eq.ndrec _ _ (fun Y' => ∀ (self : Hom ((q4 q555).way
       (q5 q555)).src q560) (self' : Hom ((q4 q555).way (q5 q555)).src Y'), self ≍ self' → self.graph ≍ self'.graph) q568 _ q562 :) :); (@Eq.ndrec (HX.Obj H) (((q4 q555).way (q5 q555)).src) (fun X' =>
       ∀ (Y Y' : HX.Obj H), Y = Y' → ∀ (self : Hom ((q4 q555).way (q5 q555)).src Y) (self' : Hom X' Y'), self ≍ self' → self.graph ≍ self'.graph) q570 (((q4 q556).way (q5 q556)).src) (eq_of_heq q557) (q3 q555 (q5 q555)) (q3 q556 (q5 q556))
       (eq_of_heq q558) (((q4 q555).way (q5 q555)).j) (((q4 q556).way (q5 q556)).j) q559 :) :); have q573 := (RichMeta.Knot.plug (OnKernel.all q572) (RichMeta.Knot.plug q66 q93) :); have q574 := (RichMeta.Knot.plug q573
       (RichMeta.Knot.plug q65 (Petit.knotted q10)) :); have q591 := (fun (q575 : NSA.Obj.El q1) (q576 : NSA.Obj.El q1) (q577 : (q4 q575).hot (q5 q575) ≍ (q4 q576).hot (q5 q576)) (q578 : q3 q575 (q5 q575) ≍ q3 q576 (q5 q576))
       (q579 : (q4 q575).way (q5 q575) ≍ (q4 q576).way (q5 q576)) => have q589 := (fun (q580 : HX.Obj H) (q581 : HX.Obj H) (q582 : q580 = q581) => have q587 := (fun (q583 : Portal ((q4 q575).hot (q5 q575)) q580) (q584 : Portal
       ((q4 q575).hot (q5 q575)) q580) (q585 : q583 ≍ q584) => @Eq.ndrec (Portal ((q4 q575).hot (q5 q575)) q580) q583 (fun self' => q583.j ≍ self'.j) (@HEq.refl (Hom q583.src q580) q583.j) q584 (eq_of_heq q585) :); (@Eq.ndrec _ _
       (fun X'' => ∀ (self : Portal ((q4 q575).hot (q5 q575)) q580) (self' : Portal ((q4 q575).hot (q5 q575)) X''), self ≍ self' → self.j ≍ self'.j) q587 _ q582 :) :); (@Eq.ndrec (HX.Obj H) ((q4 q575).hot (q5 q575)) (fun X' =>
       ∀ (X'_1 X'' : HX.Obj H), X'_1 = X'' → ∀ (self : Portal ((q4 q575).hot (q5 q575)) X'_1) (self' : Portal X' X''), self ≍ self' → self.j ≍ self'.j) q589 ((q4 q576).hot (q5 q576)) (eq_of_heq q577) (q3 q575 (q5 q575)) (q3 q576 (q5 q576))
       (eq_of_heq q578) ((q4 q575).way (q5 q575)) ((q4 q576).way (q5 q576)) q579 :) :); have q592 := (RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q591) q54) (RichMeta.Knot.plug q65 (Petit.knotted q10)) :);
       have q593 := (RichMeta.Knot.plug q574 (RichMeta.Knot.plug q592 q93) :); have q613 := (fun (q594 : Probe) => have q611 := (fun (q595 : Probe) (q596 : NSA.Obj.El (Arr q595.obj q594.obj)) (q597 : NSA.Obj.El q595.obj → NSA.Obj.El q1)
       (q598 : Plot q597) => have q599 := (Plot.app (@Cover.legal_hot G κC C κH H qi1 t W q595) (Plot.app (Petit.legal q7 q595) q598) :); have q600 := (Plot.app q599 (Plot.app (Petit.legal q8 q595) q598) :); have q601 := (Plot.app q600
       (Plot.app (Petit.legal q9 q595) q598) :); have q602 := (Plot.app q601 (Plot.app (Petit.legal q10 q595) q598) :); have q603 := (Plot.app (Plot.app (@Portal.legal_src G κH H q595) q602) (@Plot.app q595 _ _ _ _ _ _ _ (Plot.app
       (Petit.legal q8 q595) q598) _ (Plot.app (Petit.legal q10 q595) q598)) :); have q604 := (Plot.app (@Cover.legal_way G κC C κH H qi1 t W q595) (Plot.app (Petit.legal q7 q595) q598) :); have q605 := (Plot.app q604 (Plot.app
       (Petit.legal q8 q595) q598) :); have q606 := (Plot.app q605 (Plot.app (Petit.legal q9 q595) q598) :); have q607 := (Plot.app q606 (Plot.app (Petit.legal q10 q595) q598) :); have q608 := (Plot.app (@Hom.legal_graph G κH H q595)
       (Plot.app q603 q607) :); have q609 := (Plot.app q608 (@Plot.app q595 _ _ _ _ _ _ _ (Plot.app (Petit.legal q8 q595) q598) _ (Plot.app (Petit.legal q10 q595) q598)) :); have q610 := (Plot.app (Plot.app
       (@Portal.legal_j G κH H q595) q602) (@Plot.app q595 _ _ _ _ _ _ _ (Plot.app (Petit.legal q8 q595) q598) _ (Plot.app (Petit.legal q10 q595) q598)) :); (Plot.app q609 (Plot.app q610 q607) :) :); (@plot_fun q594 (fun i => NSA.Obj.El q1)
       (fun i x => Obj.Sub (Obj.prod ((q4 x).way (q5 x)).src (q3 x (q5 x)))) (internalSpace Dyn) H.zoneSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => ((q4 i_1).way
       (q5 i_1)).j.graph) q611 :) :); have q614 := (@Sub.rich_petit _ _ _ this _ _ _ q554 (Petit.of_knotted q593 q613) :); (@Hom.rich_image _ _ _ this _ _ _ _ q110 q120 q415 _ q614 :)
     exact @q616)

namespace Cover

variable (a : Cover W X X') (b : Cover W Y Y')

/-- The bundle. -/
def label : W.modified.Bundle X X' := a

theorem legal_label : Legal (@label G _ C _ H _ t W) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HPrime → HX.Obj H), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Cover W (x i) (x_1 i)), Plot x_2 → Plot fun i => label (x_2 i) from fun I =>
    plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun I X hX X' hX' a ha => (?_ : Plot fun i => label (a i))
  exact ha

theorem prod_label : (a.label ×ᵥ b.label) = (a.prod b).label := rfl

theorem mark_label (U : X.Sub) :
    a.label.mark U = a.root.mark U + a.gain U := rfl

theorem red_label (p : HPrime) (U : X.Sub) :
    a.label.red p U = (a.way p).send (a.root.red p U) := rfl

theorem arrow {f g f'} (h : a.root.Arrow b.root f g)
    (hp : a.Passes b g f') : a.label.Arrow b.label f f' := ⟨_,h,hp⟩

theorem arrow_label {f f'} :
    a.label.Arrow b.label f f' ↔ ∃ g, a.root.Arrow b.root f g ∧ a.Passes b g f' := Iff.rfl

theorem exists_label (a : W.modified.Bundle X X') :
    ∃ c : Cover W X X', a = c.label := ⟨a,rfl⟩

end Cover
end Curve
end OAI.NumberTheory.RankCircuits.Square
