-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Scorecard
public import OAI.NumberTheory.EllipticRank.SAM.Decouple

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Keys Flag
variable {c : Clock G} {I D A : NSA.Obj.{0}} {X Z : C.Obj}
variable {m k : ℕˢ} [G.Small (HFin k)]

namespace Site

variable (s : Site c V)

abbrev PathSeed := Trail c.t s.J
abbrev Chip := s.PathSeed ×ᵢ c.Time
abbrev Book := Deck c.q s.Chip
abbrev Trip := s.Book ×ᵢ s.I

theorem book_slim : Slim c s.Book := by
  have t : Budget s.PathSeed ((c.q:ℝˢ)^2) :=
    (s.tiny.prod (tiny_bit c)).deck (by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q3 : (Hy ℝ) := hnatCast (Clock.q c)
                                         let q4 : (Hy ℝ) := hnatCast (Clock.t c)
                                         let q5 := q3 * q4
                                         let q6 := q3 ^ 2
                                         have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                         let q10 := Tropic.Step.one q9
                                         have q12 := fun (q7 : Tropic.Good q9 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                         let q13 : (Hy ℝ) := hnatCast c.L
                                         let q14 : (Hy ℝ) := hnatCast c.g
                                         let q15 := q13 * q14
                                         let q16 := Tropic.Op.sub q9 q14 q13
                                         let q17 : (Tropic.Basis q9) := { base := 25, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => q3) (Tropic.fork q9 2 (fun h => q4) (Tropic.fork q9 3 (fun h => q5)
                                                                            fun h => q6))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => q13) (Tropic.fork q9 6 (fun h => q14) fun h => q15)) (Tropic.fork q9 8 (fun h =>
                                           Tropic.Step.cost q9 q13) (Tropic.fork q9 9 (fun h => Tropic.Op.sub q9 q4 q15) fun h => q16))) }
                                         have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q17 0 q10 25 rfl rfl)
                                         let q19 := Tropic.Step.two q9
                                         have q21 := Tropic.Mag.ofUnit q9 q17 q13 (Tropic.Pack.spot (Nat.pow 25 0)) q18
                                         have q23 := @Iff.mp _ (¬Tropic.Cmp q9 q13 q3 q10) (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))
                                         have q24 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q17 1 q3 25 rfl rfl) _ _ (Tropic.spot_intro q9 q17 4 q6 25 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q23)
                                         have q25 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q24)
                                         have q28 := fun (q26 : Tropic.Good q9 false false q6) => Tropic.Step.cmp_z _ _ _ _ q23 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q3 q6 1 rfl) q26)
                                         have q31 := @Iff.mp _ (¬Tropic.Cmp q9 q19 q13 q10) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                         have q32 := @Iff.mp _ (¬Tropic.Cmp q9 q19 q14 q10) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                         have q33 := Tropic.Step.prod_nz q9 q13 q14 q15 rfl (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q32)
                                         have q34 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q17 5 q13 25 rfl rfl) _ _ (Tropic.spot_intro q9 q17 6 q14 25 rfl rfl) _ _ (Tropic.spot_intro q9 q17 7 q15 25 rfl rfl) rfl q33
                                         have q35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q17 8 _ 25 rfl rfl) (Tropic.Mag.rootMark q9 q13)
                                         have q36 := Tropic.Mag.ofUnit _ _ q13 _ q34
                                         have q37 := Tropic.Mag.times _ _ _ _ q35 2
                                         have q40 := Tropic.spot_intro q9 q17 9 (Tropic.Op.sub q9 q4 q15) 25 rfl rfl
                                         have q41 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q4 q15) (@Clock.t_trigger G c))
                                         have q56 := @Iff.mp _ (Tropic.Good q9 true true q16) (Tropic.Op.leSub q9 q14 q13) (@And.right _ _ (@Clock.g_trigger G c))
                                         have q57 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q17 10 q16 25 rfl rfl) q56
                                         have q62 := fun (q60 : Tropic.Good q9 true true q14) => have q61 := (Tropic.Step.sign_zero q9 q14 (trop_hnatCast c.g) q60 :); (Tropic.Step.cmp_z _ _ _ _ q32 q61 :)
                                         have q64 := fun (q54 : ¬Tropic.Cmp q9 q19 q14 q13) => have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q17 5 q13 25 rfl rfl) q54 :); have q58 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q17 _ q14 _
                                           (@Tropic.Lin.radd q9 q17 q16 _ (@Tropic.spot_intro q9 q17 10 q16 25 rfl rfl) q13 _ (Tropic.spot_intro q9 q17 5 q13 25 rfl rfl) q14 _ (Tropic.spot_intro q9 q17 6 q14 25 rfl rfl)
                                           (@Tropic.Op.subRow q9 q14 q13))) _ q58 :); (Tropic.Lin.finish q9 q17 true q14 true (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q9 q17 6 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))
                                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) q59 0
                                                                                         (@Tropic.checked q9 q17 _ 25 rfl rfl) q62 :)
                                         have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 6 q14 25 rfl rfl) _ _ (Tropic.spot_intro q9 q17 5 q13 25 rfl rfl) (Classical.byContradiction q64) (Tropic.Step.cmp_z _ _ _ _ q32)
                                           (Tropic.Mag.twoMark q9 q13)
                                         have q68 := Tropic.checked q9 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) 2))
                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 25 6))))))))) 25 rfl rfl
                                         have q70 := fun (q1 : ¬Grow 2 q5 q6) => have q20 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q17 1 q3 25 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q4 25 rfl rfl) _ _
                                           (Tropic.spot_intro q9 q17 3 q5 25 rfl rfl) rfl (Tropic.Step.cmp_z q9 q19 q5 q6 q1) :); have q22 := (Tropic.Mag.ofUnit _ _ q13 _ q20 :); have q29 := (Tropic.Mag.strong _ _ q13 q19 _ _
                                           (Tropic.spot_intro q9 q17 4 q6 25 rfl rfl) _ _ (Tropic.spot_intro q9 q17 3 q5 25 rfl rfl) q1 q28 :); have q30 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q22) _
                                           (Tropic.Mag.plus _ _ _ _ q25 _ q29) :); have q47 := (fun (q44 : Tropic.Good q9 true true q4) => have q45 := (Tropic.Step.sign_zero q9 q4 (trop_hnatCast (Clock.t c)) q44 :);
                                           (Tropic.Step.cmp_z q9 q19 q5 q6 q1 (Tropic.Step.prod_right q9 q3 q4 q5 rfl q45) :) :); have q49 := (fun (q38 : ¬Tropic.Cmp q9 q19 q4 q15) => have q39 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                           (Tropic.spot_intro q9 q17 7 q15 25 rfl rfl) q38 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q39 (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 25 9))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q40 q41) :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q17 _ q4 _ (@Tropic.Lin.radd q9 q17 _ _
                                           (@Tropic.spot_intro q9 q17 9 _ 25 rfl rfl) q15 _ (Tropic.spot_intro q9 q17 7 q15 25 rfl rfl) q4 _ (Tropic.spot_intro q9 q17 2 q4 25 rfl rfl) (@Tropic.Op.subRow q9 q4 q15))) _ q42 :);
                                           (Tropic.Lin.finish q9 q17 true q4 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q9 q17 2 q4 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 25 9))))) q43 0 (@Tropic.checked q9 q17 _ 25 rfl rfl) q47 :) :); have q52 := (fun (q50 : Tropic.Good q9 false false q4) => Tropic.Step.cmp_z q9 q19 q5 q6 q1
                                           (Tropic.Step.prod_right q9 q3 q4 q5 rfl q50) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 2 q4 25 rfl rfl) _ _ (Tropic.spot_intro q9 q17 7 q15 25 rfl rfl)
                                           (Classical.byContradiction q49) q52 (Tropic.Mag.twoMark q9 q13) :); have q66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q17 q13 _ (@Tropic.Mag.weak q9 q17 q13 q19 q13 _
                                           (Tropic.spot_intro q9 q17 5 q13 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 8 _ 25 rfl rfl) (@Tropic.Step.cost_lb q9 q13) (Tropic.Step.cmp_z _ _ _ _ q31) (@Tropic.Mag.twoMark q9 q13)) 2) _
                                           (Tropic.Mag.plus _ _ _ _ q53 _ q65) :); have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) _ q66 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q9 q17 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q3 25 rfl rfl) q23 q12 _ (Tropic.Mag.plus _ _ _ _ q30 _ q67) q68 :); (Tropic.Mag.finish _ _ q69 :)
                                         exact Classical.byContradiction q70))
  exact (t.prod ((tiny_N c).mono (by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      have q7 := fun (q3 : Tropic.Good q5 false false (hnatCast (Clock.q c) ^ 2)) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))) (@Iff.mp _ _
                                        (@Tropic.Step.pow_zero_link q5 _ _ 1 rfl) q3)
                                      let q8 := Tropic.Step.two q5
                                      have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (hnatCast (Clock.q c)) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                      have q10 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 2) (Tropic.fork q5 1 (fun h => hnatCast (Clock.q c)) fun h => Tropic.Step.one q5) }) 1 (hnatCast
                                        (Clock.q c)) 9 rfl rfl
                                      have q11 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 2) (Tropic.fork q5 1 (fun h => hnatCast (Clock.q c)) fun h => Tropic.Step.one q5) }) 0 (hnatCast
                                        (Clock.q c) ^ 2) 9 rfl rfl
                                      have q12 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (hnatCast (Clock.q c) ^ 2)
                                      have q13 := Tropic.Mag.ofPow _ _ _ _ q10 _ _ q11 _ q12 (Tropic.Step.cmp_z _ _ _ _ q9)
                                      have q14 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q13)
                                      have q17 := fun (q15 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q15)
                                      have q18 := Tropic.Mag.strong _ _ q8 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 9 rfl rfl) _ _ q10 q9 q17
                                      have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 2 _ 9 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q14 _ q18)
                                      have q20 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 2) (Tropic.fork q5 1 (fun h => hnatCast (Clock.q c)) fun h => Tropic.Step.one q5) })
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                      have q22 := fun (q1 : ¬Grow (OfNat.ofNat (nat_lit 2)) (hnatCast (Clock.q c)) (HPow.hPow (α := Hy ℝ) (hnatCast (Clock.q c)) (OfNat.ofNat (nat_lit 2)))) =>
                                        have q21 := (Tropic.Mag.forceOut _ _ _ q8 _ _ q11 _ _ q10 q1 q7 _ q19 q20 :); (Tropic.Mag.finish _ _ q21 :)
                                      exact Classical.byContradiction q22)))).deck (by (set_option backward.isDefEq.respectTransparency false in
                                                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                        let q3 : (Hy ℝ) := hnatCast (Clock.q c)
                                                                                        let q4 := q3 ^ 2
                                                                                        let q5 := q4 * q3
                                                                                        let q6 := q3 ^ 4
                                                                                        have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                        let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                                        let q10 := Tropic.Step.two q9
                                                                                        let q11 := Tropic.Step.one q9
                                                                                        have q12 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q3 q11) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                                                        have q14 := fun (q7 : Tropic.Good q9 false false q6) => have q13 := (@Iff.mp (Tropic.Good q9 false false q6) (Tropic.Good q9 false false q3)
                                                                                          (Tropic.Step.pow_zero_link q9 q3 q6 3 rfl) q7 :); (Tropic.Step.cmp_z _ _ _ _ q12 q13 :)
                                                                                        let q15 : (Tropic.Basis q9) := { base := 17, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q6) fun h => q5) (Tropic.fork q9 2 (fun h => q11)
                                                                                          (Tropic.fork q9 3 (fun h => q3) fun h => q4)) }
                                                                                        have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q15 2 q11 17 rfl rfl)
                                                                                        have q17 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q15 3 q3 17 rfl rfl) _ _ (Tropic.spot_intro q9 q15 4 q4 17 rfl rfl) _ (@Eq.refl (NSA.Obj.El
                                                                                          (fixed ℝ)) q4) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                                                        have q18 := Tropic.Mag.ofUnit q9 q15 q10 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 17 4)))) q17
                                                                                        have q19 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q16) _ q18
                                                                                        have q22 := fun (q20 : Tropic.Good q9 false false q4) => Tropic.Step.cmp_z _ _ _ _ q12 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q3 q4 1 (@Eq.refl
                                                                                          (NSA.Obj.El (fixed ℝ)) q4)) q20)
                                                                                        have q23 := Tropic.Step.prod_nz q9 q4 q3 q5 rfl q22 (Tropic.Step.cmp_z _ _ _ _ q12)
                                                                                        have q24 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q15 4 q4 17 rfl rfl) _ _ (Tropic.spot_intro q9 q15 3 q3 17 rfl rfl) _ _
                                                                                          (Tropic.spot_intro q9 q15 1 q5 17 rfl rfl) rfl q23
                                                                                        have q25 := Tropic.Mag.ofUnit _ _ q10 _ (@Tropic.Mag.negUnit q9 q15 _ (@Tropic.Mag.ofPow q9 q15 q3 _ (Tropic.spot_intro q9 q15 3 q3 17 rfl rfl) q6 _
                                                                                          (@Tropic.spot_intro q9 q15 0 q6 17 rfl rfl) 4 rfl (Tropic.Step.cmp_z _ _ _ _ q12)))
                                                                                        have q28 := fun (q26 : Tropic.Good q9 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q26)
                                                                                        have q29 := Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q9 q15 2 q11 17 rfl rfl) _ _ (Tropic.spot_intro q9 q15 3 q3 17 rfl rfl) q12 q28
                                                                                        have q30 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q24) _ (Tropic.Mag.plus _ _ _ _ q25 _ q29)
                                                                                        have q31 := Tropic.checked q9 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                          (Nat.pow 17 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                          (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 3)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Pack.plus
                                                                                          (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))))) 17 rfl rfl
                                                                                        have q33 := fun (q1 : ¬Grow 2 q5 q6) => have q32 := (Tropic.Mag.forceOut _ _ _ q10 _ _ (Tropic.spot_intro q9 q15 0 q6 17 rfl rfl) _ _
                                                                                          (Tropic.spot_intro q9 q15 1 q5 17 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q19 _ q30) q31 :); (Tropic.Mag.finish _ _ q32 :)
                                                                                        exact Classical.byContradiction q33))

theorem trip_slim : Slim c s.Trip := s.book_slim.prod s.slim

instance : Testable (Trail c.t s.J) := (s.slim_trail (by (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q3 : (Hy ℝ) := hnatCast (Clock.t c)
                                                          let q4 : (Hy ℝ) := hnatCast (Clock.q c) ^ 3
                                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                          have q9 := fun (q5 : Tropic.Good q7 false false (Tropic.Step.one q7)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                                          let q10 : (Hy ℝ) := hnatCast c.L
                                                          let q11 : (Hy ℝ) := hnatCast c.g
                                                          let q12 : (Tropic.Basis q7) := { base := 29, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => hnatCast (Clock.q c))
                                                                                             (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q3) fun h => q10))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q11) fun h =>
                                                            q10 * q11) (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 q10) (Tropic.fork q7 8 (fun h => Tropic.Op.sub q7 q3 (q10 * q11)) fun h => Tropic.Op.sub q7 q11 q10))) }
                                                          have q13 := Tropic.spot_intro q7 q12 0 (Tropic.Step.one q7) 29 rfl rfl
                                                          have q14 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.ofOne _ _ _ q13)
                                                          have q15 := Tropic.spot_intro q7 q12 1 (hnatCast (Clock.q c)) 29 rfl rfl
                                                          have q16 := @Iff.mp _ (¬Tropic.Cmp q7 q10 (hnatCast (Clock.q c)) (Tropic.Step.one q7)) (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))
                                                          have q17 := Tropic.Mag.ofPow _ _ _ _ q15 _ _ (Tropic.spot_intro q7 q12 2 q4 29 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q16)
                                                          have q18 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q17)
                                                          have q19 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q14 3) _ q18
                                                          have q22 := fun (q20 : Tropic.Good q7 false false q4) => Tropic.Step.cmp_z _ _ _ _ q16 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q4 2 rfl) q20)
                                                          let q23 := Tropic.Step.two q7
                                                          have q25 := Tropic.spot_intro q7 q12 6 (q10 * q11) 29 rfl rfl
                                                          have q26 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q10 (Tropic.Step.one q7)) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                                          have q27 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q11 (Tropic.Step.one q7)) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                                          have q28 := Tropic.Step.prod_nz q7 q10 q11 (q10 * q11) rfl (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Step.cmp_z _ _ _ _ q27)
                                                          have q29 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q12 4 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 5 q11 29 rfl rfl) _ _ q25 rfl q28
                                                          have q30 := Tropic.Mag.ofUnit _ _ q10 _ q29
                                                          have q32 := Tropic.spot_intro q7 q12 7 (Tropic.Step.cost q7 q10) 29 rfl rfl
                                                          have q33 := Tropic.Mag.marked _ _ _ _ _ q32 (Tropic.Mag.rootMark q7 q10)
                                                          have q34 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q33 2) _ (@Tropic.Mag.times q7 q12 q10 _ (@Tropic.Mag.weak q7 q12 q10 q23 q10 _
                                                            (Tropic.spot_intro q7 q12 4 q10 29 rfl rfl) _ _ q32 (@Tropic.Step.cost_lb q7 q10) (Tropic.Step.cmp_z _ _ _ _ q26) (@Tropic.Mag.twoMark q7 q10)) 2)
                                                          have q36 := Tropic.spot_intro q7 q12 8 (Tropic.Op.sub q7 q3 (q10 * q11)) 29 rfl rfl
                                                          have q37 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q3 _) (@Clock.t_trigger G c))
                                                          have q48 := Tropic.spot_intro q7 q12 9 (Tropic.Op.sub q7 q11 q10) 29 rfl rfl
                                                          have q49 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q11 q10)) (Tropic.Op.leSub q7 q11 q10) (@And.right _ _ (@Clock.g_trigger G c))
                                                          have q54 := fun (q52 : Tropic.Good q7 true true q11) => have q53 := (Tropic.Step.sign_zero q7 q11 (trop_hnatCast c.g) q52 :); (Tropic.Step.cmp_z _ _ _ _ q27 q53 :)
                                                          have q56 := fun (q46 : ¬Tropic.Cmp q7 q23 q11 q10) => have q47 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q12 4 q10 29 rfl rfl) q46 :);
                                                            have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))
                                                            (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q48 q49) :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q12 _ q11 _ (@Tropic.Lin.radd q7 q12 _ _
                                                            (@Tropic.spot_intro q7 q12 9 _ 29 rfl rfl) q10 _ (Tropic.spot_intro q7 q12 4 q10 29 rfl rfl) q11 _ (Tropic.spot_intro q7 q12 5 q11 29 rfl rfl)
                                                            (@Tropic.Op.subRow q7 q11 q10))) _ q50 :); (Tropic.Lin.finish q7 q12 true q11 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q7 q12 5 q11 29 rfl rfl) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
                                                                                                          (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
                                                                                                          (Tropic.Pack.spot (Nat.pow 29 9))))) q51 0 (@Tropic.checked q7 q12 _ 29 rfl rfl) q54 :)
                                                          have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 5 q11 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 q10 29 rfl rfl) (Classical.byContradiction q56)
                                                            (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q7 q10)
                                                          have q60 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 29 1)) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))))
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 29 0)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))))))) 29 rfl rfl
                                                          have q62 := fun (q1 : ¬Grow 2 q3 q4) => have q24 := (Tropic.Mag.strong _ _ q10 q23 _ _ (Tropic.spot_intro q7 q12 2 q4 29 rfl rfl) _ _
                                                            (Tropic.spot_intro q7 q12 3 q3 29 rfl rfl) q1 q22 :); have q31 := (Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q24 _ q30) :); have q42 := (fun
                                                            (q40 : Tropic.Good q7 true true q3) => have q41 := (Tropic.Step.sign_zero q7 q3 (trop_hnatCast (Clock.t c)) q40 :); (Tropic.Step.cmp_z q7 q23 q3 q4 q1 q41 :) :); have q44 := (fun
                                                            (q35 : ¬Tropic.Cmp q7 q23 q3 (q10 * q11)) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))
                                                            (Tropic.Lin.ofSmall _ _ true _ true _ _ q25 q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q36 q37) :);
                                                            have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q12 _ q3 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 8 _ 29 rfl rfl) _ _ q25 q3 _
                                                            (Tropic.spot_intro q7 q12 3 q3 29 rfl rfl) (@Tropic.Op.subRow q7 q3 _))) _ q38 :); (Tropic.Lin.finish q7 q12 true q3 true (Tropic.Pack.spot (Nat.pow 29 3))
                                                            (Tropic.spot_intro q7 q12 3 q3 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 6)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 29 8))))) q39 0 (@Tropic.checked q7 q12 _ 29 rfl rfl) q42 :) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 3 q3 29 rfl rfl) _ _ q25
                                                            (Classical.byContradiction q44) (Tropic.Step.cmp_z q7 q23 q3 q4 q1) (Tropic.Mag.twoMark q7 q10) :); have q58 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q12 q10 _
                                                            (@Tropic.Mag.strong q7 q12 q10 q10 _ _ q13 _ _ q15 q16 q9) 2) _ (Tropic.Mag.plus _ _ _ _ q45 _ q57) :); have q59 := (Tropic.Mag.plus _ _ _ _ q31 _
                                                            (Tropic.Mag.plus _ _ _ _ q34 _ q58) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q15 q16 q9 _ q59 q60 :); (Tropic.Mag.finish _ _ q61 :)
                                                          exact Classical.byContradiction q62))).testable
instance : Testable (Deck c.t s.J) := deck_test s.tiny.slim (by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                 let q3 : (Hy ℝ) := hnatCast (Clock.t c)
                                                                 let q4 : (Hy ℝ) := hnatCast (Clock.q c) ^ 6
                                                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                 have q9 := fun (q5 : Tropic.Good q7 false false (Tropic.Step.one q7)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                                                 let q10 : (Hy ℝ) := hnatCast c.L
                                                                 let q11 : (Hy ℝ) := hnatCast c.g
                                                                 let q12 : (Tropic.Basis q7) := { base := 41, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => hnatCast (Clock.q c))
                                                                                                    (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q3) fun h => q10))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q11) fun h =>
                                                                   q10 * q11) (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 q10) (Tropic.fork q7 8 (fun h => Tropic.Op.sub q7 q3 (q10 * q11)) fun h => Tropic.Op.sub q7 q11 q10))) }
                                                                 have q13 := Tropic.spot_intro q7 q12 0 (Tropic.Step.one q7) 41 rfl rfl
                                                                 have q14 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.ofOne _ _ _ q13)
                                                                 have q15 := Tropic.spot_intro q7 q12 1 (hnatCast (Clock.q c)) 41 rfl rfl
                                                                 have q16 := @Iff.mp _ (¬Tropic.Cmp q7 q10 (hnatCast (Clock.q c)) (Tropic.Step.one q7)) (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))
                                                                 have q17 := Tropic.Mag.ofPow _ _ _ _ q15 _ _ (Tropic.spot_intro q7 q12 2 q4 41 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q16)
                                                                 have q18 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q17)
                                                                 have q19 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q14 6) _ q18
                                                                 have q22 := fun (q20 : Tropic.Good q7 false false q4) => Tropic.Step.cmp_z _ _ _ _ q16 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q4 5 rfl) q20)
                                                                 let q23 := Tropic.Step.two q7
                                                                 have q25 := Tropic.spot_intro q7 q12 6 (q10 * q11) 41 rfl rfl
                                                                 have q26 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q10 (Tropic.Step.one q7)) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                                                 have q27 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q11 (Tropic.Step.one q7)) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                                                 have q28 := Tropic.Step.prod_nz q7 q10 q11 (q10 * q11) rfl (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Step.cmp_z _ _ _ _ q27)
                                                                 have q29 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q12 4 q10 41 rfl rfl) _ _ (Tropic.spot_intro q7 q12 5 q11 41 rfl rfl) _ _ q25 rfl q28
                                                                 have q30 := Tropic.Mag.ofUnit _ _ q10 _ q29
                                                                 have q32 := Tropic.spot_intro q7 q12 7 (Tropic.Step.cost q7 q10) 41 rfl rfl
                                                                 have q33 := Tropic.Mag.marked _ _ _ _ _ q32 (Tropic.Mag.rootMark q7 q10)
                                                                 have q34 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q33 2) _ (@Tropic.Mag.times q7 q12 q10 _ (@Tropic.Mag.weak q7 q12 q10 q23 q10 _
                                                                   (Tropic.spot_intro q7 q12 4 q10 41 rfl rfl) _ _ q32 (@Tropic.Step.cost_lb q7 q10) (Tropic.Step.cmp_z _ _ _ _ q26) (@Tropic.Mag.twoMark q7 q10)) 2)
                                                                 have q36 := Tropic.spot_intro q7 q12 8 (Tropic.Op.sub q7 q3 (q10 * q11)) 41 rfl rfl
                                                                 have q37 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q3 _) (@Clock.t_trigger G c))
                                                                 have q48 := Tropic.spot_intro q7 q12 9 (Tropic.Op.sub q7 q11 q10) 41 rfl rfl
                                                                 have q49 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q11 q10)) (Tropic.Op.leSub q7 q11 q10) (@And.right _ _ (@Clock.g_trigger G c))
                                                                 have q54 := fun (q52 : Tropic.Good q7 true true q11) => have q53 := (Tropic.Step.sign_zero q7 q11 (trop_hnatCast c.g) q52 :); (Tropic.Step.cmp_z _ _ _ _ q27 q53 :)
                                                                 have q56 := fun (q46 : ¬Tropic.Cmp q7 q23 q11 q10) => have q47 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q12 4 q10 41 rfl rfl) q46 :);
                                                                   have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9)))
                                                                   (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q48 q49) :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q12 _ q11 _ (@Tropic.Lin.radd q7 q12 _ _
                                                                   (@Tropic.spot_intro q7 q12 9 _ 41 rfl rfl) q10 _ (Tropic.spot_intro q7 q12 4 q10 41 rfl rfl) q11 _ (Tropic.spot_intro q7 q12 5 q11 41 rfl rfl)
                                                                   (@Tropic.Op.subRow q7 q11 q10))) _ q50 :); (Tropic.Lin.finish q7 q12 true q11 true (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.spot_intro q7 q12 5 q11 41 rfl rfl)
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.spot (Nat.pow 41 4)))
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) q51 0 (@Tropic.checked q7 q12 _ 41 rfl rfl) q54 :)
                                                                 have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 5 q11 41 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 q10 41 rfl rfl) (Classical.byContradiction q56)
                                                                   (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q7 q10)
                                                                 have q60 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 0)) 6) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                   (Nat.pow 41 1)) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 41 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))) 2) (Tropic.Pack.times
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) 5) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 41 5))))))))) 41 rfl rfl
                                                                 have q62 := fun (q1 : ¬Grow 2 q3 q4) => have q24 := (Tropic.Mag.strong _ _ q10 q23 _ _ (Tropic.spot_intro q7 q12 2 q4 41 rfl rfl) _ _
                                                                   (Tropic.spot_intro q7 q12 3 q3 41 rfl rfl) q1 q22 :); have q31 := (Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q24 _ q30) :); have q42 := (fun
                                                                   (q40 : Tropic.Good q7 true true q3) => have q41 := (Tropic.Step.sign_zero q7 q3 (trop_hnatCast (Clock.t c)) q40 :); (Tropic.Step.cmp_z q7 q23 q3 q4 q1 q41 :) :);
                                                                   have q44 := (fun (q35 : ¬Tropic.Cmp q7 q23 q3 (q10 * q11)) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))
                                                                   (Tropic.Lin.ofSmall _ _ true _ true _ _ q25 q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q36 q37) :);
                                                                   have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q12 _ q3 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 8 _ 41 rfl rfl) _ _ q25 q3 _
                                                                   (Tropic.spot_intro q7 q12 3 q3 41 rfl rfl) (@Tropic.Op.subRow q7 q3 _))) _ q38 :); (Tropic.Lin.finish q7 q12 true q3 true (Tropic.Pack.spot (Nat.pow 41 3))
                                                                   (Tropic.spot_intro q7 q12 3 q3 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 6)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 41 8))))) q39 0 (@Tropic.checked q7 q12 _ 41 rfl rfl) q42 :) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 3 q3 41 rfl rfl) _ _ q25
                                                                   (Classical.byContradiction q44) (Tropic.Step.cmp_z q7 q23 q3 q4 q1) (Tropic.Mag.twoMark q7 q10) :); have q58 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q12 q10 _
                                                                   (@Tropic.Mag.strong q7 q12 q10 q10 _ _ q13 _ _ q15 q16 q9) 5) _ (Tropic.Mag.plus _ _ _ _ q45 _ q57) :); have q59 := (Tropic.Mag.plus _ _ _ _ q31 _
                                                                   (Tropic.Mag.plus _ _ _ _ q34 _ q58) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q15 q16 q9 _ q59 q60 :); (Tropic.Mag.finish _ _ q61 :)
                                                                 exact Classical.byContradiction q62))
instance : Testable s.Book := s.book_slim.testable

/-- Stack trial blocks per walk with fresh tremolos. Use reverse segments,
so in analysis we can walk from current vertex toward previous. -/
structure March (T : s.I ⟶ᵢ Choir I D m) where
  g : Net s.I s.Chip
  back (h) : g h = hsymm (walk s.p (ifst h) c.t)
  path : s.Trip ⟶ᵢ Setlist c.q I D m
  leg (w) (j) : path w j =
    tremolo (T (Path.route g (ifst w) (hval j+1) (isnd w))) (isnd (ifst w j))
  out : s.Trip ⟶ᵢ Choir I D (c.q*m)
  piled (w) : out w = stack (path w)

set_option maxHeartbeats 4000000 in
theorem march (T) : Nonempty (s.March (m:=m) (I:=I) (D:=D) T) := by
  obtain ⟨g,back⟩ : ∃ g : Net s.I s.Chip, ∀ h, g h = hsymm (walk s.p (ifst h) c.t) := by
    (suffices q0 : ∀ (capture : ℕ) (capture_1 : Type) (capture_2 : ℕ) (capture_3 : Type)
       (capture_4 : capture_1 → capture_3 ≃ capture_3), ∃ (g : (Fin capture → capture_1 × Bool) × Fin capture_2 → capture_3 ≃ capture_3), ∀ (h : (Fin capture → capture_1 × Bool) × Fin capture_2), g h = Equiv.symm (Path.follow
       (Path.stepK capture_4) h.1 capture) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := GermKit.U.standard Type
        let q24 := Hop s.J
        let q80 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q6 Transfer.Prog.empty s.I) q24) (Clock.t c)
        have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 (Clock.t c) q2) => have q107 := (fun (q4 : ShelfModel.Sample → Type) (q5 : NSA.Rep q1 s.J q4) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ s.J _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q105 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : NSA.Rep q1 (Clock.N c) q7) => have q103 := (fun
          (q9 : ShelfModel.Sample → Type) (q10 : NSA.Rep q1 s.I q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ s.I _ q9 (@Transfer.Prog.models_empty q1) q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ s.I _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm s.I) _ (fun i => q9 i ≃ q9 i) q11 q14 :);
          have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q101 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → q4 (q17.run i) → q9 (q17.run i) ≃ q9 (q17.run i))
          (q19 : NSA.Rep q17.stage s.p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin (Clock.t c)) _ (fun i => Fin (q2 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx q1 _ _ _ q2 q3 q17))) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ s.J _ (fun i => q4 (q17.run i))
          (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q5 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q21 (@Transfer.tr_std q17.stage Type Bool) :);
          have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i => q4 (q17.run i) × Bool) q20 q23 :);
          have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (PathSeed s) _ (fun i => Fin (q2 (q17.run i)) → q4 (q17.run i) × Bool)
          (@Transfer.Prog.models_empty q17.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Clock.Time c) _ (fun i => Fin (q7 (q17.run i))) q27 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx q1 _ _ _ q7 q8 q17))) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Chip s) _ (fun i => (Fin (q2 (q17.run i)) → q4 (q17.run i) × Bool) × Fin (q7 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) q29 :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ s.I _ (fun i => q9 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q10 q17) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ s.I _
          (fun i => q9 (q17.run i)) q31 (Rep.reidx q10 q17) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm s.I) _ (fun i => q9
          (q17.run i) ≃ q9 (q17.run i)) q30 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q95 := (fun (q36 : NSA.Obj.El (Net s.I (Chip s))) (q37 : Reidx q17.stage)
          (q38 : (i : ShelfModel.Sample) → (Fin (q2 (q17.run (q37.run i))) → q4 (q17.run (q37.run i)) × Bool) × Fin (q7 (q17.run (q37.run i))) → q9 (q17.run (q37.run i)) ≃ q9 (q17.run (q37.run i))) (q39 : NSA.Rep q37.stage q36 q38) =>
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.t c) _ (fun i => q2 (q17.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q3 q17) q37) :);
          have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin (Clock.t c)) _ (fun i => Fin (q2 (q17.run (q37.run i))))
          (@Transfer.Prog.models_empty q37.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ s.J _ (fun i => q4 (q17.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q5 q17) q37) :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q43 (@Transfer.tr_std q37.stage Type Bool) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q44 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i => q4 (q17.run (q37.run i)) × Bool) q42 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :);
          have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (PathSeed s) _ (fun i => Fin (q2 (q17.run (q37.run i))) → q4 (q17.run (q37.run i)) × Bool) (@Transfer.Prog.models_empty q37.stage) q47 :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q7 (q17.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q8 q17) q37) :);
          have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Clock.Time c) _ (fun i => Fin (q7 (q17.run (q37.run i)))) q48 q50 :);
          have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q51 :); have q93 := (fun (q53 : NSA.Obj.El (Chip s)) (q54 : Reidx q37.stage) (q55 : (i : ShelfModel.Sample) → (Fin (q2 (q17.run (q37.run (q54.run i)))) → q4
          (q17.run (q37.run (q54.run i))) × Bool) × Fin (q7 (q17.run (q37.run (q54.run i))))) (q56 : NSA.Rep q54.stage q53 q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin (Clock.t c)) _ (fun i => Fin (q2 (q17.run
          (q37.run (q54.run i))))) (@Transfer.Prog.models_empty q54.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
          (Rep.reidx q3 q17) q37) q54))) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ s.J _ (fun i => q4 (q17.run (q37.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q17) q37) q54) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q58 (@Transfer.tr_std q54.stage Type Bool) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i => q4 (q17.run (q37.run (q54.run i))) × Bool) q57 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (PathSeed s) _ (fun i => Fin (q2 (q17.run (q37.run (q54.run i)))) → q4 (q17.run (q37.run (q54.run i))) × Bool)
          (@Transfer.Prog.models_empty q54.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Clock.Time c) _ (fun i => Fin (q7 (q17.run (q37.run (q54.run i))))) q63 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q8 q17) q37) q54))) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Chip s) _ (fun i => (Fin (q2 (q17.run (q37.run (q54.run i)))) → q4 (q17.run (q37.run (q54.run i))) × Bool) × Fin (q7 (q17.run (q37.run
          (q54.run i))))) (@Transfer.Prog.models_empty q54.stage) q65 :); have q67 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q17) q37) q54 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ s.I _ (fun i => q9 (q17.run (q37.run
          (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ s.I _ (fun i => q9 (q17.run (q37.run (q54.run i)))) q68 q67 :); have q70 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm s.I) _ (fun i => q9 (q17.run (q37.run (q54.run i))) ≃ q9 (q17.run (q37.run (q54.run i)))) q66 q70 :);
          have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Chip s) (HPerm s.I)) _ q36 _ (fun i => q38 (q54.run i)) q71 (@Rep.reidx _ _ _ q36 q38 q39 q54) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
          (Chip s) _ q53 _ q55 q72 q56 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Chip s) (HPerm s.I) q36 q53) _ q73 :); let q75 := (walk s.p (ifst q53) (Clock.t c) :); have q76 := (@Path.route._proof_1 s.I q24
          (Clock.t c) (Path.stay s.p) (ifst q53) (Clock.t c) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@Path.stay._proof_1 s.I s.J s.p) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q68
          (Rep.reidx (Rep.reidx (Rep.reidx q5 q17) q37) q54)) (@Rep.reidx _ _ _ s.p _ (@Rep.reidx _ _ _ s.p q18 q19 q37) q54)) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i => q4 (q17.run (q37.run
          (q54.run i))) × Bool) q68 q60 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.t c) _ (fun i => q2 (q17.run (q37.run (q54.run i)))) q78 (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q37) q54) :);
          have q81 := (@Transfer.Prog.models_push q54.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net s.I q24) q80 (Path.stay s.p) (fun i => ⟨⟨⟨PUnit.unit, q9 (q17.run (q37.run
          (q54.run i)))⟩, q4 (q17.run (q37.run (q54.run i))) × Bool⟩, q2 (q17.run (q37.run (q54.run i)))⟩) (fun i => Path.stepK (q18 (q37.run (q54.run i)))) q79 q77 :); have q82 := (@ifst._proof_1 (Trail (Clock.t c) s.J)
          (Clock.Time c) q53 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Trail (Clock.t c) s.J) _ (fun i => Fin (q2 (q17.run (q37.run (q54.run i)))) → q4 (q17.run (q37.run (q54.run i))) × Bool)
          (@Transfer.Prog.models_empty q54.stage) q62 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q7 (q17.run (q37.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q8 q17) q37) q54) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Clock.Time c) _ (fun i => Fin (q7 (q17.run
          (q37.run (q54.run i))))) q83 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj (Trail (Clock.t c) s.J) (Clock.Time c)) _ q53 _ q55 q86 q56 :); have q88 := (@Transfer.Prog.models_push q54.stage
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (Deck (Clock.t c) q24) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ =>
          ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net s.I q24) q80 (Path.stay s.p)) (ifst q53) (fun i => ⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q37.run (q54.run i)))⟩, q4 (q17.run (q37.run (q54.run i))) × Bool⟩, q2 (q17.run (q37.run (q54.run i)))⟩, Path.stepK
          (q18 (q37.run (q54.run i)))⟩) (fun i => (q55 i).1) q81 (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q87) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.t c) _ (fun i => q2 (q17.run (q37.run
          (q54.run i)))) q88 (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q37) q54) :); have q90 := (@Transfer.Prog.models_push q54.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv s.I s.I) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty s.I) s.I) q75 (fun i => ⟨⟨PUnit.unit, q9 (q17.run (q37.run (q54.run i)))⟩, q9 (q17.run (q37.run (q54.run i)))⟩)
          (fun i => Path.follow (Path.stepK (q18 (q37.run (q54.run i)))) (q55 i).1 (q2 (q17.run (q37.run (q54.run i))))) q69 (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q89) :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hsymm._proof_1 s.I s.I q75) _ q90 :); (Transfer.tr_eq _ _ (ieval q36 q53) (hsymm q75) _ _ q74 q91 :) :); (@Transfer.tr_all q37.stage (Chip s) (fun i => (Fin (q2 (q17.run (q37.run i))) → q4 (q17.run (q37.run i)) × Bool) × Fin (q7
          (q17.run (q37.run i)))) (fun h => ieval q36 h = hsymm (walk s.p (ifst h) (Clock.t c))) (fun i h => q38 i h = Equiv.symm (Path.follow (Path.stepK (q18 (q37.run i))) h.1 (q2 (q17.run (q37.run i))))) q52 q93 :) :);
          have q96 := (@Transfer.tr_ex q17.stage (Net s.I (Chip s)) (fun i => (Fin (q2 (q17.run i)) → q4 (q17.run i) × Bool) × Fin (q7 (q17.run i)) → q9 (q17.run i) ≃ q9 (q17.run i)) (fun g => ∀ (h : NSA.Obj.El (Chip s)), ieval g h = hsymm
          (walk s.p (ifst h) (Clock.t c))) (fun i g => ∀ (h : (Fin (q2 (q17.run i)) → q4 (q17.run i) × Bool) × Fin (q7 (q17.run i))), g h = Equiv.symm (Path.follow (Path.stepK (q18 i)) h.1 (q2 (q17.run i)))) q35 q95 :); have q99 := (fun
          (q97 : ShelfModel.Sample) => q0 (q2 (q17.run q97)) (q4 (q17.run q97)) (q7 (q17.run q97)) (q9 (q17.run q97)) (q18 q97) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q96 q99) :) :); (Transfer.discharge _ _
          (Net s.I s.J) _ _ q16 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 (Type 1) Type) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q109 :)
        exact Transfer.doneClose _ _ q111); intro capture capture capture capture capture); exact ⟨_,fun _ => rfl⟩
  obtain ⟨path,leg⟩ : ∃ path : s.Trip ⟶ᵢ Setlist c.q I D m, ∀ w j,
      path w j = tremolo (T (Path.route g (ifst w) (hval j+1) (isnd w))) (isnd (ifst w j)) := by
    (suffices q0 : ∀ (capture : ℕ), ∀ (x14 : ℕ), ∀ (x15 : Type), ∀ (x16 : ℕ), ∀ (x17 : Type), ∀ {x18 : ℕ}, ∀ {x19 : Type}, ∀ {x20 : Type}, ∀ (x21 : x17 → Fin x18 → ℕ → x19 × ((x20 → ℝ) → ℤ)), ∀ (x22 : (Fin x14 → x15 × Bool) × Fin x16 → x17 ≃ x17), ∀ (x23 : ℕ), @Exists
       ((Fin capture → (Fin x14 → x15 × Bool) × Fin x16) × x17 → Fin capture → Fin x18 → ℕ → x19 × ((x20 → ℝ) → ℤ)) (fun (path : (Fin capture → (Fin x14 → x15 × Bool) × Fin x16) × x17 → Fin capture → Fin x18 → ℕ → x19 × ((x20 → ℝ) → ℤ)) =>
       ∀ (w : (Fin capture → (Fin x14 → x15 × Bool) × Fin x16) × x17), ∀ (j : Fin capture), @Eq (Fin x18 → ℕ → x19 × ((x20 → ℝ) → ℤ)) (path w j) (fun (i : Fin x18) => fun (x28 : ℕ) => @Prod.mk x19 ((x20 → ℝ) → ℤ) (@Prod.fst x19
       ((x20 → ℝ) → ℤ) (@x21 (@DFunLike.coe (x17 ≃ x17) x17 (fun x => x17) _ (@Path.follow x17 ((Fin x14 → x15 × Bool) × Fin x16) capture x22 w.1 (@HAdd.hAdd ℕ ℕ ℕ _ j.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) w.2) i x28)) (fun
       (y : x20 → ℝ) => @HAdd.hAdd ℤ ℤ ℤ _ (@Prod.snd x19 ((x20 → ℝ) → ℤ) (@x21 (@DFunLike.coe (x17 ≃ x17) x17 (fun x => x17) _ (@Path.follow x17 ((Fin x14 → x15 × Bool) × Fin x16) capture x22 w.1 (@HAdd.hAdd ℕ ℕ ℕ _ j.val (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) w.2) i x28) y) (Nat.cast (w.1 j).2.val * Nat.cast (x23 - (x28 + 1)))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := GermKit.U.standard Type
        let q25 := Arr I (fixed ℝ)
        let q32 := Arr q25 (fixed ℤ)
        let q37 := Arr (fixed ℕ) (Play I D)
        let q40 := Choir I D m
        let q69 := HFin (Clock.q c)
        let q109 := Setlist (Clock.q c) I D m
        let q113 := Arr (Trip s) q109
        have q270 := fun (q1 : ShelfModel.Stage) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :); have q268 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 (Clock.q c) q2) => have q266 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : NSA.Rep q1 (Clock.t c) q4) => have q264 := (fun (q6 : ShelfModel.Sample → Type) (q7 : NSA.Rep q1 s.J q6) =>
          have q262 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : NSA.Rep q1 (Clock.N c) q9) => have q260 := (fun (q11 : ShelfModel.Sample → Type) (q12 : NSA.Rep q1 s.I q11) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q8 _ s.I _ q11 (@Transfer.Prog.models_empty q1) q12 :); have q258 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : NSA.Rep q1 m q13) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q13
          (@Transfer.Prog.models_empty q1) q14 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin m) _ (fun i => Fin (q13 i))
          (@Transfer.Prog.models_empty q1) q21 :); have q256 := (fun (q15 : ShelfModel.Sample → Type) (q16 : NSA.Rep q1 D q15) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ D _ q15 (@Transfer.Prog.models_empty q1) q16 :);
          have q254 := (fun (q17 : ShelfModel.Sample → Type) (q18 : NSA.Rep q1 I q17) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ I _ q17 (@Transfer.Prog.models_empty q1) q18 :); have q27 := (Transfer.Prog.models_push _
          (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q26 (@Transfer.tr_std q1 Type ℝ) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q25 _
          (fun i => q17 i → ℝ) (@Transfer.Prog.models_empty q1) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℤ) _ (fun i => ℤ) q29 (@Transfer.tr_std q1 Type ℤ) :); have q31 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q32 _ (fun i => (q17 i → ℝ) → ℤ) q24 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Play I D) _ (fun i => q15 i × ((q17 i → ℝ) → ℤ)) q23 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q37 _ (fun i => ℕ → q15 i × ((q17 i → ℝ) → ℤ)) q22 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q40 _ (fun i => Fin (q13 i) → ℕ → q15 i × ((q17 i → ℝ) → ℤ)) q19 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q252 := (fun
          (q43 : Reidx q1) (q44 : (i : ShelfModel.Sample) → q11 (q43.run i) → Fin (q13 (q43.run i)) → ℕ → q15 (q43.run i) × ((q17 (q43.run i) → ℝ) → ℤ)) (q45 : NSA.Rep q43.stage T q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q8 _ (HFin (Clock.t c)) _ (fun i => Fin (q4 (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx q1 _ _ _ q4 q5 q43))) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.J _ (fun i => q6 (q43.run i)) (@Transfer.Prog.models_empty q43.stage)
          (Rep.reidx q7 q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q47 (@Transfer.tr_std q43.stage Type Bool) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Hop s.J) _ (fun i => q6 (q43.run i) × Bool) q46 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (PathSeed s) _ (fun i => Fin (q4 (q43.run i)) → q6 (q43.run i) × Bool) (@Transfer.Prog.models_empty q43.stage) q51 :); have q53 := (Transfer.Prog.models_push _
          (fun ρ => Type) q8 _ (Clock.Time c) _ (fun i => Fin (q9 (q43.run i))) q52 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q43.stage)
          (@Rep.reidx q1 _ _ _ q9 q10 q43))) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Chip s) _ (fun i => (Fin (q4 (q43.run i)) → q6
          (q43.run i) × Bool) × Fin (q9 (q43.run i))) (@Transfer.Prog.models_empty q43.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.I _ (fun i => q11 (q43.run i)) (@Transfer.Prog.models_empty q43.stage)
          (Rep.reidx q12 q43) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.I _ (fun i => q11 (q43.run i)) q56 (Rep.reidx q12 q43) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q57 :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HPerm s.I) _ (fun i => q11 (q43.run i) ≃ q11 (q43.run i)) q55 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q250 := (fun
          (q61 : Reidx q43.stage) (q62 : (i : ShelfModel.Sample) → (Fin (q4 (q43.run (q61.run i))) → q6 (q43.run (q61.run i)) × Bool) × Fin (q9 (q43.run (q61.run i))) → q11 (q43.run (q61.run i)) ≃ q11 (q43.run (q61.run i))) =>
          let q64 := (q61.stage :); fun (q63 : NSA.Rep q64 g q62) => have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q43.run (q61.run i))) (@Transfer.Prog.models_empty q64) (Rep.reidx
          (Rep.reidx q3 q43) q61) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q67 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q69 _ (fun i => Fin (q2 (q43.run (q61.run i))))
          (@Transfer.Prog.models_empty q64) q68 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.t c) _ (fun i => q4 (q43.run (q61.run i))) (@Transfer.Prog.models_empty q64) (Rep.reidx (Rep.reidx q5 q43) q61) :);
          have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin (Clock.t c)) _ (fun i => Fin (q4 (q43.run (q61.run i))))
          (@Transfer.Prog.models_empty q64) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.J _ (fun i => q6 (q43.run (q61.run i))) (@Transfer.Prog.models_empty q64) (Rep.reidx (Rep.reidx q7 q43) q61) :);
          have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q74 (@Transfer.tr_std q64 Type Bool) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :);
          have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Hop s.J) _ (fun i => q6 (q43.run (q61.run i)) × Bool) q73 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (PathSeed s) _ (fun i => Fin (q4 (q43.run (q61.run i))) → q6 (q43.run (q61.run i)) × Bool) (@Transfer.Prog.models_empty q64) q78 :);
          have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q9 (q43.run (q61.run i))) (@Transfer.Prog.models_empty q64) (Rep.reidx (Rep.reidx q10 q43) q61) :);
          have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Clock.Time c) _ (fun i => Fin (q9 (q43.run (q61.run i)))) q79 q81 :);
          have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Chip s) _ (fun i => (Fin (q4 (q43.run (q61.run i))) → q6 (q43.run
          (q61.run i)) × Bool) × Fin (q9 (q43.run (q61.run i)))) q70 q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Book s) _ (fun i => Fin
          (q2 (q43.run (q61.run i))) → (Fin (q4 (q43.run (q61.run i))) → q6 (q43.run (q61.run i)) × Bool) × Fin (q9 (q43.run (q61.run i)))) (@Transfer.Prog.models_empty q64) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q8 _ s.I _ (fun i => q11 (q43.run (q61.run i))) q86 (Rep.reidx (Rep.reidx q12 q43) q61) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q8 _ (Trip s) _ (fun i => (Fin (q2 (q43.run (q61.run i))) → (Fin (q4 (q43.run (q61.run i))) → q6 (q43.run (q61.run i)) × Bool) × Fin (q9 (q43.run (q61.run i)))) × q11 (q43.run (q61.run i)))
          (@Transfer.Prog.models_empty q64) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q13 (q43.run (q61.run i))) (@Transfer.Prog.models_empty q64) (Rep.reidx (Rep.reidx q14 q43) q61) :);
          have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin m) _ (fun i => Fin (q13 (q43.run (q61.run i)))) (@Transfer.Prog.models_empty q64) q91 :);
          have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q64) (@Transfer.tr_std q64 Type ℕ) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ D _ (fun i =>
          q15 (q43.run (q61.run i))) (@Transfer.Prog.models_empty q64) (Rep.reidx (Rep.reidx q16 q43) q61) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ I _ (fun i => q17 (q43.run (q61.run i)))
          (@Transfer.Prog.models_empty q64) (Rep.reidx (Rep.reidx q18 q43) q61) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q95 (@Transfer.tr_std q64 Type ℝ) :);
          have q97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q25 _ (fun i => q17 (q43.run (q61.run i)) → ℝ) (@Transfer.Prog.models_empty q64) q97 :);
          have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℤ) _ (fun i => ℤ) q98 (@Transfer.tr_std q64 Type ℤ) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q99 :);
          have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q32 _ (fun i => (q17 (q43.run (q61.run i)) → ℝ) → ℤ) q94 q100 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q101 :);
          have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Play I D) _ (fun i => q15 (q43.run (q61.run i)) × ((q17 (q43.run (q61.run i)) → ℝ) → ℤ)) q93 q102 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q37 _ (fun i => ℕ → q15 (q43.run (q61.run i)) × ((q17 (q43.run (q61.run i)) → ℝ) → ℤ)) q92 q104 :);
          have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q40 _ (fun i => Fin (q13 (q43.run (q61.run i))) → ℕ → q15 (q43.run (q61.run i)) × ((q17
          (q43.run (q61.run i)) → ℝ) → ℤ)) q70 q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q107 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q109 _ (fun i => Fin (q2 (q43.run
          (q61.run i))) → Fin (q13 (q43.run (q61.run i))) → ℕ → q15 (q43.run (q61.run i)) × ((q17 (q43.run (q61.run i)) → ℝ) → ℤ)) q89 q108 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q110 :); have q248 := (fun
          (q65 : ShelfModel.Sample → ℕ) (q66 : NSA.Rep q64 (Clock.M c) q65) => have q241 := (fun (q112 : NSA.Obj.El q113) (q114 : Reidx q64) (q115 : (i : ShelfModel.Sample) → (Fin (q2 (q43.run (q61.run (q114.run i)))) → (Fin (q4 (q43.run
          (q61.run (q114.run i)))) → q6 (q43.run (q61.run (q114.run i))) × Bool) × Fin (q9 (q43.run (q61.run (q114.run i))))) × q11 (q43.run (q61.run (q114.run i))) → Fin (q2 (q43.run (q61.run (q114.run i)))) → Fin (q13 (q43.run (q61.run
          (q114.run i)))) → ℕ → q15 (q43.run (q61.run (q114.run i))) × ((q17 (q43.run (q61.run (q114.run i))) → ℝ) → ℤ)) (q116 : NSA.Rep q114.stage q112 q115) => have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q69 _ (fun i =>
          Fin (q2 (q43.run (q61.run (q114.run i))))) (@Transfer.Prog.models_empty q114.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q114.stage)
          (@Rep.reidx q64 _ _ _ _ (Rep.reidx (Rep.reidx q3 q43) q61) q114))) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin (Clock.t c)) _ (fun i => Fin (q4 (q43.run (q61.run (q114.run i)))))
          (@Transfer.Prog.models_empty q114.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q114.stage) (@Rep.reidx q64 _ _ _ _ (Rep.reidx
          (Rep.reidx q5 q43) q61) q114))) :); have q119 := (Rep.reidx (Rep.reidx (Rep.reidx q7 q43) q61) q114 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.J _ (fun i => q6 (q43.run (q61.run (q114.run i))))
          (@Transfer.Prog.models_empty q114.stage) q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q120 (@Transfer.tr_std q114.stage Type Bool) :); have q122 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Hop s.J) _ (fun i => q6 (q43.run (q61.run (q114.run i))) × Bool) q118 q122 :); have q124 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (PathSeed s) _ (fun i => Fin (q4 (q43.run (q61.run (q114.run i)))) → q6 (q43.run (q61.run (q114.run i))) × Bool)
          (@Transfer.Prog.models_empty q114.stage) q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Clock.Time c) _ (fun i => Fin (q9 (q43.run (q61.run (q114.run i))))) q125 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q114.stage) (@Rep.reidx q64 _ _ _ _ (Rep.reidx (Rep.reidx q10 q43) q61) q114))) :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Chip s) _ (fun i => (Fin (q4 (q43.run (q61.run (q114.run i)))) → q6 (q43.run (q61.run (q114.run i))) × Bool) × Fin (q9 (q43.run (q61.run
          (q114.run i))))) q117 q127 :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Book s) _ (fun i => Fin (q2 (q43.run (q61.run
          (q114.run i)))) → (Fin (q4 (q43.run (q61.run (q114.run i)))) → q6 (q43.run (q61.run (q114.run i))) × Bool) × Fin (q9 (q43.run (q61.run (q114.run i))))) (@Transfer.Prog.models_empty q114.stage) q129 :); have q131 := (Rep.reidx
          (Rep.reidx (Rep.reidx q12 q43) q61) q114 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.I _ (fun i => q11 (q43.run (q61.run (q114.run i)))) q130 q131 :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q132 :); have q138 := (Rep.reidx (Rep.reidx (Rep.reidx q3 q43) q61) q114 :); have q239 := (fun (q134 : NSA.Obj.El (Trip s)) (q135 : Reidx q114.stage) (q136 : (i : ShelfModel.Sample) → (Fin (q2 (q43.run (q61.run
          (q114.run (q135.run i))))) → (Fin (q4 (q43.run (q61.run (q114.run (q135.run i))))) → q6 (q43.run (q61.run (q114.run (q135.run i)))) × Bool) × Fin (q9 (q43.run (q61.run (q114.run (q135.run i)))))) × q11 (q43.run (q61.run (q114.run
          (q135.run i))))) (q137 : NSA.Rep q135.stage q134 q136) => have q139 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q43.run (q61.run (q114.run (q135.run i)))))
          (@Transfer.Prog.models_empty q135.stage) (Rep.reidx q138 q135) :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q139 :); have q205 := (@ifst._proof_1 (Deck (Clock.q c) (Chip s)) s.I q134 :);
          have q237 : (∀ (q141 : NSA.Obj.El q69) (q142 : Reidx q135.stage) (q143 : (i : ShelfModel.Sample) → Fin (q2 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))), NSA.Rep q142.stage (α := fun (i : ShelfModel.Sample) => Fin (q2
            (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) q141 q143 → Transfer.Tr q142.stage (ieval (ieval q112 q134) q141 = tremolo (ieval T (HEquiv.eval (Path.route g (ifst q134) (hval q141 + OfNat.ofNat (nat_lit 1)))
            (isnd q134))) (isnd (ieval (ifst q134) q141))) fun (i : ShelfModel.Sample) => Eq (α := (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Fin (q2 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))))) (Fin (q13 (q43.run (q61.run (q114.run (q135.run
            (q142.run i)))))) → ℕ → q15 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × ((q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) → ℝ) → ℤ))) (q115 (q135.run (q142.run i)) (q136 (q142.run i)))) (q143 i)).1.1.2)
            ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) =>
            ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Fin (q2 (q43.run (q61.run
            (q114.run (q135.run (q142.run i)))))))) (Fin (q13 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) → ℕ → q15 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × ((q17 (q43.run (q61.run (q114.run (q135.run
            (q142.run i))))) → ℝ) → ℤ))) (q115 (q135.run (q142.run i)) (q136 (q142.run i)))) (q143 i) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
            Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd
            (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst
            (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type))
            (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk
            (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Fin (q2 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))))) (Fin (q13 (q43.run (q61.run (q114.run (q135.run
            (q142.run i)))))) → ℕ → q15 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × ((q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) → ℝ) → ℤ))) (q115 (q135.run (q142.run i)) (q136 (q142.run i)))) (q143 i)).2) fun
            (i_1 : Fin (Sigma.mk (β := fun (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd
            (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type) → ℝ) → ℤ))) × ℕ) × Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd
            (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type) → ℝ) → ℤ))) => ℕ))) => ℕ) (Sigma.mk (β := fun (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
            Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type) → ℝ) → ℤ))) × ℕ) => Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd
            (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type) → ℝ) → ℤ))) => ℕ))) (Sigma.mk (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd
            (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type) → ℝ) → ℤ))) => ℕ) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd
            (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type) → ℝ) → ℤ)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q13 (q43.run (q61.run (q114.run
            (q135.run (q142.run i))))))) (q15 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q44 (q61.run (q114.run (q135.run (q142.run i)))) (DFunLike.coe
            (F := Equiv.Perm (q11 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (β := fun (x : q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) => q11 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))
            (Path.follow (q62 (q114.run (q135.run (q142.run i)))) (q136 (q142.run i)).1 ((q143 i).val + OfNat.ofNat (nat_lit 1))) (q136 (q142.run i)).2))) (q9 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) ((q136 (q142.run i)).1
            (q143 i)).2) (q65 (q114.run (q135.run (q142.run i))))).1.1.1.1.1.1.2) (j : ℕ) => (((Sigma.mk (β := fun (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) × ℕ) × Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ))) => ℕ) (Sigma.mk (β := fun (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst
            (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) × ℕ) => Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ))) (Sigma.mk (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) => Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) (Sigma.mk (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q13 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q15 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q17 (q43.run
            (q61.run (q114.run (q135.run (q142.run i))))))) (q44 (q61.run (q114.run (q135.run (q142.run i)))) (DFunLike.coe (F := Equiv.Perm (q11 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (β := fun (x : q11 (q43.run (q61.run
            (q114.run (q135.run (q142.run i)))))) => q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) (Path.follow (q62 (q114.run (q135.run (q142.run i)))) (q136 (q142.run i)).1 ((q143 i).val + OfNat.ofNat (nat_lit 1))) (q136
            (q142.run i)).2))) (q9 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) ((q136 (q142.run i)).1 (q143 i)).2) (q65 (q114.run (q135.run
            (q142.run i)))) : (_ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun
            (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type) → ℝ) → ℤ))) × ℕ) × Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd
            (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type) → ℝ) → ℤ))) => ℕ))) × ℕ).1.1.1.2 i_1 j).1, fun (y : (Sigma.mk (β := fun (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst
            (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) × ℕ) × Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst
            (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ))) => ℕ) (Sigma.mk (β := fun (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd
            (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) × ℕ) => Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd
            (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ))) (Sigma.mk (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd
            (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst
            (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) =>
            ℕ) PUnit.unit (q13 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q15 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q44 (q61.run (q114.run
            (q135.run (q142.run i)))) (DFunLike.coe (F := Equiv.Perm (q11 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (β := fun (x : q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) => q11 (q43.run (q61.run (q114.run
            (q135.run (q142.run i)))))) (Path.follow (q62 (q114.run (q135.run (q142.run i)))) (q136 (q142.run i)).1 ((q143 i).val + OfNat.ofNat (nat_lit 1))) (q136 (q142.run i)).2))) (q9 (q43.run (q61.run (q114.run (q135.run
            (q142.run i))))))) ((q136 (q142.run i)).1 (q143 i)).2) (q65 (q114.run (q135.run (q142.run i))))).1.1.1.1.2 → ℝ) => ((Sigma.mk (β := fun (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) × ℕ) × Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ))) => ℕ) (Sigma.mk (β := fun (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst
            (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) × ℕ) => Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ))) (Sigma.mk (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) => Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) (Sigma.mk (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q13 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q15 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q17 (q43.run
            (q61.run (q114.run (q135.run (q142.run i))))))) (q44 (q61.run (q114.run (q135.run (q142.run i)))) (DFunLike.coe (F := Equiv.Perm (q11 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (β := fun (x : q11 (q43.run (q61.run
            (q114.run (q135.run (q142.run i)))))) => q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) (Path.follow (q62 (q114.run (q135.run (q142.run i)))) (q136 (q142.run i)).1 ((q143 i).val + OfNat.ofNat (nat_lit 1))) (q136
            (q142.run i)).2))) (q9 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) ((q136 (q142.run i)).1 (q143 i)).2) (q65 (q114.run (q135.run
            (q142.run i)))) : (_ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun
            (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type) → ℝ) → ℤ))) × ℕ) × Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd
            (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type) → ℝ) → ℤ))) => ℕ))) × ℕ).1.1.1.2 i_1 j).2 y + HMul.hMul (α := ℤ) (Nat.cast (Fin.val (n := (Sigma.mk (β := fun (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) × ℕ) × Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ))) => ℕ) (Sigma.mk (β := fun (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst
            (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) × ℕ) => Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ))) (Sigma.mk (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) => Fin (ρ.fst (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) (Sigma.mk (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q13 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q15 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q17 (q43.run
            (q61.run (q114.run (q135.run (q142.run i))))))) (q44 (q61.run (q114.run (q135.run (q142.run i)))) (DFunLike.coe (F := Equiv.Perm (q11 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (β := fun (x : q11 (q43.run (q61.run
            (q114.run (q135.run (q142.run i)))))) => q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) (Path.follow (q62 (q114.run (q135.run (q142.run i)))) (q136 (q142.run i)).1 ((q143 i).val + OfNat.ofNat (nat_lit 1))) (q136
            (q142.run i)).2))) (q9 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) ((q136 (q142.run i)).1 (q143 i)).2) (q65 (q114.run (q135.run (q142.run i))))).1.1.2) (Sigma.mk (β := fun
            (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) =>
            ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) × ℕ) × Fin (ρ.snd
            (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) =>
            ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ))) => ℕ) (Sigma.mk
            (β := fun (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) =>
            ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) × ℕ) => Fin (ρ.snd
            (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) =>
            ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ))) (Sigma.mk
            (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) =>
            ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ) (Sigma.mk (β := fun
            (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst
            (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ)) (Sigma.mk (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) PUnit.unit (q13 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q15
            (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q44 (q61.run (q114.run (q135.run (q142.run i)))) (DFunLike.coe (F := Equiv.Perm (q11 (q43.run (q61.run
            (q114.run (q135.run (q142.run i))))))) (β := fun (x : q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) => q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) (Path.follow (q62 (q114.run (q135.run
            (q142.run i)))) (q136 (q142.run i)).1 ((q143 i).val + OfNat.ofNat (nat_lit 1))) (q136 (q142.run i)).2))) (q9 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) ((q136 (q142.run i)).1 (q143 i)).2) (q65 (q114.run (q135.run
            (q142.run i))))).1.2)) (Nat.cast ((Sigma.mk (β := fun (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) × ℕ) × Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst
            (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ))) => ℕ) (Sigma.mk (β := fun (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd
            (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) × ℕ) => Fin (ρ.snd (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd
            (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ))) (Sigma.mk (β := fun (x : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) =>
            Type).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd
            (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ))) => ℕ) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) => Fin (ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).fst
            (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type).snd (β := fun (x : PUnit.{1}) => ℕ)) → ℕ → ρ.fst (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) × ((ρ.snd (β := fun
            (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) → ℝ) → ℤ)) (Sigma.mk (β := fun (x : (_ : (_ : PUnit.{1}) × ℕ) × Type) => Type) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × ℕ) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) =>
            ℕ) PUnit.unit (q13 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q15 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q44 (q61.run (q114.run
            (q135.run (q142.run i)))) (DFunLike.coe (F := Equiv.Perm (q11 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (β := fun (x : q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) => q11 (q43.run (q61.run (q114.run
            (q135.run (q142.run i)))))) (Path.follow (q62 (q114.run (q135.run (q142.run i)))) (q136 (q142.run i)).1 ((q143 i).val + OfNat.ofNat (nat_lit 1))) (q136 (q142.run i)).2))) (q9 (q43.run (q61.run (q114.run (q135.run
            (q142.run i))))))) ((q136 (q142.run i)).1 (q143 i)).2) (q65 (q114.run (q135.run (q142.run i))))).2 - (j + OfNat.ofNat (nat_lit 1)))))) := (fun (q141 : NSA.Obj.El q69) (q142 : Reidx q135.stage)
          (q143 : (i : ShelfModel.Sample) → Fin (q2 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (q144 : NSA.Rep q142.stage q141 q143) => have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q69 _ (fun i => Fin (q2
          (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (@Transfer.Prog.models_empty q142.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q142.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q138 q135) q142))) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q13 (q43.run (q61.run (q114.run (q135.run
          (q142.run i)))))) (@Transfer.Prog.models_empty q142.stage) (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _ (@Rep.reidx q64 _ _ m _ (Rep.reidx (Rep.reidx q14 q43) q61) q114) q135) q142) :); have q147 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin m) _ (fun i => Fin (q13 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))))
          (@Transfer.Prog.models_empty q142.stage) q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q142.stage) (@Transfer.tr_std q142.stage Type ℕ) :);
          have q150 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ D _ (fun i => q15 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) (@Transfer.Prog.models_empty q142.stage) (@Rep.reidx _ q8 _ D _ (@Rep.reidx _ q8 _ D _
          (@Rep.reidx q64 q8 _ D _ (Rep.reidx (Rep.reidx q16 q43) q61) q114) q135) q142) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ I _ (fun i => q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))
          (@Transfer.Prog.models_empty q142.stage) (@Rep.reidx _ q8 _ I _ (@Rep.reidx _ q8 _ I _ (@Rep.reidx q64 q8 _ I _ (Rep.reidx (Rep.reidx q18 q43) q61) q114) q135) q142) :); have q152 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q151 (@Transfer.tr_std q142.stage Type ℝ) :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q25 _
          (fun i => q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) → ℝ) (@Transfer.Prog.models_empty q142.stage) q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℤ) _ (fun i => ℤ) q154
          (@Transfer.tr_std q142.stage Type ℤ) :); have q156 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q32 _ (fun i => (q17 (q43.run (q61.run
          (q114.run (q135.run (q142.run i))))) → ℝ) → ℤ) q150 q156 :); have q158 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Play I D) _ (fun i => q15
          (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × ((q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) → ℝ) → ℤ)) q149 q158 :); have q160 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q159 :);
          have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q37 _ (fun i => ℕ → q15 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × ((q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) → ℝ) → ℤ)) q148 q160 :);
          have q162 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q40 _ (fun i => Fin (q13 (q43.run (q61.run (q114.run (q135.run
          (q142.run i)))))) → ℕ → q15 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × ((q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) → ℝ) → ℤ)) q145 q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (Clock.t c) _ (fun i => q4 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) (@Transfer.Prog.models_empty q142.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q64 _ _ _ _ (Rep.reidx
          (Rep.reidx q5 q43) q61) q114) q135) q142) :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin (Clock.t c)) _ (fun i => Fin (q4
          (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (@Transfer.Prog.models_empty q142.stage) q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.J _ (fun i => q6 (q43.run (q61.run (q114.run (q135.run
          (q142.run i)))))) (@Transfer.Prog.models_empty q142.stage) (@Rep.reidx _ q8 _ s.J _ (@Rep.reidx _ q8 _ s.J _ q119 q135) q142) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q167
          (@Transfer.tr_std q142.stage Type Bool) :); have q169 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Hop s.J) _ (fun i => q6 (q43.run (q61.run
          (q114.run (q135.run (q142.run i))))) × Bool) q166 q169 :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (PathSeed s) _ (fun i => Fin
          (q4 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) → q6 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × Bool) (@Transfer.Prog.models_empty q142.stage) q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q9 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) (@Transfer.Prog.models_empty q142.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q64 _ _ _ _ (Rep.reidx
          (Rep.reidx q10 q43) q61) q114) q135) q142) :); have q174 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Clock.Time c) _ (fun i => Fin (q9 (q43.run
          (q61.run (q114.run (q135.run (q142.run i))))))) q172 q174 :); have q176 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Chip s) _ (fun i => (Fin
          (q4 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) → q6 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × Bool) × Fin (q9 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) q145 q176 :);
          have q178 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Book s) _ (fun i => Fin (q2 (q43.run (q61.run (q114.run (q135.run
          (q142.run i)))))) → (Fin (q4 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) → q6 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × Bool) × Fin (q9 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))))
          (@Transfer.Prog.models_empty q142.stage) q178 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.I _ (fun i => q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) q179 (@Rep.reidx _ q8 _ s.I _
          (@Rep.reidx _ q8 _ s.I _ q131 q135) q142) :); have q181 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Trip s) _ (fun i => (Fin (q2 (q43.run
          (q61.run (q114.run (q135.run (q142.run i)))))) → (Fin (q4 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) → q6 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × Bool) × Fin (q9 (q43.run (q61.run (q114.run (q135.run
          (q142.run i))))))) × q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) (@Transfer.Prog.models_empty q142.stage) q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q109 _ (fun i => Fin (q2 (q43.run
          (q61.run (q114.run (q135.run (q142.run i)))))) → Fin (q13 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) → ℕ → q15 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × ((q17 (q43.run (q61.run (q114.run (q135.run
          (q142.run i))))) → ℝ) → ℤ)) q182 (@Transfer.Prog.rep_readType _ _ _ _ _ q163) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q113 _ q112 _ (fun i => q115 (q135.run (q142.run i))) q183
          (@Rep.reidx _ q113 _ q112 _ (@Rep.reidx _ q113 _ q112 q115 q116 q135) q142) :); have q185 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Trip s) _ q134 _ (fun i => q136 (q142.run i)) q184
          (@Rep.reidx _ _ _ q134 q136 q137 q142) :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Trip s) q109 q112 q134) _ q185 :); have q187 := (@Transfer.Prog.models_push q142.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q69 q40) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q69) q40)
          (ieval q112 q134) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))⟩, Fin (q13 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) → ℕ → q15 (q43.run (q61.run (q114.run (q135.run
          (q142.run i))))) × ((q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) → ℝ) → ℤ)⟩) (fun i => q115 (q135.run (q142.run i)) (q136 (q142.run i))) q163 q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q69 _ q141 _ q143 q187 q144 :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q69 q40 (ieval q112 q134) q141) _ q188 :); let q190 := (Path.route g (ifst q134) (hval q141 + 1) :);
          let q191 := (HEquiv.eval q190 (isnd q134) :); let q192 := (ieval T q191 :); let q193 := (ieval (ifst q134) q141 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ D _ (fun i => q15 (q43.run (q61.run (q114.run
          (q135.run (q142.run i)))))) q146 (@Rep.reidx _ q8 _ D _ (@Rep.reidx _ q8 _ D _ (@Rep.reidx q64 q8 _ D _ (Rep.reidx (Rep.reidx q16 q43) q61) q114) q135) q142) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ I _
          (fun i => q17 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) q194 (@Rep.reidx _ q8 _ I _ (@Rep.reidx _ q8 _ I _ (@Rep.reidx q64 q8 _ I _ (Rep.reidx (Rep.reidx q18 q43) q61) q114) q135) q142) :);
          have q196 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.I _ (fun i => q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) (@Transfer.Prog.models_empty q142.stage) (@Rep.reidx _ q8 _ s.I _
          (@Rep.reidx _ q8 _ s.I _ q131 q135) q142) :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q40 _ (fun i => Fin (q13 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) → ℕ → q15 (q43.run (q61.run (q114.run
          (q135.run (q142.run i))))) × ((q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) → ℝ) → ℤ)) q196 q162 :); have q198 := (Rep.reidx (@Rep.reidx _ _ _ T _ (@Rep.reidx q64 _ _ T _
          (@Rep.reidx _ _ _ T q44 q45 q61) q114) q135) q142 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr s.I q40) _ T _ (fun i => q44 (q61.run (q114.run (q135.run (q142.run i))))) q197 q198 :);
          have q200 := (@Path.route._proof_1 s.I (Chip s) (Clock.q c) g (ifst q134) (hval q141 + 1) :); have q201 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Chip s) _ (fun i => (Fin (q4 (q43.run (q61.run (q114.run (q135.run
          (q142.run i)))))) → q6 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × Bool) × Fin (q9 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) q196 q176 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) q201 (Rep.reidx (Rep.reidx q138 q135) q142) :); have q203 := (Rep.reidx (@Rep.reidx _ _ _ g _
          (@Rep.reidx q64 _ _ g q62 q63 q114) q135) q142 :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net s.I (Chip s)) _ g _ (fun i => q62 (q114.run (q135.run (q142.run i)))) q202 q203 :);
          have q206 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Deck (Clock.q c) (Chip s)) _ (fun i => Fin (q2 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) → (Fin (q4 (q43.run (q61.run (q114.run (q135.run
          (q142.run i)))))) → q6 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × Bool) × Fin (q9 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))) (@Transfer.Prog.models_empty q142.stage) q178 :);
          have q207 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.I _ (fun i => q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) q206 (Rep.reidx (Rep.reidx q131 q135) q142) :); have q208 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 × ρ.2) (ProdObj (Deck (Clock.q c) (Chip s)) s.I) _ q134 _ (fun i => q136 (q142.run i)) q207 (Rep.reidx q137 q142) :); have q209 := (@Transfer.Prog.models_push q142.stage
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (Deck (Clock.q c) (Chip s)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ =>
          ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net s.I (Chip s)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q8 Transfer.Prog.empty s.I) (Chip s)) (Clock.q c)) g) (ifst q134) (fun i => ⟨⟨⟨⟨PUnit.unit, q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))⟩, (Fin (q4 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) → q6
          (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × Bool) × Fin (q9 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))⟩, q2 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))⟩, q62 (q114.run (q135.run
          (q142.run i)))⟩) (fun i => (q136 (q142.run i)).1) q204 (Transfer.Prog.rep_read _ _ _ _ _ q205 _ q208) :); have q210 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q43.run (q61.run (q114.run
          (q135.run (q142.run i)))))) (@Transfer.Prog.models_empty q142.stage) (Rep.reidx (Rep.reidx q138 q135) q142) :); have q211 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q69 _ q141 _ q143 q210 q144 :);
          have q212 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.q c) q141) _ q211 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q141) _ (fun i => (q143 i).val)
          (@Transfer.Prog.models_empty q142.stage) q212 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q213 (@Transfer.tr_std q142.stage ℕ 1) :); have q215 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat (hval q141) 1) _ q214 :); have q216 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q141 + 1) _ (fun i => (q143 i).val + 1) q209 q215 :); have q217 := (Transfer.Prog.models_push _
          (fun ρ => Type) q8 _ s.I _ (fun i => q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) q196 (Rep.reidx (Rep.reidx q131 q135) q142) :); have q218 := (@Transfer.Prog.models_push q142.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv s.I s.I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty s.I) s.I) q190
          (fun i => ⟨⟨PUnit.unit, q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))⟩, q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))⟩) (fun i => Path.follow (q62 (q114.run (q135.run (q142.run i)))) (q136 (q142.run i)).1
          ((q143 i).val + 1)) q217 (Transfer.Prog.rep_read _ _ _ _ _ q200 _ q216) :); have q219 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (Book s) s.I q134) _ (@Transfer.Prog.models_push _ _ _ _ _ q134 _ _ q180
          (Rep.reidx q137 q142)) :); have q220 := (@Transfer.Prog.models_push q142.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) s.I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 ≃ ρ.2) (HEquiv s.I s.I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty s.I) s.I) q190) (isnd q134) (fun i => ⟨⟨⟨PUnit.unit, q11 (q43.run
          (q61.run (q114.run (q135.run (q142.run i)))))⟩, q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))⟩, Path.follow (q62 (q114.run (q135.run (q142.run i)))) (q136 (q142.run i)).1 ((q143 i).val + 1)⟩) (fun i => (q136
          (q142.run i)).2) q218 q219 :); have q221 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 s.I s.I q190 (isnd q134)) _ q220 :); have q222 := (@Transfer.Prog.models_push q142.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) s.I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr s.I q40) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty s.I) q40) T) q191 (fun i => ⟨⟨⟨PUnit.unit, q11 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))⟩, Fin (q13 (q43.run (q61.run (q114.run
          (q135.run (q142.run i)))))) → ℕ → q15 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × ((q17 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) → ℝ) → ℤ)⟩, q44 (q61.run (q114.run (q135.run (q142.run i))))⟩) (fun i =>
          DFunLike.coe (Path.follow (q62 (q114.run (q135.run (q142.run i)))) (q136 (q142.run i)).1 ((q143 i).val + 1)) (q136 (q142.run i)).2) q199 q221 :); have q223 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 s.I q40 T q191) _ q222 :); have q224 := (@Transfer.Prog.models_push q142.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) q40 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) D) I) q192 (fun i => ⟨⟨⟨PUnit.unit, q13
          (q43.run (q61.run (q114.run (q135.run (q142.run i)))))⟩, q15 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))⟩, q17 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))⟩) (fun i => q44 (q61.run (q114.run (q135.run
          (q142.run i)))) (DFunLike.coe (Path.follow (q62 (q114.run (q135.run (q142.run i)))) (q136 (q142.run i)).1 ((q143 i).val + 1)) (q136 (q142.run i)).2)) q195 q223 :); have q225 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (Clock.N c) _ (fun i => q9 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) q224 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q64 _ _ _ _ (Rep.reidx (Rep.reidx q10 q43) q61) q114) q135) q142) :);
          have q226 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 (Book s) s.I q134) _ (@Transfer.Prog.models_push _ _ _ _ _ q134 _ _ q180 (Rep.reidx q137 q142)) :); have q227 := (@Transfer.Prog.models_push q142.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q69 (Chip s)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q69) (Chip s))
          (ifst q134) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))⟩, (Fin (q4 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) → q6 (q43.run (q61.run (q114.run (q135.run
          (q142.run i))))) × Bool) × Fin (q9 (q43.run (q61.run (q114.run (q135.run (q142.run i))))))⟩) (fun i => (q136 (q142.run i)).1) q177 q226 :); have q228 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q69 _ q141 _ q143 q227 q144 :); have q229 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q69 (Chip s) (ifst q134) q141) _ q228 :); have q230 := (@Transfer.Prog.models_push q142.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj (PathSeed s) (Clock.Time c)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q8 Transfer.Prog.empty (PathSeed s)) (Clock.Time c)) q193 (fun i => ⟨⟨PUnit.unit, Fin (q4 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))) → q6 (q43.run (q61.run (q114.run (q135.run (q142.run i))))) × Bool⟩, Fin (q9
          (q43.run (q61.run (q114.run (q135.run (q142.run i))))))⟩) (fun i => (q136 (q142.run i)).1 (q143 i)) q175 q229 :); have q231 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (PathSeed s) (Clock.Time c) q193) _ q230 :);
          have q232 := (@Transfer.Prog.models_push q142.stage ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) × ℕ) (fun ρ => Fin ρ.2) (Clock.Time c) (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ =>
          Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) q40 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
          (fixed ℕ) Transfer.Prog.empty m) D) I) q192) (Clock.N c)) (isnd q193) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q13 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))⟩, q15 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))⟩, q17
          (q43.run (q61.run (q114.run (q135.run (q142.run i)))))⟩, q44 (q61.run (q114.run (q135.run (q142.run i)))) (DFunLike.coe (Path.follow (q62 (q114.run (q135.run (q142.run i)))) (q136 (q142.run i)).1 ((q143 i).val + 1)) (q136
          (q142.run i)).2)⟩, q9 (q43.run (q61.run (q114.run (q135.run (q142.run i)))))⟩) (fun i => ((q136 (q142.run i)).1 (q143 i)).2) q225 q231 :); have q233 := (Rep.reidx (Rep.reidx (Rep.reidx q66 q114) q135) q142 :);
          have q234 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q65 (q114.run (q135.run (q142.run i)))) q232 q233 :); have q235 := (Transfer.Prog.rep_read _ _ _ _ _ (@tremolo._proof_1 G I D c m q192
          (isnd q193)) _ q234 :); (Transfer.tr_eq _ _ (ieval (ieval q112 q134) q141) (tremolo q192 (isnd q193)) _ _ q189 q235 :) :); (Transfer.tr_all q69 _ (fun j => ieval (ieval q112 q134) j = tremolo (ieval T (HEquiv.eval (Path.route g
          (ifst q134) (hval j + 1)) (isnd q134))) (isnd (ieval (ifst q134) j))) (fun i j => q115 (q135.run i) (q136 i) j = fun i_1 j_1 => ((q44 (q61.run (q114.run (q135.run i))) (DFunLike.coe (Path.follow (q62 (q114.run (q135.run i)))
          (q136 i).1 (j.val + 1)) (q136 i).2) i_1 j_1).1, fun y => (q44 (q61.run (q114.run (q135.run i))) (DFunLike.coe (Path.follow (q62 (q114.run (q135.run i))) (q136 i).1 (j.val + 1)) (q136 i).2) i_1 j_1).2 y + Nat.cast
          ((q136 i).1 j).2.val * Nat.cast (q65 (q114.run (q135.run i)) - (j_1 + 1)))) q140 q237 :) :); (Transfer.tr_all (Trip s) _ (fun w => ∀ (j : NSA.Obj.El q69), ieval (ieval q112 w) j = tremolo (ieval T (HEquiv.eval (Path.route g
          (ifst w) (hval j + 1)) (isnd w))) (isnd (ieval (ifst w) j))) (fun i w => ∀ (j : Fin (q2 (q43.run (q61.run (q114.run i))))), q115 i w j = fun i_1 j_1 => ((q44 (q61.run (q114.run i)) (DFunLike.coe (Path.follow (q62 (q114.run i)) w.1
          (j.val + 1)) w.2) i_1 j_1).1, fun y => (q44 (q61.run (q114.run i)) (DFunLike.coe (Path.follow (q62 (q114.run i)) w.1 (j.val + 1)) w.2) i_1 j_1).2 y + Nat.cast (w.1 j).2.val * Nat.cast (q65
          (q114.run i) - (j_1 + 1)))) q133 q239 :) :); have q242 := (Transfer.tr_ex q113 _ (fun path => ∀ (w : NSA.Obj.El (Trip s)) (j : NSA.Obj.El q69), ieval (ieval path w) j = tremolo (ieval T (HEquiv.eval (Path.route g (ifst w)
          (hval j + 1)) (isnd w))) (isnd (ieval (ifst w) j))) (fun i path => ∀ (w : (Fin (q2 (q43.run (q61.run i))) → (Fin (q4 (q43.run (q61.run i))) → q6 (q43.run (q61.run i)) × Bool) × Fin (q9 (q43.run (q61.run i)))) × q11 (q43.run
          (q61.run i))) (j : Fin (q2 (q43.run (q61.run i)))), path w j = fun i_1 j_1 => ((q44 (q61.run i) (DFunLike.coe (Path.follow (q62 i) w.1 (j.val + 1)) w.2) i_1 j_1).1, fun y => (q44 (q61.run i) (DFunLike.coe (Path.follow (q62 i) w.1
          (j.val + 1)) w.2) i_1 j_1).2 y + Nat.cast (w.1 j).2.val * Nat.cast (q65 i - (j_1 + 1)))) q111 q241 :);
          have q246 : (∀ (q243 : ShelfModel.Sample), ∃ (path : (Fin (q2 (q43.run (q61.run q243))) → (Fin (q4 (q43.run (q61.run q243))) → q6 (q43.run (q61.run q243)) × Bool) × Fin (q9 (q43.run (q61.run q243)))) × q11 (q43.run
            (q61.run q243)) → Fin (q2 (q43.run (q61.run q243))) → Fin (q13 (q43.run (q61.run q243))) → ℕ → q15 (q43.run (q61.run q243)) × ((q17 (q43.run (q61.run q243)) → ℝ) → ℤ)), ∀ (w : (Fin (q2 (q43.run (q61.run q243))) → (Fin (q4
            (q43.run (q61.run q243))) → q6 (q43.run (q61.run q243)) × Bool) × Fin (q9 (q43.run (q61.run q243)))) × q11 (q43.run (q61.run q243))) (j : Fin (q2 (q43.run (q61.run q243)))), path w j = fun (i : Fin (q13 (q43.run
            (q61.run q243)))) (j_1 : ℕ) => ((q44 (q61.run q243) (DFunLike.coe (Path.follow (q62 q243) w.1 (j.val + OfNat.ofNat (nat_lit 1))) w.2) i j_1).1, fun (y : q17 (q43.run (q61.run q243)) → ℝ) => (q44 (q61.run q243) (DFunLike.coe
            (Path.follow (q62 q243) w.1 (j.val + OfNat.ofNat (nat_lit 1))) w.2) i j_1).2 y + Nat.cast (w.1 j).2.val * Nat.cast (q65 q243 - (j_1 + OfNat.ofNat (nat_lit 1))))) := (fun (q243 : ShelfModel.Sample) => let q244 := (q43.run
          (q61.run q243) :); (@q0 (q2 q244) (q4 q244) (q6 q244) (q9 q244) (q11 q244) (q13 q244) (q15 q244) (q17 q244) (q44 (q61.run q243)) (q62 q243) (q65 q243) :) :); (Transfer.doneBase q64 _ (Transfer.finish _ _ q242 q246) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type ℕ) q248 :) :); (@Transfer.discharge.{0} q43.stage (Transfer.charge ShelfModel.Stage.first (fixed ℕ) (Clock.M c)) (∃ path, ∀ (w : NSA.Obj.El (Trip s))
          (j : NSA.Obj.El q69), ieval (ieval path w) j = tremolo (ieval T (HEquiv.eval (Path.route g (ifst w) (hval j + 1)) (isnd w))) (isnd (ieval (ifst w) j))) (Net s.I (Chip s)) g (fun i => (Fin (q4 (q43.run i)) → q6
          (q43.run i) × Bool) × Fin (q9 (q43.run i)) → q11 (q43.run i) ≃ q11 (q43.run i)) q60 q250 :) :); (Transfer.discharge _ _ (Arr s.I q40) _ _ q42 q252 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
          (Type 1) Type) q254 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q256 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q258 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 (Type 1) Type) q260 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q262 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q264 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q266 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q268 :)
        exact Transfer.doneClose _ _ q270); clear I D m march T g back; intro capture capture capture capture capture m D I T g capture); exact ⟨_,fun _ _ => rfl⟩
  obtain ⟨out,piled⟩ : ∃ out : s.Trip ⟶ᵢ Choir I D (c.q*m), ∀ w, out w = stack (path w) := by
    (suffices q0 : ∀ (capture capture_1 : ℕ) (capture_2 : Type) (capture_3 : ℕ)
       (capture_4 : Type) {m : ℕ} {D I : Type} (path : (Fin capture → (Fin capture_1 → capture_2 × Bool) × Fin capture_3) × capture_4 → Fin capture → Fin m → ℕ → D × ((I → ℝ) → ℤ)), ∃ (out : (Fin capture → (Fin capture_1 → capture_2 × Bool) × Fin capture_3) × capture_4 → Fin
       (capture * m) → ℕ → D × ((I → ℝ) → ℤ)), ∀ (w : (Fin capture → (Fin capture_1 → capture_2 × Bool) × Fin capture_3) × capture_4), out w = fun (k : Fin (capture * m)) => path w (DFunLike.coe (Equiv.symm finProdFinEquiv) k).1
       (DFunLike.coe (Equiv.symm finProdFinEquiv) k).2 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := GermKit.U.standard Type
        let q46 := Arr I (fixed ℝ)
        let q53 := Arr q46 (fixed ℤ)
        let q58 := Arr (fixed ℕ) (Play I D)
        let q63 := Setlist (Clock.q c) I D m
        let q86 := Clock.q c * m
        let q104 := Choir I D q86
        let q108 := Arr (Trip s) q104
        have q224 := fun (q1 : ShelfModel.Stage) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :); have q222 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 (Clock.q c) q2) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q20 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin (Clock.q c)) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q20 :); have q220 := (fun (q4 : ShelfModel.Sample → ℕ)
          (q5 : NSA.Rep q1 (Clock.t c) q4) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.t c) _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin (Clock.t c)) _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q23 :); have q218 := (fun (q6 : ShelfModel.Sample → Type)
          (q7 : NSA.Rep q1 s.J q6) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.J _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q25
          (@Transfer.tr_std q1 Type Bool) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Hop s.J) _ (fun i => q6 i × Bool) q24 q27 :);
          have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (PathSeed s) _ (fun i => Fin (q4 i) → q6 i × Bool) (@Transfer.Prog.models_empty q1) q29 :);
          have q216 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : NSA.Rep q1 (Clock.N c) q9) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ q9 (@Transfer.Prog.models_empty q1) q10 :);
          have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Clock.Time c) _ (fun i => Fin (q9 i)) q30 q32 :); have q34 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Chip s) _ (fun i => (Fin (q4 i) → q6 i × Bool) × Fin (q9 i)) q21 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Book s) _ (fun i => Fin (q2 i) → (Fin (q4 i) → q6 i × Bool) × Fin (q9 i)) (@Transfer.Prog.models_empty q1) q36 :); have q214 := (fun
          (q11 : ShelfModel.Sample → Type) (q12 : NSA.Rep q1 s.I q11) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.I _ q11 q37 q12 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Trip s) _ (fun i => (Fin (q2 i) → (Fin (q4 i) → q6 i × Bool) × Fin (q9 i)) × q11 i) (@Transfer.Prog.models_empty q1) q39 :); have q212 := (fun
          (q13 : ShelfModel.Sample → ℕ) (q14 : NSA.Rep q1 m q13) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q13 (@Transfer.Prog.models_empty q1) q14 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin m) _ (fun i => Fin (q13 i)) (@Transfer.Prog.models_empty q1) q42 :); have q210 := (fun (q15 : ShelfModel.Sample → Type)
          (q16 : NSA.Rep q1 D q15) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ D _ q15 (@Transfer.Prog.models_empty q1) q16 :); have q208 := (fun (q17 : ShelfModel.Sample → Type) (q18 : NSA.Rep q1 I q17) =>
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ I _ q17 (@Transfer.Prog.models_empty q1) q18 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q47
          (@Transfer.tr_std q1 Type ℝ) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q46 _ (fun i => q17 i → ℝ)
          (@Transfer.Prog.models_empty q1) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℤ) _ (fun i => ℤ) q50 (@Transfer.tr_std q1 Type ℤ) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q53 _ (fun i => (q17 i → ℝ) → ℤ) q45 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Play I D) _ (fun i => q15 i × ((q17 i → ℝ) → ℤ)) q44 q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q58 _ (fun i => ℕ → q15 i × ((q17 i → ℝ) → ℤ)) q43 q57 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :);
          have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Choir I D m) _ (fun i => Fin (q13 i) → ℕ → q15 i × ((q17 i → ℝ) → ℤ)) q21 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :);
          have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q63 _ (fun i => Fin (q2 i) → Fin (q13 i) → ℕ → q15 i × ((q17 i → ℝ) → ℤ)) q40 q62 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :);
          have q206 := (fun (q66 : Reidx q1) (q67 : (i : ShelfModel.Sample) → (Fin (q2 (q66.run i)) → (Fin (q4 (q66.run i)) → q6 (q66.run i) × Bool) × Fin (q9 (q66.run i))) × q11 (q66.run i) → Fin (q2 (q66.run i)) → Fin (q13
          (q66.run i)) → ℕ → q15 (q66.run i) × ((q17 (q66.run i) → ℝ) → ℤ)) (q68 : NSA.Rep q66.stage path q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin (Clock.q c)) _ (fun i => Fin (q2 (q66.run i)))
          (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx q1 _ _ _ q2 q3 q66))) :);
          have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin (Clock.t c)) _ (fun i => Fin (q4 (q66.run i))) (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx q1 _ _ _ q4 q5 q66))) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.J _ (fun i => q6 (q66.run i))
          (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q7 q66) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q71 (@Transfer.tr_std q66.stage Type Bool) :);
          have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Hop s.J) _ (fun i => q6 (q66.run i) × Bool) q70 q73 :);
          have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (PathSeed s) _ (fun i => Fin (q4 (q66.run i)) → q6 (q66.run i) × Bool)
          (@Transfer.Prog.models_empty q66.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Clock.Time c) _ (fun i => Fin (q9 (q66.run i))) q76 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx q1 _ _ _ q9 q10 q66))) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q77 :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Chip s) _ (fun i => (Fin (q4 (q66.run i)) → q6 (q66.run i) × Bool) × Fin (q9 (q66.run i))) q69 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Book s) _ (fun i => Fin (q2 (q66.run i)) → (Fin (q4 (q66.run i)) → q6 (q66.run i) × Bool) × Fin (q9 (q66.run i)))
          (@Transfer.Prog.models_empty q66.stage) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.I _ (fun i => q11 (q66.run i)) q81 (Rep.reidx q12 q66) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Trip s) _ (fun i => (Fin (q2 (q66.run i)) → (Fin (q4 (q66.run i)) → q6 (q66.run i) × Bool) × Fin (q9 (q66.run i))) × q11 (q66.run i))
          (@Transfer.Prog.models_empty q66.stage) q83 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (Clock.q c) m) _ (@Transfer.Prog.models_push _ _ _ _ _ m _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx q1 _ _ _ q2 q3 q66)) (@Rep.reidx q1 _ _ m q13 q14 q66)) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q86 _ (fun i => q2
          (q66.run i) * q13 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) q85 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin q86) _
          (fun i => Fin (q2 (q66.run i) * q13 (q66.run i))) (@Transfer.Prog.models_empty q66.stage) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q66.stage)
          (@Transfer.tr_std q66.stage Type ℕ) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ D _ (fun i => q15 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q16 q66) :);
          have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ I _ (fun i => q17 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q18 q66) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _
          (fun i => ℝ) q92 (@Transfer.tr_std q66.stage Type ℝ) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q46 _ (fun i => q17
          (q66.run i) → ℝ) (@Transfer.Prog.models_empty q66.stage) q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℤ) _ (fun i => ℤ) q95 (@Transfer.tr_std q66.stage Type ℤ) :);
          have q97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q53 _ (fun i => (q17 (q66.run i) → ℝ) → ℤ) q91 q97 :);
          have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Play I D) _ (fun i => q15 (q66.run i) × ((q17 (q66.run i) → ℝ) → ℤ)) q90 q99 :);
          have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q58 _ (fun i => ℕ → q15 (q66.run i) × ((q17 (q66.run i) → ℝ) → ℤ)) q89 q101 :);
          have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q102 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q104 _ (fun i => Fin (q2 (q66.run i) * q13 (q66.run i)) → ℕ → q15 (q66.run i) × ((q17
          (q66.run i) → ℝ) → ℤ)) q84 q103 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q105 :); have q199 := (fun (q107 : NSA.Obj.El q108) (q109 : Reidx q66.stage) (q110 : (i : ShelfModel.Sample) → (Fin (q2
          (q66.run (q109.run i))) → (Fin (q4 (q66.run (q109.run i))) → q6 (q66.run (q109.run i)) × Bool) × Fin (q9 (q66.run (q109.run i)))) × q11 (q66.run (q109.run i)) → Fin (q2 (q66.run (q109.run i)) * q13 (q66.run
          (q109.run i))) → ℕ → q15 (q66.run (q109.run i)) × ((q17 (q66.run (q109.run i)) → ℝ) → ℤ)) (q111 : NSA.Rep q109.stage q107 q110) => have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2
          (q66.run (q109.run i))) (@Transfer.Prog.models_empty q109.stage) (Rep.reidx (Rep.reidx q3 q66) q109) :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q112 :); have q114 := (Transfer.Prog.models_push _
          (fun ρ => Type) q8 _ (HFin (Clock.q c)) _ (fun i => Fin (q2 (q66.run (q109.run i)))) (@Transfer.Prog.models_empty q109.stage) q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.t c) _ (fun i => q4
          (q66.run (q109.run i))) (@Transfer.Prog.models_empty q109.stage) (Rep.reidx (Rep.reidx q5 q66) q109) :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q115 :); have q117 := (Transfer.Prog.models_push _
          (fun ρ => Type) q8 _ (HFin (Clock.t c)) _ (fun i => Fin (q4 (q66.run (q109.run i)))) (@Transfer.Prog.models_empty q109.stage) q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.J _ (fun i => q6 (q66.run
          (q109.run i))) (@Transfer.Prog.models_empty q109.stage) (Rep.reidx (Rep.reidx q7 q66) q109) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q118 (@Transfer.tr_std q109.stage Type Bool) :);
          have q120 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Hop s.J) _ (fun i => q6 (q66.run (q109.run i)) × Bool) q117 q120 :);
          have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (PathSeed s) _ (fun i => Fin (q4 (q66.run (q109.run i))) → q6 (q66.run
          (q109.run i)) × Bool) (@Transfer.Prog.models_empty q109.stage) q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q9 (q66.run (q109.run i))) (@Transfer.Prog.models_empty q109.stage)
          (Rep.reidx (Rep.reidx q10 q66) q109) :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Clock.Time c) _ (fun i => Fin (q9 (q66.run
          (q109.run i)))) q123 q125 :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Chip s) _ (fun i => (Fin (q4 (q66.run (q109.run i))) → q6
          (q66.run (q109.run i)) × Bool) × Fin (q9 (q66.run (q109.run i)))) q114 q127 :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
          (Book s) _ (fun i => Fin (q2 (q66.run (q109.run i))) → (Fin (q4 (q66.run (q109.run i))) → q6 (q66.run (q109.run i)) × Bool) × Fin (q9 (q66.run (q109.run i)))) (@Transfer.Prog.models_empty q109.stage) q129 :);
          have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.I _ (fun i => q11 (q66.run (q109.run i))) q130 (Rep.reidx (Rep.reidx q12 q66) q109) :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q131 :); have q197 := (fun (q133 : NSA.Obj.El (Trip s)) (q134 : Reidx q109.stage) (q135 : (i : ShelfModel.Sample) → (Fin (q2 (q66.run (q109.run (q134.run i)))) → (Fin (q4 (q66.run (q109.run (q134.run i)))) → q6
          (q66.run (q109.run (q134.run i))) × Bool) × Fin (q9 (q66.run (q109.run (q134.run i))))) × q11 (q66.run (q109.run (q134.run i)))) (q136 : NSA.Rep q134.stage q133 q135) => have q137 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q8 _ (HFin (Clock.q c)) _ (fun i => Fin (q2 (q66.run (q109.run (q134.run i))))) (@Transfer.Prog.models_empty q134.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q134.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q66) q109) q134))) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin (Clock.t c)) _ (fun i => Fin (q4 (q66.run
          (q109.run (q134.run i))))) (@Transfer.Prog.models_empty q134.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q134.stage) (@Rep.reidx _ _ _ _ _
          (Rep.reidx (Rep.reidx q5 q66) q109) q134))) :); have q139 := (Rep.reidx (Rep.reidx (Rep.reidx q7 q66) q109) q134 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.J _ (fun i => q6 (q66.run (q109.run
          (q134.run i)))) (@Transfer.Prog.models_empty q134.stage) q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q140 (@Transfer.tr_std q134.stage Type Bool) :);
          have q142 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Hop s.J) _ (fun i => q6 (q66.run (q109.run (q134.run i))) × Bool) q138 q142 :);
          have q144 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (PathSeed s) _ (fun i => Fin (q4 (q66.run (q109.run (q134.run i)))) → q6 (q66.run
          (q109.run (q134.run i))) × Bool) (@Transfer.Prog.models_empty q134.stage) q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Clock.Time c) _ (fun i => Fin (q9 (q66.run (q109.run (q134.run i))))) q145
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q134.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q10 q66) q109) q134))) :);
          have q147 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Chip s) _ (fun i => (Fin (q4 (q66.run (q109.run (q134.run i)))) → q6 (q66.run (q109.run
          (q134.run i))) × Bool) × Fin (q9 (q66.run (q109.run (q134.run i))))) q137 q147 :); have q149 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
          (Book s) _ (fun i => Fin (q2 (q66.run (q109.run (q134.run i)))) → (Fin (q4 (q66.run (q109.run (q134.run i)))) → q6 (q66.run (q109.run (q134.run i))) × Bool) × Fin (q9 (q66.run (q109.run (q134.run i)))))
          (@Transfer.Prog.models_empty q134.stage) q149 :); have q151 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q66) q109) q134 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.I _ (fun i => q11 (q66.run (q109.run
          (q134.run i)))) q150 q151 :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Trip s) _ (fun i => (Fin (q2 (q66.run (q109.run
          (q134.run i)))) → (Fin (q4 (q66.run (q109.run (q134.run i)))) → q6 (q66.run (q109.run (q134.run i))) × Bool) × Fin (q9 (q66.run (q109.run (q134.run i))))) × q11 (q66.run (q109.run (q134.run i))))
          (@Transfer.Prog.models_empty q134.stage) q153 :); have q155 := (Rep.reidx (Rep.reidx (Rep.reidx q3 q66) q109) q134 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q66.run
          (q109.run (q134.run i)))) (@Transfer.Prog.models_empty q134.stage) q155 :); have q157 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q66) q109) q134 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q13
          (q66.run (q109.run (q134.run i)))) q156 q157 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (Clock.q c) m) _ q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q86 _
          (fun i => q2 (q66.run (q109.run (q134.run i))) * q13 (q66.run (q109.run (q134.run i)))) (@Transfer.Prog.models_empty q134.stage) q159 :); have q161 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q160 :);
          have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin q86) _ (fun i => Fin (q2 (q66.run (q109.run (q134.run i))) * q13 (q66.run (q109.run (q134.run i))))) (@Transfer.Prog.models_empty q134.stage) q161 :);
          have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q134.stage) (@Transfer.tr_std q134.stage Type ℕ) :); have q164 := (Rep.reidx (Rep.reidx
          (Rep.reidx q16 q66) q109) q134 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ D _ (fun i => q15 (q66.run (q109.run (q134.run i)))) (@Transfer.Prog.models_empty q134.stage) q164 :); have q166 := (Rep.reidx
          (Rep.reidx (Rep.reidx q18 q66) q109) q134 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ I _ (fun i => q17 (q66.run (q109.run (q134.run i)))) (@Transfer.Prog.models_empty q134.stage) q166 :);
          have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q167 (@Transfer.tr_std q134.stage Type ℝ) :); have q169 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q168 :);
          have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q46 _ (fun i => q17 (q66.run (q109.run (q134.run i))) → ℝ) (@Transfer.Prog.models_empty q134.stage) q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q8 _ (fixed ℤ) _ (fun i => ℤ) q170 (@Transfer.tr_std q134.stage Type ℤ) :); have q172 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q53 _
          (fun i => (q17 (q66.run (q109.run (q134.run i))) → ℝ) → ℤ) q165 q172 :); have q174 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Play I D) _
          (fun i => q15 (q66.run (q109.run (q134.run i))) × ((q17 (q66.run (q109.run (q134.run i))) → ℝ) → ℤ)) q163 q174 :); have q176 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q175 :);
          have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q58 _ (fun i => ℕ → q15 (q66.run (q109.run (q134.run i))) × ((q17 (q66.run (q109.run (q134.run i))) → ℝ) → ℤ)) q162 q176 :); have q178 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q104 _ (fun i => Fin (q2 (q66.run (q109.run (q134.run i))) * q13 (q66.run (q109.run (q134.run i)))) → ℕ → q15 (q66.run (q109.run
          (q134.run i))) × ((q17 (q66.run (q109.run (q134.run i))) → ℝ) → ℤ)) q154 q178 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q108 _ q107 _ (fun i => q110 (q134.run i)) q179
          (@Rep.reidx _ q108 _ q107 q110 q111 q134) :); have q181 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Trip s) _ q133 _ q135 q180 q136 :); have q182 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
          (Trip s) q104 q107 q133) _ q181 :); have q183 := (@stack._proof_1 I D m (Clock.q c) (ieval path q133) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin m) _ (fun i => Fin (q13 (q66.run (q109.run
          (q134.run i))))) (@Transfer.Prog.models_empty q134.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q134.stage) q157)) :);
          have q185 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q58 _ (fun i => ℕ → q15 (q66.run (q109.run (q134.run i))) × ((q17 (q66.run (q109.run (q134.run i))) → ℝ) → ℤ)) q184 q176 :); have q186 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Choir I D m) _ (fun i => Fin (q13 (q66.run (q109.run (q134.run i)))) → ℕ → q15 (q66.run (q109.run (q134.run i))) × ((q17 (q66.run
          (q109.run (q134.run i))) → ℝ) → ℤ)) q137 q186 :); have q188 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q187 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q63 _ (fun i => Fin (q2 (q66.run
          (q109.run (q134.run i)))) → Fin (q13 (q66.run (q109.run (q134.run i)))) → ℕ → q15 (q66.run (q109.run (q134.run i))) × ((q17 (q66.run (q109.run (q134.run i))) → ℝ) → ℤ)) q154 q188 :); have q190 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ρ.2) (Arr (Trip s) q63) _ path _ (fun i => q67 (q109.run (q134.run i))) q189 (@Rep.reidx _ _ _ path _ (@Rep.reidx _ _ _ path q67 q68 q109) q134) :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
          (Trip s) _ q133 _ q135 q190 q136 :); have q192 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Trip s) q63 path q133) _ q191 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ D _ (fun i => q15 (q66.run
          (q109.run (q134.run i)))) q158 q164 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ I _ (fun i => q17 (q66.run (q109.run (q134.run i)))) q193 q166 :); have q195 := (@Transfer.Prog.models_push q134.stage
          ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Type) × Type) (fun ρ => Fin ρ.1.1.1.2 → Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) q63 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × Type) (fun ρ => Type) q8
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Type) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) m) D) I)
          (ieval path q133) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q66.run (q109.run (q134.run i)))⟩, q13 (q66.run (q109.run (q134.run i)))⟩, q15 (q66.run (q109.run (q134.run i)))⟩, q17 (q66.run (q109.run (q134.run i)))⟩) (fun i => q67 (q109.run
          (q134.run i)) (q135 i)) q194 q192 :); (Transfer.tr_eq _ _ (ieval q107 q133) (stack (ieval path q133)) _ _ q182 (Transfer.Prog.rep_read _ _ _ _ _ q183 _ q195) :) :); (@Transfer.tr_all q109.stage (Trip s) (fun i => (Fin (q2 (q66.run
          (q109.run i))) → (Fin (q4 (q66.run (q109.run i))) → q6 (q66.run (q109.run i)) × Bool) × Fin (q9 (q66.run (q109.run i)))) × q11 (q66.run (q109.run i))) (fun w => ieval q107 w = stack (ieval path w)) (fun i w => q110 i w = fun k =>
          q67 (q109.run i) w (DFunLike.coe (Equiv.symm finProdFinEquiv) k).1 (DFunLike.coe (Equiv.symm finProdFinEquiv) k).2) q132 q197 :) :); have q200 := (@Transfer.tr_ex q66.stage q108 (fun i => (Fin (q2 (q66.run i)) → (Fin (q4
          (q66.run i)) → q6 (q66.run i) × Bool) × Fin (q9 (q66.run i))) × q11 (q66.run i) → Fin (q2 (q66.run i) * q13 (q66.run i)) → ℕ → q15 (q66.run i) × ((q17 (q66.run i) → ℝ) → ℤ)) (fun out => ∀ (w : NSA.Obj.El
          (Trip s)), ieval out w = stack (ieval path w)) (fun i out => ∀ (w : (Fin (q2 (q66.run i)) → (Fin (q4 (q66.run i)) → q6 (q66.run i) × Bool) × Fin (q9 (q66.run i))) × q11 (q66.run i)), out w = fun k => q67 i w (DFunLike.coe
          (Equiv.symm finProdFinEquiv) k).1 (DFunLike.coe (Equiv.symm finProdFinEquiv) k).2) q106 q199 :); have q204 := (fun (q201 : ShelfModel.Sample) => let q202 := (q66.run q201 :); (@q0 (q2 q202) (q4 q202) (q6 q202) (q9 q202) (q11 q202)
          (q13 q202) (q15 q202) (q17 q202) (q67 q201) :) :); (Transfer.doneBase q66.stage _ (Transfer.finish _ _ q200 q204) :) :); (Transfer.discharge _ _ (Arr (Trip s) q63) _ _ q65 q206 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 (Type 1) Type) q208 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q210 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q212 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q214 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q216 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
          (Type 1) Type) q218 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q220 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q222 :)
        exact Transfer.doneClose _ _ q224); clear I D m march T path leg; intro capture capture capture capture capture m D I path); exact ⟨_,fun _ => rfl⟩
  exact ⟨⟨g,back,path,leg,out,piled⟩⟩

namespace March

variable {s} {T : s.I ⟶ᵢ Choir I D m} (μ : s.March T)
variable (j : HFin c.q)

def anchor (x : s.Book) (v : s.I) : s.Trip :=
  ipair x (hsymm (Path.route μ.g x (hval j)) v)

def view (x : s.Book) (v : s.I) (y : s.PathSeed) (z : c.Time) : s.Trip :=
  μ.anchor j (Deck.write x (hval j) (ipair y z)) (walk s.p y c.t v)

theorem legal_anchor : Legal μ.anchor := by unfold anchor; exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Transfer.Prog.plot_read
                                              ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
  (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Book s)) s.I) J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
  (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ =>
  ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Type) (GermKit.U.standard Type) Transfer.Prog.empty s.I) s.I) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.symm ρ.2) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty s.I) s.I) J_2) (Transfer.Prog.plot_read ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ =>
  Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => Path.follow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ)
  (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ =>
  ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net s.I (Chip s)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty s.I) (Chip s)) (Clock.q c)) μ.g) J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
  (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
     (Clock.q c)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))))))) ‹Plot x_2›)))
theorem legal_view : Legal μ.view := by unfold view; exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (Plot.app
                                          (legal_anchor μ J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                          (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ =>
                                          Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if ↑i = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2)
                                          (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push
                                          ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) (Chip s)) J_4) (Transfer.Prog.plot_read
                                          ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                          (fixed ℕ) Transfer.Prog.empty (Clock.q c)) J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
                                          (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ =>
                                          (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2)
                                          (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
                                          (PathSeed s)) (Clock.Time c)) J_4) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹Plot x_4›))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app
                                          (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty s.I) s.I) J_4)
  (Transfer.Prog.plot_read ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) × ℕ) (fun ρ => Equiv.Perm ρ.1.1.1.1.1.2) (fun ρ => Path.follow ρ.1.1.2 ρ.1.2 ρ.2)
     (Transfer.Prog.plot_push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) × (Fin ρ.1.2 → ρ.1.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × (ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2)
    (Net s.I (Hop s.J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty s.I) (Hop s.J)) (Clock.t c)) (Path.stay s.p)) J_4) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (legal_auto
    (Clock.t c) J_4)))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))

set_option maxHeartbeats 4000000 in
/-- Uniform generation from current vertex v (see `here` and `earlier`
for dependence). -/
theorem refresh (f : s.Trip → G.R) (lf : Legal f) :
    ravg f = ravg fun x => ravg fun v => ravg fun y => ravg fun z => f (μ.view j x v y z) := by
  rw [ravg_pair (hf := by exact fun I => lf I) _,Deck.refresh (lf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto s.I J)) (plot_proof fun i => instTestableI s))
                                                                          (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElI s)) (plot_fun fun J_1 r x_1 a => Plot.app (lf J_1) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (Book s)) s.I) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)))) (hval j) _]
  (suffices q0 : ∀ (i : NSA.Obj.El (Deck (Clock.q c) (Chip s))), @Eq (Scale.R G) (@ravg G (Chip s) instHFiniteOfTestable _ (fun j_1 => ravg fun j_2 => f (ipair (Deck.write i (hval j) j_1) j_2))) (ravg fun v => ravg fun y => ravg fun z => f
     (view μ j i v y z)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := Deck (Clock.q c) (Chip s)
      let q5 : (Space.{1}) := internalSpace Dyn
      have q8 := @Scale.Small.testable _ _ (@Clock.small_Time G c)
      have q9 := @testable_prod _ _ (@instTestableTrailTJ G kx C V c s) q8
      have q15 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      have q16 := @instNonemptyElProdObj _ _ (@instNonemptyElJ G kx C V c s) q15
      have q17 := @instNonemptyElProdObj _ _ (@instNonemptyElArr (HFin (Clock.t c)) _ q16) (@Clock.instNonemptyElTime G c)
      have q29 := @instHFiniteOfTestable _ (@instTestableI G kx C V c s)
      have q42 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q47 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)))
      let q57 := Space.witness q5
      have q60 := @instNonemptyElI G kx C V c s
      have q62 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Chip s) q1 :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q6) (fun (q7 : NSA.Obj.El q1.obj) => q9) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) => q9)) :); have q12 := (fun (q11 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ q9 :);
        have q13 := (@Plot.app _ _ _ _ _ _ _ _ q10 q12 (plot_proof q12) :); have q18 := (plot_proof (fun (q14 : NSA.Obj.El q1.obj) => q17) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun (q14 : NSA.Obj.El q1.obj) => q17) q18 :);
        have q59 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q1.obj)) (q22 : NSA.Obj.El q20.obj → NSA.Obj.El (Chip s)) (q23 : Plot q22) => have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) s.I q20 :);
        have q26 := (fun (q25 : NSA.Obj.El q20.obj) => @instTestableI G kx C V c s :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q20) q24) q26 (plot_proof q26) :); have q30 := (plot_proof (fun
        (q28 : NSA.Obj.El q20.obj) => q29) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q27 (fun (q28 : NSA.Obj.El q20.obj) => q29) q30 :); have q33 := (fun (q32 : NSA.Obj.El q20.obj) => @instNonemptyElI G kx C V c s :);
        have q34 := (@Plot.app _ _ _ _ _ _ _ _ q31 q33 (plot_proof q33) :); have q56 := (fun (q35 : Probe) (q36 : NSA.Obj.El (Arr q35.obj q20.obj)) (q37 : NSA.Obj.El q35.obj → NSA.Obj.El s.I) (q38 : Plot q37) => have q41 := (fun
        (q39 : NSA.Obj.El q35.obj) => @ipair._proof_1 (Book s) s.I (Deck.write (q2 (ieval q21 (ieval q36 q39))) (hval j) (q22 (ieval q36 q39))) (q37 q39) :); have q43 := (@legal_auto _ _ _ q42 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Book s)) s.I) q35 :); have q46 := (fun (q44 : NSA.Obj.El q35.obj) => @Deck.write._proof_1
        (Chip s) (Clock.q c) (q2 (ieval q21 (ieval q36 q44))) (hval j) (q22 (ieval q36 q44)) :); have q48 := (@legal_auto _ _ _ q47 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) (Chip s)) (hval j)) q35 :); have q49 := (Plot.app
        (@legal_ieval_const q35.obj q20.obj q36 q35) (plot_id q35) :); have q50 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q48 (Plot.app (Plot.asLegal q23 q35) q49) :); have q51 := (Plot.app
        (@legal_ieval_const q20.obj q1.obj q21 q35) q49 :); have q52 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q50 (Plot.app (Plot.asLegal q4 q35) q51) :); have q53 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
        ρ.1.2) _ _ (fun i => Deck.write (q2 (ieval q21 (ieval q36 i))) (hval j) (q22 (ieval q36 i))) q43 (@Transfer.Prog.plot_read _ _ _ _ _ _ q46 q52) :); have q54 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q53 q38 :);
        (@Plot.app _ _ _ _ _ _ _ _ (lf q35) (fun i => ipair (Deck.write (q2 (ieval q21 (ieval q36 i))) (hval j) (q22 (ieval q36 i))) (q37 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q54) :) :); have q58 := (@plot_fun q20 (fun i =>
        NSA.Obj.El s.I) (fun i x => Scale.R G) q5 q57 (fun i => instLawElInternalSpaceDyn s.I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j_1 => f (ipair (Deck.write (q2 (ieval q21 i)) (hval j) (q22 i)) j_1)) q56 :);
        (Plot.app q34 q58 :) :); have q61 := (@plot_fun q1 (fun i => NSA.Obj.El (Chip s)) (fun i x => Scale.R G) q5 q57 (fun i => instLawElInternalSpaceDyn (Chip s)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j_1 => ravg
        fun j_2 => f (ipair (Deck.write (q2 i) (hval j) j_1) j_2)) q59 :); (Plot.app q19 q61 :)
      have q63 := @instHFiniteOfTestable _ q9
      have q64 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q57 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j_1 => ravg fun j_2 => f (ipair (Deck.write i
        (hval j) j_1) j_2)) q62
      have q65 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.q c)) q63
      have q66 := @instNonemptyElArr (HFin (Clock.q c)) _ q17
      let q67 := HDist.measure (HDist.unif q3)
      have q68 := @HMeasure.slim_of_testable _ q67 (@instTestableBook G kx C V c s)
      have q69 := @instModMassMeasure q3 G (HDist.unif q3)
      have q70 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q67) (fun i => ravg fun j_1 => ravg fun j_2 => f (ipair (Deck.write i (hval j) j_1) j_2)) q64
      have q93 := @instHFiniteOfTestable _ (@instTestableJ G kx C V c s)
      have q94 := @instHFiniteProdObj _ _ q93 (@instHFiniteFixedOfFinite _ Bool.instFinite)
      have q95 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.t c)) q94
      have q130 := instHFiniteHFin (Clock.N c)
      have q131 := @Clock.instNonemptyElTime G c
      have q134 := @instNonemptyElArr (HFin (Clock.t c)) _ q16
      have q136 := fun (q71 : Probe) (q72 : NSA.Obj.El q71.obj → NSA.Obj.El q3) (q73 : Plot q72) => have q74 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) s.I q71 :); have q76 := (fun (q75 : NSA.Obj.El q71.obj) =>
        @instTestableI G kx C V c s :); have q77 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q71) q74) q76 (plot_proof q76) :); have q79 := (plot_proof (fun (q78 : NSA.Obj.El q71.obj) => q29) :);
        have q80 := (@Plot.app _ _ _ _ _ _ _ _ q77 (fun (q78 : NSA.Obj.El q71.obj) => q29) q79 :); have q82 := (plot_proof (fun (q81 : NSA.Obj.El q71.obj) => q60) :); have q83 := (@Plot.app _ _ _ _ _ _ _ _ q80 (fun
        (q81 : NSA.Obj.El q71.obj) => q60) q82 :); have q133 := (fun (q84 : Probe) (q85 : NSA.Obj.El (Arr q84.obj q71.obj)) (q86 : NSA.Obj.El q84.obj → NSA.Obj.El s.I) (q87 : Plot q86) => have q88 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) (PathSeed s) q84 :); have q90 := (fun (q89 : NSA.Obj.El q84.obj) => @instTestableTrailTJ G kx C V c s :); have q91 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q84) q88) q90
        (plot_proof q90) :); have q96 := (plot_proof (fun (q92 : NSA.Obj.El q84.obj) => q95) :); have q97 := (@Plot.app _ _ _ _ _ _ _ _ q91 (fun (q92 : NSA.Obj.El q84.obj) => q95) q96 :); have q99 := (fun (q98 : NSA.Obj.El q84.obj) =>
        @instNonemptyElArr (HFin (Clock.t c)) _ q16 :); have q100 := (@Plot.app _ _ _ _ _ _ _ _ q97 q99 (plot_proof q99) :); have q129 := (fun (q101 : Probe) (q102 : NSA.Obj.El (Arr q101.obj q84.obj))
        (q103 : NSA.Obj.El q101.obj → NSA.Obj.El (PathSeed s)) (q104 : Plot q103) => have q105 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Clock.Time c) q101 :); have q107 := (plot_proof (fun
        (q106 : NSA.Obj.El q101.obj) => q8) :); have q108 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q101) q105) (fun (q106 : NSA.Obj.El q101.obj) => q8) q107 :); have q110 := (fun (q109 : NSA.Obj.El q101.obj) =>
        instHFiniteHFin (Clock.N c) :); have q111 := (@Plot.app _ _ _ _ _ _ _ _ q108 q110 (plot_proof q110) :); have q113 := (fun (q112 : NSA.Obj.El q101.obj) => @Clock.instNonemptyElTime G c :);
        have q114 := (@Plot.app _ _ _ _ _ _ _ _ q111 q113 (plot_proof q113) :); have q127 := (fun (q115 : Probe) (q116 : NSA.Obj.El (Arr q115.obj q101.obj)) (q117 : NSA.Obj.El q115.obj → NSA.Obj.El (Clock.Time c)) (q118 : Plot q117) =>
        have q119 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFin (Clock.q c))) j q115 :); have q120 := (Plot.app (@legal_view G kx C V c I D m s T μ q115) q119 :); have q121 := (Plot.app (@legal_ieval_const q115.obj q101.obj q116 q115)
        (plot_id q115) :); have q122 := (Plot.app (@legal_ieval_const q101.obj q84.obj q102 q115) q121 :); have q123 := (Plot.app (@legal_ieval_const q84.obj q71.obj q85 q115) q122 :); have q124 := (Plot.app q120 (Plot.app
        (Plot.asLegal q73 q115) q123) :); have q125 := (Plot.app q124 (Plot.app (Plot.asLegal q87 q115) q122) :); have q126 := (Plot.app q125 (Plot.app (Plot.asLegal q104 q115) q121) :); (Plot.app (lf q115) (Plot.app q126 q118) :) :);
        have q128 := (@plot_fun q101 (fun i => NSA.Obj.El (Clock.Time c)) (fun i x => Scale.R G) q5 q57 (fun i => instLawElInternalSpaceDyn (Clock.Time c)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i z => f (view μ j (q72
        (ieval q85 (ieval q102 i))) (q86 (ieval q102 i)) (q103 i) z)) q127 :); (Plot.app q114 q128 :) :); have q132 := (@plot_fun q84 (fun i => NSA.Obj.El (PathSeed s)) (fun i x => Scale.R G) q5 q57 (fun i => instLawElInternalSpaceDyn
        (PathSeed s)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i y => ravg fun z => f (view μ j (q72 (ieval q85 i)) (q86 i) y z)) q129 :); (Plot.app q100 q132 :) :); have q135 := (@plot_fun q71 (fun i => NSA.Obj.El s.I)
        (fun i x => Scale.R G) q5 q57 (fun i => instLawElInternalSpaceDyn s.I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i v => ravg fun y => ravg fun z => f (view μ j (q72 i) v y z)) q133 :); (Plot.app q83 q135 :)
      have q137 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q57 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun v => ravg fun y => ravg fun z => f (view μ j i v y z)) q136
      have q138 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q67) (fun i => ravg fun v => ravg fun y => ravg fun z => f (view μ j i v y z)) q137
      have q139 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q68 q69 _ (@instSupportSupp q3 q67)
      have q140 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q70 q138 True.intro q0)); intro x
  rw [ravg_pair (hf := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto s.I J)) (plot_proof fun i => instTestableI s)) (plot_proof fun i => instHFiniteOfTestable))
                            (plot_proof fun i => instNonemptyElI s)) (plot_fun fun J_1 r x_2 a => Plot.app (lf J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2)
    (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Book s)) s.I) J_1) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) × (Fin ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => Fin ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ i => if ↑i = ρ.1.1.2 then ρ.1.2 else ρ.2 i) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c))
    (Chip s)) (hval j)) J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto x J_1)))) ‹Plot x_2›)))) _,ravg_swap
    (hf := by exact fun I_1 => plot_fun fun J r x_1 a => plot_fun fun J_1 r x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Clock.Time c) J_1)) (plot_proof fun i => Scale.Small.testable G
                (Clock.Time c))) (plot_proof fun i => instHFiniteHFin (Clock.N c))) (plot_proof fun i => Clock.instNonemptyElTime c)) (plot_fun fun J_2 r_1 x_3 a => Plot.app (lf J_2) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
    (legal_view μ J_2) (legal_auto j J_2)) (legal_auto x J_2)) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_2)
    (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_3›))) (I:=s.I) _]
  (suffices q0 : ∀ (i : NSA.Obj.El (PathSeed s)), @Eq (Scale.R G) (@ravg G (Clock.Time c) instHFiniteOfTestable _ (fun j_1 => ravg fun j_2 => f (ipair (Deck.write x (hval j) (ipair i j_1)) j_2))) (ravg fun i_1 => ravg fun z => f
     (view μ j x i_1 i z)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := PathSeed s
      let q5 : (Space.{1}) := internalSpace Dyn
      have q8 := @Scale.Small.testable _ _ (@Clock.small_Time G c)
      have q25 := @instHFiniteOfTestable _ (@instTestableI G kx C V c s)
      have q38 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q43 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)))
      let q60 := Space.witness q5
      have q63 := @instNonemptyElI G kx C V c s
      have q65 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Clock.Time c) q1 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q6) (fun (q7 : NSA.Obj.El q1.obj) => q8) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) => q8)) :); have q11 := (fun (q10 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ q8 :);
        have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 q11 (plot_proof q11) :); have q14 := (fun (q13 : NSA.Obj.El q1.obj) => @Clock.instNonemptyElTime G c :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ q12 q14 (plot_proof q14) :); have q62 := (fun
        (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q1.obj)) (q18 : NSA.Obj.El q16.obj → NSA.Obj.El (Clock.Time c)) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) s.I q16 :);
        have q22 := (fun (q21 : NSA.Obj.El q16.obj) => @instTestableI G kx C V c s :); have q23 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q16) q20) q22 (plot_proof q22) :); have q26 := (plot_proof (fun
        (q24 : NSA.Obj.El q16.obj) => q25) :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ q23 (fun (q24 : NSA.Obj.El q16.obj) => q25) q26 :); have q29 := (fun (q28 : NSA.Obj.El q16.obj) => @instNonemptyElI G kx C V c s :);
        have q30 := (@Plot.app _ _ _ _ _ _ _ _ q27 q29 (plot_proof q29) :); have q59 := (fun (q31 : Probe) (q32 : NSA.Obj.El (Arr q31.obj q16.obj)) (q33 : NSA.Obj.El q31.obj → NSA.Obj.El s.I) (q34 : Plot q33) => have q37 := (fun
        (q35 : NSA.Obj.El q31.obj) => @ipair._proof_1 (Book s) s.I (Deck.write x (hval j) (ipair (q2 (ieval q17 (ieval q32 q35))) (q18 (ieval q32 q35)))) (q33 q35) :); have q39 := (@legal_auto _ _ _ q38 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Book s)) s.I) q31 :); have q42 := (fun (q40 : NSA.Obj.El q31.obj) =>
        @Deck.write._proof_1 (Chip s) (Clock.q c) x (hval j) (ipair (q2 (ieval q17 (ieval q32 q40))) (q18 (ieval q32 q40))) :); have q44 := (@legal_auto _ _ _ q43 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) (Chip s)) (hval j)) q31 :); have q47 := (fun
        (q45 : NSA.Obj.El q31.obj) => @ipair._proof_1 q3 (Clock.Time c) (q2 (ieval q17 (ieval q32 q45))) (q18 (ieval q32 q45)) :); have q48 := (@legal_auto _ _ _ q38 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q3) (Clock.Time c)) q31 :); have q49 := (Plot.app (@legal_ieval_const q31.obj q16.obj q32 q31) (plot_id q31) :);
        have q50 := (Plot.app (@legal_ieval_const q16.obj q1.obj q17 q31) q49 :); have q51 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q48 (Plot.app (Plot.asLegal q4 q31) q50) :); have q52 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.2) q51 (Plot.app (Plot.asLegal q19 q31) q49) :); have q53 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q2 (ieval q17 (ieval q32 i))) (q18 (ieval q32 i))) q44
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q52) :); have q54 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Deck (Clock.q c) (Chip s))) x q31 :); have q55 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q53 q54 :);
        have q56 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => Deck.write x (hval j) (ipair (q2 (ieval q17 (ieval q32 i))) (q18 (ieval q32 i)))) q39 (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q55) :);
        have q57 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q56 q34 :); (@Plot.app _ _ _ _ _ _ _ _ (lf q31) (fun i => ipair (Deck.write x (hval j) (ipair (q2 (ieval q17 (ieval q32 i))) (q18 (ieval q32 i)))) (q33 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q57) :) :); have q61 := (@plot_fun q16 (fun i => NSA.Obj.El s.I) (fun i x => Scale.R G) q5 q60 (fun i => instLawElInternalSpaceDyn s.I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun i j_1 => f (ipair (Deck.write x (hval j) (ipair (q2 (ieval q17 i)) (q18 i))) j_1)) q59 :); (Plot.app q30 q61 :) :); have q64 := (@plot_fun q1 (fun i => NSA.Obj.El (Clock.Time c)) (fun i x => Scale.R G) q5 q60 (fun i =>
        instLawElInternalSpaceDyn (Clock.Time c)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j_1 => ravg fun j_2 => f (ipair (Deck.write x (hval j) (ipair (q2 i) j_1)) j_2)) q62 :); (Plot.app q15 q64 :)
      have q66 := @instHFiniteOfTestable _ q8
      have q67 := @Clock.instNonemptyElTime G c
      have q68 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q60 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j_1 => ravg fun j_2 => f (ipair (Deck.write x (hval j)
        (ipair i j_1)) j_2)) q65
      have q69 := @instHFiniteOfTestable _ (@instTestableTrailTJ G kx C V c s)
      have q70 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      have q71 := @instNonemptyElProdObj _ _ (@instNonemptyElJ G kx C V c s) q70
      have q72 := @instNonemptyElArr (HFin (Clock.t c)) _ q71
      let q73 := HDist.measure (HDist.unif q3)
      have q74 := @HMeasure.slim_of_testable _ q73 (@instTestableTrailTJ G kx C V c s)
      have q75 := @instModMassMeasure q3 G (HDist.unif q3)
      have q76 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q73) (fun i => ravg fun j_1 => ravg fun j_2 => f (ipair (Deck.write x (hval j) (ipair i j_1)) j_2)) q68
      have q118 := instHFiniteHFin (Clock.N c)
      have q120 := fun (q77 : Probe) (q78 : NSA.Obj.El q77.obj → NSA.Obj.El q3) (q79 : Plot q78) => have q80 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) s.I q77 :); have q82 := (fun (q81 : NSA.Obj.El q77.obj) =>
        @instTestableI G kx C V c s :); have q83 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q77) q80) q82 (plot_proof q82) :); have q85 := (plot_proof (fun (q84 : NSA.Obj.El q77.obj) => q25) :);
        have q86 := (@Plot.app _ _ _ _ _ _ _ _ q83 (fun (q84 : NSA.Obj.El q77.obj) => q25) q85 :); have q88 := (plot_proof (fun (q87 : NSA.Obj.El q77.obj) => q63) :); have q89 := (@Plot.app _ _ _ _ _ _ _ _ q86 (fun
        (q87 : NSA.Obj.El q77.obj) => q63) q88 :); have q117 := (fun (q90 : Probe) (q91 : NSA.Obj.El (Arr q90.obj q77.obj)) (q92 : NSA.Obj.El q90.obj → NSA.Obj.El s.I) (q93 : Plot q92) => have q94 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) (Clock.Time c) q90 :); have q96 := (plot_proof (fun (q95 : NSA.Obj.El q90.obj) => q8) :); have q97 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q90) q94) (fun (q95 : NSA.Obj.El q90.obj) =>
        q8) q96 :); have q99 := (fun (q98 : NSA.Obj.El q90.obj) => instHFiniteHFin (Clock.N c) :); have q100 := (@Plot.app _ _ _ _ _ _ _ _ q97 q99 (plot_proof q99) :); have q102 := (plot_proof (fun (q101 : NSA.Obj.El q90.obj) => q67) :);
        have q103 := (@Plot.app _ _ _ _ _ _ _ _ q100 (fun (q101 : NSA.Obj.El q90.obj) => q67) q102 :); have q115 := (fun (q104 : Probe) (q105 : NSA.Obj.El (Arr q104.obj q90.obj)) (q106 : NSA.Obj.El q104.obj → NSA.Obj.El (Clock.Time c))
        (q107 : Plot q106) => have q108 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFin (Clock.q c))) j q104 :); have q109 := (Plot.app (@legal_view G kx C V c I D m s T μ q104) q108 :); have q110 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (Deck (Clock.q c) (Chip s))) x q104 :); have q111 := (Plot.app (@legal_ieval_const q104.obj q90.obj q105 q104) (plot_id q104) :); have q112 := (Plot.app (Plot.app q109 q110) (Plot.app (Plot.asLegal q93 q104) q111) :);
        have q113 := (Plot.app (@legal_ieval_const q90.obj q77.obj q91 q104) q111 :); have q114 := (Plot.app q112 (Plot.app (Plot.asLegal q79 q104) q113) :); (Plot.app (lf q104) (Plot.app q114 q107) :) :); have q116 := (@plot_fun q90
        (fun i => NSA.Obj.El (Clock.Time c)) (fun i x => Scale.R G) q5 q60 (fun i => instLawElInternalSpaceDyn (Clock.Time c)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i z => f (view μ j x (q92 i) (q78
        (ieval q91 i)) z)) q115 :); (Plot.app q103 q116 :) :); have q119 := (@plot_fun q77 (fun i => NSA.Obj.El s.I) (fun i x => Scale.R G) q5 q60 (fun i => instLawElInternalSpaceDyn s.I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun i i_1 => ravg fun z => f (view μ j x i_1 (q78 i) z)) q117 :); (Plot.app q89 q119 :)
      have q121 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q60 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun z => f (view μ j x i_1 i z)) q120
      have q122 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q73) (fun i => ravg fun i_1 => ravg fun z => f (view μ j x i_1 i z)) q121
      have q123 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q74 q75 _ (@instSupportSupp q3 q73)
      have q124 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q76 q122 True.intro q0)); intro y
  rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J r x_1 a => plot_fun fun J_1 r x_2 a => Plot.app (lf J_1) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_view μ J_1) (legal_auto j J_1)) (legal_auto x J_1)) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto y J_1)) ‹Plot x_2›)) (I:=s.I) _]
  (suffices q0 : ∀ (i : NSA.Obj.El (Clock.Time c)), (ravg fun j_1 => f (ipair (Deck.write x (hval j) (ipair y i)) j_1)) = ravg fun i_1 => f (view μ j x i_1 y i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := Clock.Time c
      let q5 : (Space.{1}) := internalSpace Dyn
      have q11 := @instHFiniteOfTestable _ (@instTestableI G kx C V c s)
      have q24 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q29 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ)))
      have q34 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
      let q45 := Space.witness q5
      have q47 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) s.I q1 :); have q8 := (fun (q7 : NSA.Obj.El q1.obj) =>
        @instTestableI G kx C V c s :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q6) q8 (plot_proof q8) :); have q12 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => q11) :);
        have q13 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q1.obj) => q11) q12 :); have q15 := (fun (q14 : NSA.Obj.El q1.obj) => @instNonemptyElI G kx C V c s :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 q15
        (plot_proof q15) :); have q44 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q1.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El s.I) (q20 : Plot q19) => have q23 := (fun (q21 : NSA.Obj.El q17.obj) => @ipair._proof_1 (Book s) s.I
        (Deck.write x (hval j) (ipair y (q2 (ieval q18 q21)))) (q19 q21) :); have q25 := (@legal_auto _ _ _ q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty (Book s)) s.I) q17 :); have q28 := (fun (q26 : NSA.Obj.El q17.obj) => @Deck.write._proof_1 (Chip s) (Clock.q c) x (hval j) (ipair y (q2 (ieval q18 q26))) :);
        have q30 := (@legal_auto _ _ _ q29 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) (Chip s)) (hval j)) q17 :); have q33 := (fun (q31 : NSA.Obj.El q17.obj) => @ipair._proof_1 (PathSeed s) q3 y (q2 (ieval q18 q31)) :);
        have q35 := (@legal_auto _ _ _ q34 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (PathSeed s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (PathSeed s)) q3) y) q17 :); have q36 := (Plot.app (@legal_ieval_const q17.obj q1.obj q18 q17) (plot_id q17) :);
        have q37 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q35 (Plot.app (Plot.asLegal q4 q17) q36) :); have q38 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair y (q2 (ieval q18 i))) q30
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q37) :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Deck (Clock.q c) (Chip s))) x q17 :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) q38 q39 :);
        have q41 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => Deck.write x (hval j) (ipair y (q2 (ieval q18 i)))) q25 (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q40) :); have q42 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.2) q41 q20 :); (@Plot.app _ _ _ _ _ _ _ _ (lf q17) (fun i => ipair (Deck.write x (hval j) (ipair y (q2 (ieval q18 i)))) (q19 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q42) :) :); have q46 := (@plot_fun q1 (fun i =>
        NSA.Obj.El s.I) (fun i x => Scale.R G) q5 q45 (fun i => instLawElInternalSpaceDyn s.I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j_1 => f (ipair (Deck.write x (hval j) (ipair y (q2 i))) j_1)) q44 :);
        (Plot.app q16 q46 :)
      have q48 := @instNonemptyElI G kx C V c s
      have q49 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q45 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j_1 => f (ipair (Deck.write x (hval j) (ipair y i)) j_1)) q47
      have q50 := @Scale.Small.testable _ _ (@Clock.small_Time G c)
      have q51 := @instHFiniteOfTestable _ q50
      have q52 := @Clock.instNonemptyElTime G c
      let q53 := HDist.measure (HDist.unif q3)
      have q54 := @HMeasure.slim_of_testable _ q53 q50
      have q55 := @instModMassMeasure q3 G (HDist.unif q3)
      have q56 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q53) (fun i => ravg fun j_1 => f (ipair (Deck.write x (hval j) (ipair y i)) j_1)) q49
      have q82 := fun (q57 : Probe) (q58 : NSA.Obj.El q57.obj → NSA.Obj.El q3) (q59 : Plot q58) => have q60 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) s.I q57 :); have q62 := (fun (q61 : NSA.Obj.El q57.obj) =>
        @instTestableI G kx C V c s :); have q63 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q57) q60) q62 (plot_proof q62) :); have q65 := (plot_proof (fun (q64 : NSA.Obj.El q57.obj) => q11) :);
        have q66 := (@Plot.app _ _ _ _ _ _ _ _ q63 (fun (q64 : NSA.Obj.El q57.obj) => q11) q65 :); have q68 := (plot_proof (fun (q67 : NSA.Obj.El q57.obj) => q48) :); have q69 := (@Plot.app _ _ _ _ _ _ _ _ q66 (fun
        (q67 : NSA.Obj.El q57.obj) => q48) q68 :); have q80 := (fun (q70 : Probe) (q71 : NSA.Obj.El (Arr q70.obj q57.obj)) (q72 : NSA.Obj.El q70.obj → NSA.Obj.El s.I) (q73 : Plot q72) => have q74 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (HFin (Clock.q c))) j q70 :); have q75 := (Plot.app (@legal_view G kx C V c I D m s T μ q70) q74 :); have q76 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Deck (Clock.q c) (Chip s))) x q70 :); have q77 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (PathSeed s)) y q70 :); have q78 := (Plot.app (@legal_ieval_const q70.obj q57.obj q71 q70) (plot_id q70) :); have q79 := (Plot.app (Plot.app (Plot.app (Plot.app q75 q76) q73) q77) (Plot.app
        (Plot.asLegal q59 q70) q78) :); (Plot.app (lf q70) q79 :) :); have q81 := (@plot_fun q57 (fun i => NSA.Obj.El s.I) (fun i x => Scale.R G) q5 q45 (fun i => instLawElInternalSpaceDyn s.I) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => f (view μ j x i_1 y (q58 i))) q80 :); (Plot.app q69 q81 :)
      have q83 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q45 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => f (view μ j x i_1 y i)) q82
      have q84 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q53) (fun i => ravg fun i_1 => f (view μ j x i_1 y i)) q83
      have q85 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q54 q55 _ (@instSupportSupp q3 q53)
      have q86 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q56 q84 True.intro q0)); intro z
  unfold view anchor
  rw [ravg_equiv (hf := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (lf J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Book s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Book s)) s.I) (Deck.write x (hval j) (ipair y z))) J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv s.I s.I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty s.I) s.I) (hsymm (Path.route μ.g (Deck.write x (hval j) (ipair y z)) (hval j)))) J) ‹Plot x_1›))))) (walk ..) (fun v => f (ipair _ (hsymm _ v))),
      ravg_equiv (hf := by exact fun I => plot_fun fun J r x_1 a => Plot.app (lf J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
        (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Book s) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Book s)) s.I) (Deck.write x (hval j) (ipair y z))) J) ‹Plot x_1›)))
        (hsymm _) (fun v => f (ipair _ v))]

variable (x : s.Book) (v : s.I) (y : s.PathSeed) (z : c.Time)

theorem here : μ.path (μ.view j x v y z) j = tremolo (T v) z := by
  rw [leg]
  simp only [view,anchor,ifst_ipair,isnd_ipair]
  rw [Path.route_write _ _ _ _ le_rfl,
    Path.route_step _ _ _ (by (suffices q0 : ∀ (capture : ℕ) (j : Fin capture), j.val < capture from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 (Clock.q c) q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2
                                    (q4.run i))) (q6 : NSA.Rep q4.stage j q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                    (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.q c)) _ j _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.q c) j) _ q8 :);
                                    have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                    (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => q0
                                    (q2 (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.discharge _ _ (HFin (Clock.q c)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                    (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                  exact Transfer.doneClose _ _ q20); clear j here; intro capture j); omega), happly_symm_apply,
    back, ifst_ipair, hsymm_apply_apply]
  congr 1; (suffices q0 : ∀ (capture capture_1 : ℕ) (capture_2 : Type) (capture_3 : ℕ) (j : Fin capture_3) (y : Fin capture_1 → capture_2 × Bool) (z : Fin capture)
              (x : Fin capture_3 → (Fin capture_1 → capture_2 × Bool) × Fin capture), ((fun i => if i.val = j.val then (y, z) else x i) j).2 = z from (by
               set_option backward.isDefEq.respectTransparency false in
               let q8 := GermKit.U.standard Type
               let q14 := HFin (Clock.q c)
               let q24 := PathSeed s
               let q30 := Clock.Time c
               let q51 := Deck.write x (hval j) (ipair y z)
               let q52 := ieval q51 j
               have q67 := @Deck.write._proof_1 (Chip s) (Clock.q c) x (hval j) (ipair y z)
               have q103 := fun (q1 : ShelfModel.Stage) => have q101 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 (Clock.N c) q2) => have q99 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : NSA.Rep q1 (Clock.t c) q4) => have q97 := (fun
                 (q6 : ShelfModel.Sample → Type) (q7 : NSA.Rep q1 s.J q6) => have q95 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : NSA.Rep q1 (Clock.q c) q9) => have q93 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q9
                 (q11.run i))) (q13 : NSA.Rep q11.stage j q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin (Clock.t c)) _ (fun i => Fin (q4 (q11.run i))) (@Transfer.Prog.models_empty q11.stage)
                 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ _ q4 q5 q11))) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                 Type) q8 _ s.J _ (fun i => q6 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q7 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q16
                 (@Transfer.tr_std q11.stage Type Bool) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Hop s.J) _ (fun i => q6
                 (q11.run i) × Bool) q15 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q92 := (fun (q21 : Reidx q11.stage) (q22 : (i : ShelfModel.Sample) → Fin (q4 (q11.run (q21.run i))) → q6
                 (q11.run (q21.run i)) × Bool) (q23 : NSA.Rep q21.stage y q22) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q11.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage)
                 (Rep.reidx (Rep.reidx q3 q11) q21) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q91 := (fun (q27 : Reidx q21.stage) (q28 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q21.run
                 (q27.run i))))) (q29 : NSA.Rep q27.stage z q28) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q11) q21) q27 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q9 (q11.run
                 (q21.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q14 _ (fun i =>
                 Fin (q9 (q11.run (q21.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.t c) _ (fun i => q4 (q11.run (q21.run (q27.run i))))
                 (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q21) q27) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                 Type) q8 _ (HFin (Clock.t c)) _ (fun i => Fin (q4 (q11.run (q21.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.J _ (fun i => q6 (q11.run
                 (q21.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q21) q27) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q38
                 (@Transfer.tr_std q27.stage Type Bool) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Hop s.J) _ (fun i => q6 (q11.run
                 (q21.run (q27.run i))) × Bool) q37 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q24 _ (fun i => Fin (q4 (q11.run (q21.run
                 (q27.run i)))) → q6 (q11.run (q21.run (q27.run i))) × Bool) (@Transfer.Prog.models_empty q27.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q30 _ (fun i => Fin (q2 (q11.run (q21.run
                 (q27.run i))))) q43 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q11) q21) q27))) :);
                 have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Chip s) _ (fun i => (Fin (q4 (q11.run (q21.run (q27.run i)))) → q6 (q11.run
                 (q21.run (q27.run i))) × Bool) × Fin (q2 (q11.run (q21.run (q27.run i))))) q34 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q90 := (fun (q48 : Reidx q27.stage)
                 (q49 : (i : ShelfModel.Sample) → Fin (q9 (q11.run (q21.run (q27.run (q48.run i))))) → (Fin (q4 (q11.run (q21.run (q27.run (q48.run i))))) → q6 (q11.run (q21.run (q27.run (q48.run i)))) × Bool) × Fin (q2 (q11.run (q21.run
                 (q27.run (q48.run i)))))) (q50 : NSA.Rep q48.stage x q49) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin (Clock.t c)) _ (fun i => Fin (q4 (q11.run (q21.run (q27.run (q48.run i))))))
                 (@Transfer.Prog.models_empty q48.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
                 (Rep.reidx q5 q11) q21) q27) q48))) :); have q54 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q21) q27) q48 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ s.J _ (fun i => q6 (q11.run (q21.run
                 (q27.run (q48.run i))))) (@Transfer.Prog.models_empty q48.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Bit _ (fun i => Bool) q55 (@Transfer.tr_std q48.stage Type Bool) :);
                 have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Hop s.J) _ (fun i => q6 (q11.run (q21.run (q27.run
                 (q48.run i)))) × Bool) q53 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q24 _ (fun i => Fin (q4 (q11.run (q21.run
                 (q27.run (q48.run i))))) → q6 (q11.run (q21.run (q27.run (q48.run i)))) × Bool) (@Transfer.Prog.models_empty q48.stage) q59 :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q21) q27) q48 :);
                 have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q11.run (q21.run (q27.run (q48.run i))))) (@Transfer.Prog.models_empty q48.stage) q61 :);
                 have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q30 _ (fun i => Fin (q2 (q11.run (q21.run (q27.run (q48.run i)))))) q60 q63 :);
                 have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q14 _ (fun i => Fin (q9 (q11.run (q21.run (q27.run (q48.run i)))))) (@Transfer.Prog.models_empty q48.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ _ _ _ _ q31 q48))) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Chip s) _ (fun i => (Fin (q4
                 (q11.run (q21.run (q27.run (q48.run i))))) → q6 (q11.run (q21.run (q27.run (q48.run i)))) × Bool) × Fin (q2 (q11.run (q21.run (q27.run (q48.run i)))))) q65 (@Transfer.Prog.rep_readType _ _ _ _ _ q64) :);
                 have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q9 (q11.run (q21.run (q27.run (q48.run i))))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q31 q48) :); have q69 := (Rep.reidx
                 (Rep.reidx (Rep.reidx q13 q21) q27) q48 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q14 _ j _ (fun i => q12 (q21.run (q27.run (q48.run i)))) q68 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
                 (@hval._proof_1 (Clock.q c) j) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Chip s) _ (fun i => (Fin (q4 (q11.run (q21.run (q27.run (q48.run i))))) → q6 (q11.run (q21.run (q27.run
                 (q48.run i)))) × Bool) × Fin (q2 (q11.run (q21.run (q27.run (q48.run i)))))) q68 (@Transfer.Prog.rep_readType _ _ _ _ _ q64) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q12
                 (q21.run (q27.run (q48.run i)))).val) q72 q71 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q24 _ y _ (fun i => q22 (q27.run (q48.run i))) q64 (@Rep.reidx _ q24 _ y _
                 (@Rep.reidx _ q24 _ y q22 q23 q27) q48) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q30 _ z _ (fun i => q28 (q48.run i)) q74 (Rep.reidx q29 q48) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _
                 (@ipair._proof_1 q24 q30 y z) _ q75 :); have q77 := (@Transfer.Prog.models_push q48.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (Chip s) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type)
                 (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) (Chip s)) (hval j)) (ipair y z) (fun i =>
                 ⟨⟨⟨PUnit.unit, q9 (q11.run (q21.run (q27.run (q48.run i))))⟩, (Fin (q4 (q11.run (q21.run (q27.run (q48.run i))))) → q6 (q11.run (q21.run (q27.run (q48.run i)))) × Bool) × Fin (q2 (q11.run (q21.run (q27.run
                 (q48.run i)))))⟩, (q12 (q21.run (q27.run (q48.run i)))).val⟩) (fun i => (q22 (q27.run (q48.run i)), q28 (q48.run i))) q73 q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Deck (Clock.q c)
                 (Chip s)) _ x _ q49 q77 q50 :); have q79 := (@Transfer.Prog.models_push q48.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q14 (Chip s)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                 Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q14) (Chip s)) q51 (fun i => ⟨⟨PUnit.unit, Fin (q9 (q11.run (q21.run (q27.run (q48.run i)))))⟩, (Fin (q4 (q11.run (q21.run (q27.run
                 (q48.run i))))) → q6 (q11.run (q21.run (q27.run (q48.run i)))) × Bool) × Fin (q2 (q11.run (q21.run (q27.run (q48.run i)))))⟩) (fun i i_1 => if i_1.val = (q12 (q21.run (q27.run (q48.run i)))).val then (q22 (q27.run
                 (q48.run i)), q28 (q48.run i)) else q49 i i_1) q66 (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q78) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ j _ (fun i => q12 (q21.run (q27.run
                 (q48.run i)))) q79 q69 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 (Chip s) q51 j) _ q80 :); have q82 := (@Transfer.Prog.models_push q48.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                 ρ.1.2 × ρ.2) (ProdObj q24 q30) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q24) q30) q52 (fun i => ⟨⟨PUnit.unit, Fin (q4 (q11.run
                 (q21.run (q27.run (q48.run i))))) → q6 (q11.run (q21.run (q27.run (q48.run i)))) × Bool⟩, Fin (q2 (q11.run (q21.run (q27.run (q48.run i)))))⟩) (fun i => if (q12 (q21.run (q27.run (q48.run i)))).val = (q12 (q21.run (q27.run
                 (q48.run i)))).val then (q22 (q27.run (q48.run i)), q28 (q48.run i)) else q49 i (q12 (q21.run (q27.run (q48.run i))))) q64 q81 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q24 q30 q52) _ q82 :);
                 have q84 := (Transfer.tr_eq _ _ (isnd q52) _ _ _ q83 (Rep.reidx q29 q48) :); have q88 := (fun (q85 : ShelfModel.Sample) => let q86 := (q11.run (q21.run (q27.run (q48.run q85))) :); (q0 (q2 q86) (q4 q86) (q6 q86) (q9 q86)
                 (q12 (q21.run (q27.run (q48.run q85)))) (q22 (q27.run (q48.run q85))) (q28 (q48.run q85)) (q49 q85) :) :); (Transfer.doneBase q48.stage _ (Transfer.finish _ _ q84 q88) :) :); (Transfer.discharge _ _
                 (Book s) _ _ q47 q90 :) :); (Transfer.discharge _ _ q30 _ _ q26 q91 :) :); (Transfer.discharge _ _ q24 _ _ q20 q92 :) :); (Transfer.discharge _ _ q14 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q9 (@Transfer.Prog.models_empty q1) q10)) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _
                 (@Transfer.tr_std q1 (Type 1) Type) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q101 :)
               exact Transfer.doneClose _ _ q103); clear j x y z here; intro capture capture capture capture j y z x); simp

set_option maxHeartbeats 4000000 in
theorem earlier (i : HFin c.q) (h : hval i < hval j) :
    μ.path (μ.view j x v y z) i = μ.path (μ.anchor j x (walk s.p y c.t v)) i := by
  rw [leg,leg]
  simp only [view,anchor,ifst_ipair,isnd_ipair]
  rw [Path.route_write _ _ _ _ le_rfl, Path.route_write _ _ _ _ (by (suffices q0 : ∀ (capture : ℕ) (i j : Fin capture), i.val < j.val → i.val + 1 ≤ j.val from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 (Clock.q c) q2) => have q34 := (fun (q4 : Reidx q1)
                                                                          (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : NSA.Rep q4.stage i q5) => have q32 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2
                                                                          (q4.run (q7.run i)))) (q9 : NSA.Rep q7.stage j q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q4.run
                                                                          (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin
                                                                          (Clock.q c)) _ i _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.q c) i) _ q11 :);
                                                                          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5 (q7.run i)).val) (@Transfer.Prog.models_empty q7.stage) q12 :);
                                                                          have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.q c)) _ j _ q8 q10 q9 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1
                                                                          (Clock.q c) j) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q8 i).val) q13 q15 :);
                                                                          have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q31 := (fun (q18 : Reidx q7.stage) (q19 : ∀ (i : ShelfModel.Sample), (q5 (q7.run
                                                                          (q18.run i))).val < (q8 (q18.run i)).val) => have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.q c) i) _
                                                                          (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ _ _
                                                                          (Rep.reidx (Rep.reidx q3 q4) q7) q18)) (@Rep.reidx _ _ _ i _ (Rep.reidx q6 q7) q18)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _
                                                                          (fun i => (q5 (q7.run (q18.run i))).val) (@Transfer.Prog.models_empty q18.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _
                                                                          (fun i => 1) q21 (@Transfer.tr_std q18.stage ℕ 1) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q22 :);
                                                                          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i => (q5 (q7.run (q18.run i))).val + 1)
                                                                          (@Transfer.Prog.models_empty q18.stage) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.q c) j) _
                                                                          (@Transfer.Prog.models_push _ _ _ _ _ j _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ _ _
                                                                          (Rep.reidx (Rep.reidx q3 q4) q7) q18)) (@Rep.reidx _ _ _ j q8 q9 q18)) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q8
                                                                          (q18.run i)).val) q24 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :); have q29 := (fun (q28 : ShelfModel.Sample) => q0 _ _ _
                                                                          (q19 q28) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q27 q29) :) :); (Transfer.dischargeProof _ _ _ h _ q17 q31 :) :); (Transfer.discharge _ _ (HFin
                                                                          (Clock.q c)) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                                                                          (@Rep.reidx q1 _ _ _ q2 q3 q4))) q32 :) :); (Transfer.discharge _ _ (HFin (Clock.q c)) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                          (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
                                                                        exact Transfer.doneClose _ _ q38); clear j earlier i h; intro capture i j h); omega)]
  congr 1; (suffices q0 : ∀ (capture : ℕ) (i j : Fin capture), i.val < j.val → ∀ (capture_1 capture_2 : ℕ) (capture_3 : Type) (y : Fin capture_2 → capture_3 × Bool) (z : Fin capture_1)
              (x : Fin capture → (Fin capture_2 → capture_3 × Bool) × Fin capture_1), ((fun i => if i.val = j.val then (y, z) else x i) i).2 = (x i).2 from (by
               set_option backward.isDefEq.respectTransparency false in
               let q7 := HFin (Clock.q c)
               let q27 := GermKit.U.standard Type
               let q39 := PathSeed s
               let q43 := Clock.Time c
               let q65 := Deck.write x (hval j) (ipair y z)
               let q66 := ieval q65 i
               have q81 := @Deck.write._proof_1 (Chip s) (Clock.q c) x (hval j) (ipair y z)
               have q124 := fun (q1 : ShelfModel.Stage) => have q122 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 (Clock.q c) q2) => have q120 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                 (q6 : NSA.Rep q4.stage i q5) => have q118 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q8.run i)))) (q10 : NSA.Rep q8.stage j q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                 (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q7 _ i _ (fun i => q5
                 (q8.run i)) q11 (Rep.reidx q6 q8) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.q c) i) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5
                 (q8.run i)).val) (@Transfer.Prog.models_empty q8.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q7 _ j _ q9 q11 q10 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1
                 (Clock.q c) j) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q9 i).val) q14 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q17 :);
                 have q117 := (fun (q19 : Reidx q8.stage) (q20 : ∀ (i : ShelfModel.Sample), (q5 (q8.run (q19.run i))).val < (q9 (q19.run i)).val) => have q115 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : NSA.Rep q19.stage
                 (Clock.N c) q21) => have q113 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : NSA.Rep q19.stage (Clock.t c) q23) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.t c) _ q23
                 (@Transfer.Prog.models_empty q19.stage) q24 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (HFin (Clock.t c)) _ (fun i => Fin
                 (q23 i)) (@Transfer.Prog.models_empty q19.stage) q29 :); have q111 := (fun (q25 : ShelfModel.Sample → Type) (q26 : NSA.Rep q19.stage s.J q25) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ s.J _ q25
                 (@Transfer.Prog.models_empty q19.stage) q26 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ Bit _ (fun i => Bool) q31 (@Transfer.tr_std q19.stage Type Bool) :); have q33 := (Transfer.Prog.rep_readType _
                 (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (Hop s.J) _ (fun i => q25 i × Bool) q30 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :);
                 have q110 := (fun (q36 : Reidx q19.stage) (q37 : (i : ShelfModel.Sample) → Fin (q23 (q36.run i)) → q25 (q36.run i) × Bool) (q38 : NSA.Rep q36.stage y q37) => have q108 := (fun (q40 : Reidx q36.stage)
                 (q41 : (i : ShelfModel.Sample) → Fin (q21 (q36.run (q40.run i)))) (q42 : NSA.Rep q40.stage z q41) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q4.run (q8.run (q19.run
                 (q36.run (q40.run i)))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q8) q19) q36) q40) :);
                 have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q7 _ (fun i => Fin (q2 (q4.run (q8.run (q19.run (q36.run (q40.run i)))))))
                 (@Transfer.Prog.models_empty q40.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.t c) _ (fun i => q23 (q36.run (q40.run i))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx
                 (Rep.reidx q24 q36) q40) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (HFin (Clock.t c)) _ (fun i => Fin (q23 (q36.run
                 (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ s.J _ (fun i => q25 (q36.run (q40.run i))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx
                 (Rep.reidx q26 q36) q40) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ Bit _ (fun i => Bool) q50 (@Transfer.tr_std q40.stage Type Bool) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 ρ.1.2 × ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (Hop s.J) _ (fun i => q25 (q36.run (q40.run i)) × Bool) q49 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 ρ.1.2 → ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q39 _ (fun i => Fin (q23 (q36.run (q40.run i))) → q25 (q36.run (q40.run i)) × Bool) (@Transfer.Prog.models_empty q40.stage) q54 :);
                 have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q21 (q36.run (q40.run i))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q22 q36) q40) :);
                 have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q43 _ (fun i => Fin (q21 (q36.run (q40.run i)))) q55 q57 :);
                 have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (Chip s) _ (fun i => (Fin (q23 (q36.run (q40.run i))) → q25 (q36.run
                 (q40.run i)) × Bool) × Fin (q21 (q36.run (q40.run i)))) q46 q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q107 := (fun (q62 : Reidx q40.stage) (q63 : (i : ShelfModel.Sample) → Fin
                 (q2 (q4.run (q8.run (q19.run (q36.run (q40.run (q62.run i))))))) → (Fin (q23 (q36.run (q40.run (q62.run i)))) → q25 (q36.run (q40.run (q62.run i))) × Bool) × Fin (q21 (q36.run (q40.run (q62.run i)))))
                 (q64 : NSA.Rep q62.stage x q63) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (HFin (Clock.t c)) _ (fun i => Fin (q23 (q36.run (q40.run (q62.run i))))) (@Transfer.Prog.models_empty q62.stage)
                 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q62.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q24 q36) q40) q62))) :);
                 have q68 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q36) q40) q62 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ s.J _ (fun i => q25 (q36.run (q40.run (q62.run i))))
                 (@Transfer.Prog.models_empty q62.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ Bit _ (fun i => Bool) q69 (@Transfer.tr_std q62.stage Type Bool) :); have q71 := (Transfer.Prog.rep_readType _
                 (fun ρ => ρ.1.2 × ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (Hop s.J) _ (fun i => q25 (q36.run (q40.run (q62.run i))) × Bool) q67 q71 :); have q73 := (Transfer.Prog.rep_readType _
                 (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q39 _ (fun i => Fin (q23 (q36.run (q40.run (q62.run i)))) → q25 (q36.run (q40.run (q62.run i))) × Bool)
                 (@Transfer.Prog.models_empty q62.stage) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q43 _ (fun i => Fin (q21 (q36.run (q40.run (q62.run i))))) q74 (@Transfer.Prog.rep_readType _ _ _ _ _
                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q62.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q22 q36) q40) q62))) :); have q76 := (Rep.reidx (@Rep.reidx _ _ _ _ _
                 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q8) q19) q36) q40) q62 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q4.run (q8.run (q19.run
                 (q36.run (q40.run (q62.run i))))))) (@Transfer.Prog.models_empty q62.stage) q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
                 Type) q27 _ q7 _ (fun i => Fin (q2 (q4.run (q8.run (q19.run (q36.run (q40.run (q62.run i)))))))) (@Transfer.Prog.models_empty q62.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (Chip s) _
                 (fun i => (Fin (q23 (q36.run (q40.run (q62.run i)))) → q25 (q36.run (q40.run (q62.run i))) × Bool) × Fin (q21 (q36.run (q40.run (q62.run i))))) q79 (@Transfer.Prog.rep_readType _ _ _ _ _ q75) :); have q82 := (Rep.reidx
                 (@Rep.reidx _ q7 _ j _ (@Rep.reidx _ q7 _ j _ (@Rep.reidx _ q7 _ j q9 q10 q19) q36) q40) q62 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q7 _ j _ (fun i => q9 (q19.run (q36.run (q40.run
                 (q62.run i))))) q77 q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.q c) j) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (Chip s) _ (fun i => (Fin (q23 (q36.run
                 (q40.run (q62.run i)))) → q25 (q36.run (q40.run (q62.run i))) × Bool) × Fin (q21 (q36.run (q40.run (q62.run i))))) q77 (@Transfer.Prog.rep_readType _ _ _ _ _ q75) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                 (fixed ℕ) _ (hval j) _ (fun i => (q9 (q19.run (q36.run (q40.run (q62.run i))))).val) q85 q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q39 _ y _ (fun i => q37 (q40.run (q62.run i))) q75
                 (@Rep.reidx _ q39 _ y _ (@Rep.reidx _ q39 _ y q37 q38 q40) q62) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q43 _ z _ (fun i => q41 (q62.run i)) q87 (Rep.reidx q42 q62) :);
                 have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q39 q43 y z) _ q88 :); have q90 := (@Transfer.Prog.models_push q62.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (Chip s)
                 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q27 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                 (Clock.q c)) (Chip s)) (hval j)) (ipair y z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q19.run (q36.run (q40.run (q62.run i))))))⟩, (Fin (q23 (q36.run (q40.run (q62.run i)))) → q25 (q36.run (q40.run
                 (q62.run i))) × Bool) × Fin (q21 (q36.run (q40.run (q62.run i))))⟩, (q9 (q19.run (q36.run (q40.run (q62.run i))))).val⟩) (fun i => (q37 (q40.run (q62.run i)), q41 (q62.run i))) q86 q89 :);
                 have q91 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Deck (Clock.q c) (Chip s)) _ x _ q63 q90 q64 :); have q92 := (@Transfer.Prog.models_push q62.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                 ρ.1.2 → ρ.2) (Arr q7 (Chip s)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q27 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q27 Transfer.Prog.empty q7) (Chip s)) q65 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q4.run
                 (q8.run (q19.run (q36.run (q40.run (q62.run i)))))))⟩, (Fin (q23 (q36.run (q40.run (q62.run i)))) → q25 (q36.run (q40.run (q62.run i))) × Bool) × Fin (q21 (q36.run (q40.run (q62.run i))))⟩) (fun i i_1 => if i_1.val = (q9
                 (q19.run (q36.run (q40.run (q62.run i))))).val then (q37 (q40.run (q62.run i)), q41 (q62.run i)) else q63 i i_1) q80 (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q91) :); have q93 := (Rep.reidx (@Rep.reidx _ q7 _ i _
                 (@Rep.reidx _ q7 _ i _ (@Rep.reidx _ q7 _ i _ (Rep.reidx q6 q8) q19) q36) q40) q62 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ i _ (fun i => q5 (q8.run (q19.run (q36.run (q40.run
                 (q62.run i)))))) q92 q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 (Chip s) q65 i) _ q94 :); have q96 := (@Transfer.Prog.models_push q62.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                 ρ.1.2 × ρ.2) (ProdObj q39 q43) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q27 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q27 Transfer.Prog.empty q39) q43) q66 (fun i => ⟨⟨PUnit.unit, Fin (q23 (q36.run
                 (q40.run (q62.run i)))) → q25 (q36.run (q40.run (q62.run i))) × Bool⟩, Fin (q21 (q36.run (q40.run (q62.run i))))⟩) (fun i => if (q5 (q8.run (q19.run (q36.run (q40.run (q62.run i)))))).val = (q9 (q19.run (q36.run (q40.run
                 (q62.run i))))).val then (q37 (q40.run (q62.run i)), q41 (q62.run i)) else q63 i (q5 (q8.run (q19.run (q36.run (q40.run (q62.run i))))))) q75 q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _
                 (@isnd._proof_1 q39 q43 q66) _ q96 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 (Chip s) x i) _ (@Transfer.Prog.models_push _ _ _ q7 _ i _ _
                 (@Transfer.Prog.models_push _ _ _ _ _ x _ q63 q80 q64) q93) :); have q99 := (@Transfer.Prog.models_push q62.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj q39 q43) (Transfer.Prog.push
                 ((_ : PUnit.{1}) × Type) (fun ρ => Type) q27 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q27 Transfer.Prog.empty q39) q43) (ieval x i) (fun i => ⟨⟨PUnit.unit, Fin (q23 (q36.run (q40.run (q62.run i)))) → q25 (q36.run
                 (q40.run (q62.run i))) × Bool⟩, Fin (q21 (q36.run (q40.run (q62.run i))))⟩) (fun i => q63 i (q5 (q8.run (q19.run (q36.run (q40.run (q62.run i))))))) q75 q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _
                 (@isnd._proof_1 q39 q43 (ieval x i)) _ q99 :); have q101 := (Transfer.tr_eq _ _ (isnd q66) (isnd (ieval x i)) _ _ q97 q100 :); have q105 := (fun (q102 : ShelfModel.Sample) => let q103 := (q36.run (q40.run
                 (q62.run q102)) :); (q0 _ _ _ (q20 q103) (q21 q103) (q23 q103) (q25 q103) (q37 (q40.run (q62.run q102))) (q41 (q62.run q102)) (q63 q102) :) :); (Transfer.doneBase q62.stage _ (Transfer.finish _ _ q101 q105) :) :);
                 (Transfer.discharge _ _ (Book s) _ _ q61 q107 :) :); (Transfer.discharge _ _ q43 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                 (@Rep.reidx _ _ _ _ q21 q22 q36))) q108 :) :); (Transfer.discharge _ _ q39 _ _ q35 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage (Type 1) Type) q111 :) :); (Transfer.dischargeFixed _ _ _ _ _
                 (@Transfer.tr_std q19.stage Type ℕ) q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage Type ℕ) q115 :) :); (Transfer.dischargeProof _ _ _ h _ q18 q117 :) :); (Transfer.discharge _ _ q7 _ _
                 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q118 :) :); (Transfer.discharge _ _ q7 _ _
                 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q122 :)
               exact Transfer.doneClose _ _ q124); clear j x y z earlier i h; intro capture i j h capture capture capture y z x); simp [h.ne]

variable [G.Small (HFin c.q)] [G.Small (HFin (c.q*m))] [c.Fast]

variable [G.Small (HFin m)]
set_option maxHeartbeats 4000000 in
/-- Payout for stack: decouple tip against returned flag computed
from endpoint at previous position; pay stock evolution via `tip_covers`. -/
theorem cue (r : Rig I D c X Z) (p : ℝˢ) (l : 0 ≤ p) (u : p ≤ 1)
    (len : k < c.M) (vol : V.dim ≼ₐ[c.d] 1) (embed : Embeds (Stage X k) V)
    (b : G.R) (pay : Cue r k T p b) :
    Cue r k μ.out p (G.res c.q * b) := by
  have size := embed.vol vol
  apply tally l u (by (set_option backward.isDefEq.respectTransparency false in
                       have q3 := @Scale.instIsStrictOrderedRingR G
                       let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                       have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                       have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.res G (hnatCast (Clock.q c))) fun h => Tropic.Step.cost q4 (Scale.res G (hnatCast
                         (Clock.q c)))) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                       have q8 := Tropic.Mag.ofUnit _ _ (Scale.res G (hnatCast (Clock.q c))) _ (Tropic.Mag.ofOne _ _ _ q7)
                       have q9 := Tropic.Mag.rootMark q4 (Scale.res G (hnatCast (Clock.q c)))
                       have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.res G (hnatCast (Clock.q c))) fun h => Tropic.Step.cost q4 (Scale.res G (hnatCast
                         (Clock.q c)))) }) 2 (Tropic.Step.cost q4 (Scale.res G (hnatCast (Clock.q c)))) 7 rfl rfl
                       have q11 := Tropic.Step.cost_lb q4 (Scale.res G (hnatCast (Clock.q c)))
                       have q13 := Tropic.Mag.twoMark q4 (Scale.res G (hnatCast (Clock.q c)))
                       have q16 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.res G (hnatCast (Clock.q c))) fun h => Tropic.Step.cost q4 (Scale.res G (hnatCast
                         (Clock.q c)))) }) 1 (Scale.res G (hnatCast (Clock.q c))) 7 rfl rfl
                       have q17 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.res G (hnatCast (Clock.q c))) fun h => Tropic.Step.cost q4 (Scale.res G (hnatCast
                         (Clock.q c)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                       have q19 := fun (q1 : ¬Grow (Clock.d c) (Scale.res G (hnatCast (Clock.q c))) 1) => have q12 := (Tropic.Step.cmp_z q4 (Scale.res G (hnatCast (Clock.q c))) (Scale.res G (hnatCast (Clock.q c)))
                         (Tropic.Step.one q4) q1 :); have q14 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ _ q10 q11 q12 q13 :); have q15 := (Tropic.Mag.plus _ _ _ _
                         (Tropic.Mag.marked _ _ _ _ _ q10 q9) _ q14 :); have q18 := (Tropic.Mag.forceOut q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.res G (hnatCast (Clock.q c)))
                         fun h => Tropic.Step.cost q4 (Scale.res G (hnatCast (Clock.q c)))) }) (Scale.res G (hnatCast (Clock.q c))) (Scale.res G (hnatCast (Clock.q c))) (Tropic.Step.one q4) (Tropic.Pack.spot (Nat.pow 7 0)) q7 (Scale.res G
                         (hnatCast (Clock.q c))) (Tropic.Pack.spot (Nat.pow 7 1)) q16 q1 q6 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) (Tropic.Mag.plus _ _ _ _ q8 _ q15) q17 :); (Tropic.Mag.finish _ _ q18 :)
                       exact Classical.byContradiction q19)) r μ.path _ μ.piled
  intro U h j i
  rw [μ.refresh (lf := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (legal_stock J) (Plot.app (Plot.app (Plot.app (Rig.legal_pool r J) (legal_auto U J)) (legal_auto
                            (hval j + 1) J)) (Plot.app (legal_ieval_const μ.path J) ‹Plot x›))) (legal_auto i J))) (plot_reval (legal_auto (Stop k) J) (legal_auto (HDist.measure (cool p m i)) J) (Plot.app (legal_stock J) (Plot.app (Plot.app
    (Plot.app (Rig.legal_pool r J) (legal_auto U J)) (legal_auto (hval j) J)) (Plot.app (legal_ieval_const μ.path J) ‹Plot x›))))) j _]
  (suffices q0 : ∀ (i_1 : NSA.Obj.El (Book s)), AlmostLE (Clock.d c) (ravg fun v => ravg fun y => ravg fun z => stock (Rig.pool r U (hval j + 1) (ieval μ.path (view μ j i_1 v y z))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j)
     (ieval μ.path (view μ j i_1 v y z))))) b from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ _ qi3
      let q4 : (Space.{1}) := internalSpace Dyn
      have q10 := @instHFiniteOfTestable _ (@instTestableI G kx C V c s)
      have q24 := @instHFiniteOfTestable _ (@instTestableJ G kx C V c s)
      have q25 := @instHFiniteProdObj _ _ q24 (@instHFiniteFixedOfFinite _ Bool.instFinite)
      have q26 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.t c)) q25
      have q30 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      have q31 := @instNonemptyElProdObj _ _ (@instNonemptyElJ G kx C V c s) q30
      have q40 := @Scale.Small.testable _ _ (@Clock.small_Time G c)
      have q69 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qi1)
      have q70 := @HMeasure.slim_of_testable _ (HDist.measure (cool p m i)) q69
      let q80 := Space.witness q4
      have q83 := instHFiniteHFin (Clock.N c)
      have q84 := @Clock.instNonemptyElTime G c
      have q87 := @instNonemptyElArr (HFin (Clock.t c)) _ q31
      have q89 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Book s)) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) s.I q1 :); have q7 := (fun (q6 : NSA.Obj.El q1.obj) =>
        @instTestableI G kx C V c s :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q5) q7 (plot_proof q7) :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ q8 (fun (q9 : NSA.Obj.El q1.obj) => q10) (plot_proof (fun
        (q9 : NSA.Obj.El q1.obj) => q10)) :); have q13 := (fun (q12 : NSA.Obj.El q1.obj) => @instNonemptyElI G kx C V c s :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q11 q13 (plot_proof q13) :); have q86 := (fun (q15 : Probe)
        (q16 : NSA.Obj.El (Arr q15.obj q1.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El s.I) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (PathSeed s) q15 :); have q21 := (fun
        (q20 : NSA.Obj.El q15.obj) => @instTestableTrailTJ G kx C V c s :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q15) q19) q21 (plot_proof q21) :); have q27 := (plot_proof (fun (q23 : NSA.Obj.El q15.obj) =>
        q26) :); have q28 := (@Plot.app _ _ _ _ _ _ _ _ q22 (fun (q23 : NSA.Obj.El q15.obj) => q26) q27 :); have q32 := (fun (q29 : NSA.Obj.El q15.obj) => @instNonemptyElArr (HFin (Clock.t c)) _ q31 :);
        have q33 := (@Plot.app _ _ _ _ _ _ _ _ q28 q32 (plot_proof q32) :); have q82 := (fun (q34 : Probe) (q35 : NSA.Obj.El (Arr q34.obj q15.obj)) (q36 : NSA.Obj.El q34.obj → NSA.Obj.El (PathSeed s)) (q37 : Plot q36) =>
        have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Clock.Time c) q34 :); have q41 := (plot_proof (fun (q39 : NSA.Obj.El q34.obj) => q40) :); have q42 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q34) q38) (fun (q39 : NSA.Obj.El q34.obj) => q40) q41 :); have q44 := (fun (q43 : NSA.Obj.El q34.obj) => instHFiniteHFin (Clock.N c) :); have q45 := (@Plot.app _ _ _ _ _ _ _ _ q42 q44 (plot_proof q44) :);
        have q47 := (fun (q46 : NSA.Obj.El q34.obj) => @Clock.instNonemptyElTime G c :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ q45 q47 (plot_proof q47) :); have q79 := (fun (q49 : Probe) (q50 : NSA.Obj.El (Arr q49.obj q34.obj))
        (q51 : NSA.Obj.El q49.obj → NSA.Obj.El (Clock.Time c)) (q52 : Plot q51) => have q53 := (@Rig.legal_pool _ kx C c I D X Z _ _ qi3 qi1 _ qi2 r q49 :); have q54 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U q49 :);
        have q55 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j + 1) q49 :); have q56 := (@legal_ieval_const (Trip s) (Setlist (Clock.q c) I D m) μ.path q49 :); have q57 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFin
        (Clock.q c))) j q49 :); have q58 := (Plot.app (@legal_view G kx C V c I D m s T μ q49) q57 :); have q59 := (Plot.app (@legal_ieval_const q49.obj q34.obj q50 q49) (plot_id q49) :); have q60 := (Plot.app
        (@legal_ieval_const q34.obj q15.obj q35 q49) q59 :); have q61 := (Plot.app (@legal_ieval_const q15.obj q1.obj q16 q49) q60 :); have q62 := (Plot.app q58 (Plot.app (Plot.asLegal q3 q49) q61) :); have q63 := (Plot.app q62 (Plot.app
        (Plot.asLegal q18 q49) q60) :); have q64 := (Plot.app q63 (Plot.app (Plot.asLegal q37 q49) q59) :); have q65 := (Plot.app (Plot.app (Plot.app q53 q54) q55) (Plot.app q56 (Plot.app q64 q52)) :); have q66 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (Stop k)) i q49 :); have q67 := (Plot.app (Plot.app (@legal_stock _ kx C X _ qi1 q49) q65) q66 :); have q72 := (fun (q71 : NSA.Obj.El q49.obj) => @instModMassMeasure (Stop k) G (cool p m i) :);
        have q73 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Stop k) q49 :); have q74 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HMeasure (Stop k))) (HDist.measure (cool p m i)) q49 :);
        have q75 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j) q49 :); have q76 := (Plot.app (Plot.app (Plot.app q53 q54) q75) (Plot.app q56 (Plot.app q64 q52)) :); have q77 := (@plot_reval _ _ _ _ (fun
        (q68 : NSA.Obj.El q49.obj) => q70) _ q72 q73 q74 (Plot.app (@legal_stock _ kx C X _ qi1 q49) q76) :); (Plot.app (Plot.app (@Scale.legal_sub G q49) q67) q77 :) :); have q81 := (@plot_fun q34 (fun i => NSA.Obj.El (Clock.Time c))
        (fun i x => Scale.R G) q4 q80 (fun i => instLawElInternalSpaceDyn (Clock.Time c)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 z => stock (Rig.pool r U (hval j + 1) (ieval μ.path (view μ j (q2 (ieval q16
        (ieval q35 i_1))) (q17 (ieval q35 i_1)) (q36 i_1) z))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval μ.path (view μ j (q2 (ieval q16 (ieval q35 i_1))) (q17 (ieval q35 i_1)) (q36 i_1) z))))) q79 :);
        (Plot.app q48 q81 :) :); have q85 := (@plot_fun q15 (fun i => NSA.Obj.El (PathSeed s)) (fun i x => Scale.R G) q4 q80 (fun i => instLawElInternalSpaceDyn (PathSeed s)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun i_1 y => ravg fun z => stock (Rig.pool r U (hval j + 1) (ieval μ.path (view μ j (q2 (ieval q16 i_1)) (q17 i_1) y z))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval μ.path (view μ j (q2 (ieval q16 i_1))
        (q17 i_1) y z))))) q82 :); (Plot.app q33 q85 :) :); have q88 := (@plot_fun q1 (fun i => NSA.Obj.El s.I) (fun i x => Scale.R G) q4 q80 (fun i => instLawElInternalSpaceDyn s.I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun i_1 v => ravg fun y => ravg fun z => stock (Rig.pool r U (hval j + 1) (ieval μ.path (view μ j (q2 i_1) v y z))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval μ.path (view μ j (q2 i_1) v y z))))) q86 :);
        (Plot.app q14 q88 :)
      have q90 := @instNonemptyElI G kx C V c s
      have q91 := @legal_fun (NSA.Obj.El (Book s)) (fun x => Scale.R G) q4 q80 (instLawElInternalSpaceDyn (Book s)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun v => ravg fun y => ravg fun z => stock (Rig.pool r U
        (hval j + 1) (ieval μ.path (view μ j i_1 v y z))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval μ.path (view μ j i_1 v y z))))) q89
      have q92 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.q c)) (@instHFiniteProdObj _ _ q26 q83)
      have q93 := @instNonemptyElArr (HFin (Clock.q c)) _ (@instNonemptyElProdObj _ _ q87 q84)
      let q94 := HDist.measure (HDist.unif (Book s))
      have q95 := @HMeasure.slim_of_testable _ q94 (@instTestableBook G kx C V c s)
      have q96 := @instModMassMeasure (Book s) G (HDist.unif (Book s))
      have q97 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Book s)) ravg (instSummatorRElReval q94) (fun i_1 => ravg fun v => ravg fun y => ravg fun z => stock (Rig.pool r U (hval j + 1) (ieval μ.path
        (view μ j i_1 v y z))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval μ.path (view μ j i_1 v y z))))) q91
      have q98 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q95) b rfl
      have q99 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
      have q100 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q95 q96 _ (@instSupportSupp (Book s) q94)
      have q101 := @Scale.instIsStrictOrderedRingR G
      have q102 := @instDisplayRElRexpectOfNat _ G _ q95
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ q97 q98 q99 q0)); intro x
  let W v := r.pool U (hval j) (μ.path (μ.anchor j x v))
  have stable (v) : (r.u.pack k).Stable (W v) := r.pool_stable _ _ h _
  let F v := strum c (left X i ⊓ W v).flag
  have oak (v) : (r.u.pack k).Oak (F v) :=
    Beat.strum_oak ((r.u.stable_left i).inf (stable v)).oak

  have d := decouple s.p (s.expands.base embed) size F (by unfold F W; exact fun I_1 => plot_fun fun J r_1 x_1 a => Plot.app (legal_strum c J) (Plot.app (Plot.app (Sub.legal_flag J) (legal_auto (Stage X k) J)) (Plot.app (Plot.app (Plot.app
    (Sub.legal_inf J) (legal_auto (Stage X k) J)) (legal_auto (left X i) J)) (Plot.app (Plot.app (Plot.app (Rig.legal_pool r J) (legal_auto U J)) (legal_auto (hval j) J)) (Plot.app (legal_ieval_const μ.path J) (Plot.app (Plot.app (Plot.app
    (legal_anchor μ J) (legal_auto j J)) (legal_auto x J)) ‹Plot x_1›))))))
    (fun v => (oak v).within)
    (fun v => r.tip p i (T v)) (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Rig.legal_tip r J) (legal_auto p J)) (legal_auto i J)) (Plot.app (legal_ieval_const T J) ‹Plot x›)) (fun v => r.tip_mid p i (T v))
    (by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 _ _ _ _
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
         let q3 := dim (Stage X k)
         let q4 := 3 * q3
         let q5 := 3 + q4
         have q7 := @Scale.instIsStrictOrderedRingR G
         let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
         let q9 := Tropic.Step.one q8
         have q11 := fun (q6 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
         let q13 := Tropic.Step.two q8
         have q14 := Tropic.Op.scaleMul q8 3 q3 q4 1 3 rfl (Tropic.Op.castRow q8 3)
         let q15 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q5) (Tropic.fork q8 2 (fun h => q3) (Tropic.fork q8 3 (fun h => 3) fun h => q4)) }
         have q16 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q15 4 q4 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 2 q3 19 rfl rfl) _ _ q14
         have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 3 3 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 4 q4 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q5 19 rfl rfl) rfl
         have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
         have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.rscale q8 _ _ _ (@Tropic.spot_intro q8 _ 3 _ 19 rfl rfl) q9 _ (@Tropic.spot_intro q8 _ 0 q9 19 rfl rfl) 1 3 (@Tropic.Op.castRow q8 3))) _ q18
         let q21 := Scale.res G (hnatCast (Clock.q c))
         have q23 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 19 1))))) 19 rfl rfl
         have q31 := Tropic.Lin.ofZero _ _ false q5 _ q19
         have q37 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
         have q39 := fun (q1 : ¬Grow (Clock.d c) q5 1) => have q25 := (fun (q20 : Tropic.Cmp q8 q13 q5 q9) => have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 1 q5 19 rfl rfl) _ _
           (Tropic.spot_intro q8 q15 0 q9 19 rfl rfl) q20 (Tropic.Step.cmp_z q8 q21 q5 q9 q1) (Tropic.Mag.twoMark q8 q21) :); have q24 := (Tropic.Mag.forceOut q8 q15 q21 q21 q9 (Tropic.Pack.spot (Nat.pow 19 0))
           (Tropic.spot_intro q8 q15 0 q9 19 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q8 q15 1 q5 19 rfl rfl) q1 q11 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 19 1)))) q22 q23 :); (Tropic.Mag.finish _ _ q24 :) :); have q26 := (Tropic.Lin.ofSmall q8 q15 false q5 true q9 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q8 q15 0 q9 19 rfl rfl) q25 :);
           have q27 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q26 3 :); have q33 := (fun (q12 : ¬Tropic.Cmp q8 q13 q5 q3) => have q28 := (Tropic.Lin.ofSmall _ _ false _ true _ _
           (Tropic.spot_intro q8 q15 2 q3 19 rfl rfl) q12 :); have q29 := (Tropic.Lin.times q8 q15 false q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q28 3 :); have q30 := (Tropic.Lin.plus q8 q15 false q5 (Tropic.Pack.times
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 3) q27 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) 3) q29 :); (Tropic.Lin.finish q8 q15 false q5 true (Tropic.Pack.spot (Nat.pow 19 1))
           (@Tropic.spot_intro q8 _ 1 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
           (Nat.pow 19 0)) 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 3)))) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 19 0))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) 3))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q30) 0 (@Tropic.checked q8 q15 _ 19 rfl rfl) (Tropic.Step.cmp_z q8 q21 q5 q9 q1) :) :);
           have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_z q8 q21 q5 q9 q1) :); have q35 := (Tropic.Mag.weak q8 q15 q21 q21 q3 (Tropic.Pack.spot (Nat.pow 19 2))
           (Tropic.spot_intro q8 q15 2 q3 19 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q8 q15 0 q9 19 rfl rfl) size q34 (Tropic.Mag.rootMark q8 q21) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q8 q15 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 2 q3 19 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z q8 q21 q5 q9 q1) (Tropic.Mag.twoMark q8 q21) :);
           have q38 := (Tropic.Mag.forceOut q8 q15 q21 q21 q9 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q8 q15 0 q9 19 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q8 q15 1 q5 19 rfl rfl) q1 q11
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 19 1))))) (Tropic.Mag.plus _ _ _ _ q35 _ q36) q37 :); (Tropic.Mag.finish _ _ q38 :)
         exact Classical.byContradiction q39)) (fun v => r.tip_lip p i (T v)) b
    (fun H w inv => pay.tip i ⟨w,fun a => inv _ (fun v => (oak v).via a)⟩)
  apply AlmostLE.trans _ d
  (suffices q0 : ∀ (x40 : NSA.Obj.El s.I), @AlmostLE (Scale.R G) _ _ (Clock.d c) (ravg fun y => ravg fun z => stock (Rig.pool r U (hval j + 1) (ieval μ.path (view μ j x x40 y z))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j)
     (ieval μ.path (view μ j x x40 y z))))) (@ravg G (Trail (Clock.t c) s.J) (@instHFiniteArr (HFin (Clock.t c)) (Hop s.J) _ (@instHFiniteProdObj s.J Bit (@instHFiniteOfTestable s.J (Tiny.testable s.tiny)) _)) (@instNonemptyElArr (HFin
     (Clock.t c)) (Hop s.J) (@instNonemptyElProdObj s.J Bit (Budget.ne s.tiny) _)) (fun z => Rig.tip r p i (ieval T x40) (F (HEquiv.eval (walk s.p z (Clock.t c)) x40)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ _ qi3
      let q4 : (Space.{1}) := internalSpace Dyn
      have q10 := @instHFiniteOfTestable _ (@instTestableJ G kx C V c s)
      have q11 := @instHFiniteProdObj _ _ q10 (@instHFiniteFixedOfFinite _ Bool.instFinite)
      have q12 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.t c)) q11
      have q15 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      have q16 := @instNonemptyElProdObj _ _ (@instNonemptyElJ G kx C V c s) q15
      have q25 := @Scale.Small.testable _ _ (@Clock.small_Time G c)
      have q53 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qi1)
      have q54 := @HMeasure.slim_of_testable _ (HDist.measure (cool p m i)) q53
      let q64 := Space.witness q4
      have q67 := instHFiniteHFin (Clock.N c)
      have q68 := @Clock.instNonemptyElTime G c
      have q70 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El s.I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (PathSeed s) q1 :); have q7 := (fun (q6 : NSA.Obj.El q1.obj) =>
        @instTestableTrailTJ G kx C V c s :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q5) q7 (plot_proof q7) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ q8 (fun (q9 : NSA.Obj.El q1.obj) => q12) (plot_proof (fun
        (q9 : NSA.Obj.El q1.obj) => q12)) :); have q17 := (fun (q14 : NSA.Obj.El q1.obj) => @instNonemptyElArr (HFin (Clock.t c)) _ q16 :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ q13 q17 (plot_proof q17) :); have q66 := (fun (q19 : Probe)
        (q20 : NSA.Obj.El (Arr q19.obj q1.obj)) (q21 : NSA.Obj.El q19.obj → NSA.Obj.El (PathSeed s)) (q22 : Plot q21) => have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Clock.Time c) q19 :);
        have q26 := (plot_proof (fun (q24 : NSA.Obj.El q19.obj) => q25) :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q19) q23) (fun (q24 : NSA.Obj.El q19.obj) => q25) q26 :); have q29 := (fun
        (q28 : NSA.Obj.El q19.obj) => instHFiniteHFin (Clock.N c) :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ q27 q29 (plot_proof q29) :); have q32 := (fun (q31 : NSA.Obj.El q19.obj) => @Clock.instNonemptyElTime G c :);
        have q33 := (@Plot.app _ _ _ _ _ _ _ _ q30 q32 (plot_proof q32) :); have q63 := (fun (q34 : Probe) (q35 : NSA.Obj.El (Arr q34.obj q19.obj)) (q36 : NSA.Obj.El q34.obj → NSA.Obj.El (Clock.Time c)) (q37 : Plot q36) =>
        have q38 := (@Rig.legal_pool _ kx C c I D X Z _ _ qi3 qi1 _ qi2 r q34 :); have q39 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U q34 :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ))
        (hval j + 1) q34 :); have q41 := (@legal_ieval_const (Trip s) (Setlist (Clock.q c) I D m) μ.path q34 :); have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFin (Clock.q c))) j q34 :); have q43 := (Plot.app
        (@legal_view G kx C V c I D m s T μ q34) q42 :); have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Book s)) x q34 :); have q45 := (Plot.app (@legal_ieval_const q34.obj q19.obj q35 q34) (plot_id q34) :); have q46 := (Plot.app
        (@legal_ieval_const q19.obj q1.obj q20 q34) q45 :); have q47 := (Plot.app (Plot.app q43 q44) (Plot.app (Plot.asLegal q3 q34) q46) :); have q48 := (Plot.app q47 (Plot.app (Plot.asLegal q22 q34) q45) :); have q49 := (Plot.app
        (Plot.app (Plot.app q38 q39) q40) (Plot.app q41 (Plot.app q48 q37)) :); have q50 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i q34 :); have q51 := (Plot.app (Plot.app (@legal_stock _ kx C X _ qi1 q34) q49) q50 :);
        have q56 := (fun (q55 : NSA.Obj.El q34.obj) => @instModMassMeasure (Stop k) G (cool p m i) :); have q57 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Stop k) q34 :); have q58 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (HMeasure (Stop k))) (HDist.measure (cool p m i)) q34 :); have q59 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j) q34 :); have q60 := (Plot.app (Plot.app (Plot.app q38 q39) q59) (Plot.app q41
        (Plot.app q48 q37)) :); have q61 := (@plot_reval _ _ _ _ (fun (q52 : NSA.Obj.El q34.obj) => q54) _ q56 q57 q58 (Plot.app (@legal_stock _ kx C X _ qi1 q34) q60) :); (Plot.app (Plot.app (@Scale.legal_sub G q34) q51) q61 :) :);
        have q65 := (@plot_fun q19 (fun i => NSA.Obj.El (Clock.Time c)) (fun i x => Scale.R G) q4 q64 (fun i => instLawElInternalSpaceDyn (Clock.Time c)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 z => stock (Rig.pool r U
        (hval j + 1) (ieval μ.path (view μ j x (q2 (ieval q20 i_1)) (q21 i_1) z))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval μ.path (view μ j x (q2 (ieval q20 i_1)) (q21 i_1) z))))) q63 :); (Plot.app q33 q65 :) :);
        have q69 := (@plot_fun q1 (fun i => NSA.Obj.El (PathSeed s)) (fun i x => Scale.R G) q4 q64 (fun i => instLawElInternalSpaceDyn (PathSeed s)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 y => ravg fun z => stock
        (Rig.pool r U (hval j + 1) (ieval μ.path (view μ j x (q2 i_1) y z))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval μ.path (view μ j x (q2 i_1) y z))))) q66 :); (Plot.app q18 q69 :)
      have q71 := @instNonemptyElArr (HFin (Clock.t c)) _ q16
      have q72 := @legal_fun (NSA.Obj.El s.I) (fun x => Scale.R G) q4 q64 (instLawElInternalSpaceDyn s.I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun y => ravg fun z => stock (Rig.pool r U (hval j + 1)
        (ieval μ.path (view μ j x i_1 y z))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval μ.path (view μ j x i_1 y z))))) q70
      have q73 := @instHFiniteOfTestable _ (@instTestableI G kx C V c s)
      have q74 := @instNonemptyElI G kx C V c s
      let q75 := HDist.measure (HDist.unif s.I)
      have q76 := @HMeasure.slim_of_testable _ q75 (@instTestableI G kx C V c s)
      have q77 := @instModMassMeasure s.I G (HDist.unif s.I)
      have q78 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El s.I) ravg (instSummatorRElReval q75) (fun i_1 => ravg fun y => ravg fun z => stock (Rig.pool r U (hval j + 1) (ieval μ.path (view μ j x i_1 y z))) i - rexpect
        (cool p m i) (stock (Rig.pool r U (hval j) (ieval μ.path (view μ j x i_1 y z))))) q72
      have q87 := @instHFiniteOfTestable _ (Tiny.testable (@tiny G kx C c V s))
      have q88 := @instHFiniteProdObj _ _ q87 (@instHFiniteFixedOfFinite _ Bool.instFinite)
      have q89 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.t c)) q88
      have q93 := @instNonemptyElProdObj _ _ (Budget.ne (@tiny G kx C c V s)) q15
      have q119 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q136 := fun (q79 : Probe) (q80 : NSA.Obj.El q79.obj → NSA.Obj.El s.I) (q81 : Plot q80) => have q82 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Trail (Clock.t c) s.J) q79 :); have q84 := (fun
        (q83 : NSA.Obj.El q79.obj) => @instTestableTrailTJ G kx C V c s :); have q85 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q79) q82) q84 (plot_proof q84) :); have q90 := (plot_proof (fun (q86 : NSA.Obj.El q79.obj) =>
        q89) :); have q91 := (@Plot.app _ _ _ _ _ _ _ _ q85 (fun (q86 : NSA.Obj.El q79.obj) => q89) q90 :); have q94 := (fun (q92 : NSA.Obj.El q79.obj) => @instNonemptyElArr (HFin (Clock.t c)) _ q93 :);
        have q95 := (@Plot.app _ _ _ _ _ _ _ _ q91 q94 (plot_proof q94) :); have q134 := (fun (q96 : Probe) (q97 : NSA.Obj.El (Arr q96.obj q79.obj)) (q98 : NSA.Obj.El q96.obj → NSA.Obj.El (Trail (Clock.t c) s.J)) (q99 : Plot q98) =>
        have q100 := (@Rig.legal_tip _ kx C c I D X Z _ _ qi3 qi1 r q96 :); have q101 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) p q96 :); have q102 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i q96 :);
        have q103 := (Plot.app (@legal_ieval_const q96.obj q79.obj q97 q96) (plot_id q96) :); have q104 := (Plot.app (@legal_ieval_const s.I (Choir I D m) T q96) (Plot.app (Plot.asLegal q81 q96) q103) :); have q105 := (Plot.app (Plot.app
        (Plot.app q100 q101) q102) q104 :); have q106 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) q96 :); have q107 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) (left X i) q96 :); have q108 := (Plot.app
        (Plot.app (@Sub.legal_inf G kx C q96) q106) q107 :); have q109 := (@Rig.legal_pool _ kx C c I D X Z _ _ qi3 qi1 _ qi2 r q96 :); have q110 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U q96 :);
        have q111 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j) q96 :); have q112 := (@legal_ieval_const (Trip s) (Setlist (Clock.q c) I D m) μ.path q96 :); have q113 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFin
        (Clock.q c))) j q96 :); have q114 := (Plot.app (@legal_anchor G kx C V c I D m s T μ q96) q113 :); have q115 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Book s)) x q96 :); have q118 := (fun (q116 : NSA.Obj.El q96.obj) =>
        @HEquiv.eval._proof_1 s.I s.I (walk s.p (q98 q116) (Clock.t c)) (q80 (ieval q97 q116)) :); have q120 := (@legal_auto _ _ _ q119 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty s.I) s.I) q96 :); have q123 := (fun (q121 : NSA.Obj.El q96.obj) => @Path.route._proof_1 s.I (Hop s.J) (Clock.t c) (Path.stay s.p) (q98 q121)
        (Clock.t c) :); have q124 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net s.I (Hop s.J)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty s.I) (Hop s.J)) (Clock.t c)) (Path.stay s.p)) q96 :); have q125 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q124 q99 :); have q126 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed ℕ)) (Clock.t c) q96 :); have q127 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q123 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q125 q126) :); have q128 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _
        (fun i => walk s.p (q98 i) (Clock.t c)) q120 q127 :); have q129 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q128 (Plot.app (Plot.asLegal q81 q96) q103) :); have q130 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q114 q115) (fun i =>
        HEquiv.eval (walk s.p (q98 i) (Clock.t c)) (q80 (ieval q97 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q118 q129) :); have q131 := (Plot.app (Plot.app (Plot.app q109 q110) q111) (Plot.app q112 q130) :); have q132 := (Plot.app
        (Plot.app (@Sub.legal_flag G kx C q96) q106) (Plot.app q108 q131) :); have q133 := (Plot.app (@legal_strum _ kx C c X _ qi1 q96) q132 :); (Plot.app q105 q133 :) :); have q135 := (@plot_fun q79 (fun i => NSA.Obj.El (Trail
        (Clock.t c) s.J)) (fun i x => Scale.R G) q4 q64 (fun i => instLawElInternalSpaceDyn (Trail (Clock.t c) s.J)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 z => Rig.tip r p i (ieval T (q80 i_1)) (F (HEquiv.eval
        (walk s.p z (Clock.t c)) (q80 i_1)))) q134 :); (Plot.app q95 q135 :)
      have q137 := @instNonemptyElArr (HFin (Clock.t c)) _ q93
      have q138 := @legal_fun (NSA.Obj.El s.I) (fun x => Scale.R G) q4 q64 (instLawElInternalSpaceDyn s.I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i_1 : NSA.Obj.El s.I) => ravg fun (z : NSA.Obj.El (Trail
        (Clock.t c) s.J)) => Rig.tip r p i (ieval T i_1) (F (HEquiv.eval (walk s.p z (Clock.t c)) i_1))) q136
      have q139 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El s.I) ravg (instSummatorRElReval q75) (fun (i_1 : NSA.Obj.El s.I) => ravg fun (z : NSA.Obj.El (Trail (Clock.t c) s.J)) => Rig.tip r p i (ieval T i_1) (F (HEquiv.eval
        (walk s.p z (Clock.t c)) i_1))) q138
      have q140 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
      have q141 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q76 q77 _ (@instSupportSupp s.I q75)
      have q142 := @Scale.instIsStrictOrderedRingR G
      have q143 := @instDisplayRElRexpectOfNat _ G _ q76
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ q78 q139 q140 q0)); intro v
  (suffices q0 : ∀ (i_1 : NSA.Obj.El (PathSeed s)), AlmostLE (Clock.d c) (ravg fun z => stock (Rig.pool r U (hval j + 1) (ieval μ.path (view μ j x v i_1 z))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval μ.path
     (view μ j x v i_1 z))))) (Rig.tip r p i (ieval T v) (F (HEquiv.eval (walk s.p i_1 (Clock.t c)) v))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ _ qi3
      let q3 := PathSeed s
      have q7 := @Scale.Small.testable _ _ (@Clock.small_Time G c)
      have q33 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qi1)
      have q34 := @HMeasure.slim_of_testable _ (HDist.measure (cool p m i)) q33
      let q44 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q46 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Clock.Time c) q1 :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => q7) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => q7)) :); have q10 := (fun (q9 : NSA.Obj.El q1.obj) => instHFiniteHFin (Clock.N c) :);
        have q11 := (@Plot.app _ _ _ _ _ _ _ _ q8 q10 (plot_proof q10) :); have q13 := (fun (q12 : NSA.Obj.El q1.obj) => @Clock.instNonemptyElTime G c :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q11 q13 (plot_proof q13) :); have q43 := (fun
        (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q1.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El (Clock.Time c)) (q18 : Plot q17) => have q19 := (@Rig.legal_pool _ kx C c I D X Z _ _ qi3 qi1 _ qi2 r q15 :);
        have q20 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U q15 :); have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j + 1) q15 :); have q22 := (@legal_ieval_const (Trip s) (Setlist
        (Clock.q c) I D m) μ.path q15 :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFin (Clock.q c))) j q15 :); have q24 := (Plot.app (@legal_view G kx C V c I D m s T μ q15) q23 :); have q25 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (Book s)) x q15 :); have q26 := (Plot.app (Plot.app q24 q25) (@legal_auto _ _ _ (NSA.instAllLegalEl s.I) v q15) :); have q27 := (Plot.app (@legal_ieval_const q15.obj q1.obj q16 q15) (plot_id q15) :);
        have q28 := (Plot.app q26 (Plot.app (Plot.asLegal q4 q15) q27) :); have q29 := (Plot.app (Plot.app (Plot.app q19 q20) q21) (Plot.app q22 (Plot.app q28 q18)) :); have q30 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i q15 :);
        have q31 := (Plot.app (Plot.app (@legal_stock _ kx C X _ qi1 q15) q29) q30 :); have q36 := (fun (q35 : NSA.Obj.El q15.obj) => @instModMassMeasure (Stop k) G (cool p m i) :); have q37 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) (Stop k) q15 :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HMeasure (Stop k))) (HDist.measure (cool p m i)) q15 :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j) q15 :);
        have q40 := (Plot.app (Plot.app (Plot.app q19 q20) q39) (Plot.app q22 (Plot.app q28 q18)) :); have q41 := (@plot_reval _ _ _ _ (fun (q32 : NSA.Obj.El q15.obj) => q34) _ q36 q37 q38 (Plot.app
        (@legal_stock _ kx C X _ qi1 q15) q40) :); (Plot.app (Plot.app (@Scale.legal_sub G q15) q31) q41 :) :); have q45 := (@plot_fun q1 (fun i => NSA.Obj.El (Clock.Time c)) (fun i x => Scale.R G) (internalSpace Dyn) q44 (fun i =>
        instLawElInternalSpaceDyn (Clock.Time c)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 z => stock (Rig.pool r U (hval j + 1) (ieval μ.path (view μ j x v (q2 i_1) z))) i - rexpect (cool p m i) (stock (Rig.pool r U
        (hval j) (ieval μ.path (view μ j x v (q2 i_1) z))))) q43 :); (Plot.app q14 q45 :)
      have q47 := instHFiniteHFin (Clock.N c)
      have q48 := @Clock.instNonemptyElTime G c
      have q49 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q44 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => ravg fun z => stock (Rig.pool r U (hval j + 1)
        (ieval μ.path (view μ j x v i_1 z))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval μ.path (view μ j x v i_1 z))))) q46
      have q50 := @instHFiniteOfTestable _ (@instTestableJ G kx C V c s)
      have q51 := @instHFiniteProdObj _ _ q50 (@instHFiniteFixedOfFinite _ Bool.instFinite)
      have q52 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.t c)) q51
      have q53 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      have q54 := @instNonemptyElProdObj _ _ (@instNonemptyElJ G kx C V c s) q53
      have q55 := @instNonemptyElArr (HFin (Clock.t c)) _ q54
      let q56 := HDist.measure (HDist.unif q3)
      have q57 := @HMeasure.slim_of_testable _ q56 (@instTestableTrailTJ G kx C V c s)
      have q58 := @instModMassMeasure q3 G (HDist.unif q3)
      have q59 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q56) (fun i_1 => ravg fun z => stock (Rig.pool r U (hval j + 1) (ieval μ.path (view μ j x v i_1 z))) i - rexpect (cool p m i) (stock
        (Rig.pool r U (hval j) (ieval μ.path (view μ j x v i_1 z))))) q49
      have q80 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q95 := fun (q60 : Probe) (q61 : NSA.Obj.El q60.obj → NSA.Obj.El q3) (q62 : Plot q61) => have q63 := (@Rig.legal_tip _ kx C c I D X Z _ _ qi3 qi1 r q60 :); have q64 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) p q60 :);
        have q65 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i q60 :); have q66 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Choir I D m)) (ieval T v) q60 :); have q67 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C)
        (Stage X k) q60 :); have q68 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) (left X i) q60 :); have q69 := (Plot.app (Plot.app (@Sub.legal_inf G kx C q60) q67) q68 :);
        have q70 := (@Rig.legal_pool _ kx C c I D X Z _ _ qi3 qi1 _ qi2 r q60 :); have q71 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C (Stage X k)) U q60 :); have q72 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j) q60 :);
        have q73 := (@legal_ieval_const (Trip s) (Setlist (Clock.q c) I D m) μ.path q60 :); have q74 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFin (Clock.q c))) j q60 :); have q75 := (Plot.app
        (@legal_anchor G kx C V c I D m s T μ q60) q74 :); have q76 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Book s)) x q60 :); have q79 := (fun (q77 : NSA.Obj.El q60.obj) => @HEquiv.eval._proof_1 s.I s.I (walk s.p (q61 q77)
        (Clock.t c)) v :); have q81 := (@legal_auto _ _ _ q80 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty s.I) s.I) q60 :); have q84 := (fun (q82 : NSA.Obj.El q60.obj) => @Path.route._proof_1 s.I (Hop s.J) (Clock.t c) (Path.stay s.p) (q61 q82) (Clock.t c) :); have q85 := (@legal_auto _ _ _
        (@NSA.instAllLegalEl _) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net s.I (Hop s.J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty s.I) (Hop s.J)) (Clock.t c)) (Path.stay s.p)) q60 :);
        have q86 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q85 q62 :); have q87 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.t c) q60 :); have q88 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q84
        (Transfer.Prog.plot_push _ (fun ρ => ℕ) q86 q87) :); have q89 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk s.p (q61 i) (Clock.t c)) q81 q88 :); have q90 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.1.2) q89 (@legal_auto _ _ _ (NSA.instAllLegalEl s.I) v q60) :); have q91 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q75 q76) (fun i => HEquiv.eval (walk s.p (q61 i) (Clock.t c)) v) (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q90) :);
        have q92 := (Plot.app (Plot.app (Plot.app q70 q71) q72) (Plot.app q73 q91) :); have q93 := (Plot.app (Plot.app (@Sub.legal_flag G kx C q60) q67) (Plot.app q69 q92) :);
        (Plot.app (Plot.app (Plot.app (Plot.app q63 q64) q65) q66) (Plot.app (@legal_strum _ kx C c X _ qi1 q60) q93) :)
      have q96 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q44 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Rig.tip r p i (ieval T v) (F (HEquiv.eval (walk s.p i_1
        (Clock.t c)) v))) q95
      have q97 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q56) (fun i_1 => Rig.tip r p i (ieval T v) (F (HEquiv.eval (walk s.p i_1 (Clock.t c)) v))) q96
      have q98 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
      have q99 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q57 q58 _ (@instSupportSupp q3 q56)
      have q100 := @Scale.instIsStrictOrderedRingR G
      have q101 := @instDisplayRElRexpectOfNat _ G _ q57
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ q59 q97 q98 q0)); intro y
  apply AlmostLE.trans _ (r.tip_covers p i len size _ (stable (walk s.p y c.t v)) (T v))
  (suffices q0 : ∀ (i_1 : NSA.Obj.El (Clock.Time c)), AlmostLE (Clock.d c) (stock (Rig.pool r U (hval j + 1) (ieval μ.path (view μ j x v y i_1))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval μ.path (view μ j x v y i_1)))))
     (stock (W (HEquiv.eval (walk s.p y (Clock.t c)) v) ⊓ Hom.ker (Rig.run r k (tremolo (ieval T v) i_1))) i - rexpect (cool p m i) (stock (W (HEquiv.eval (walk s.p y (Clock.t c)) v)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ _ qi3
      let q3 := Clock.Time c
      have q18 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qi1)
      have q19 := @HMeasure.slim_of_testable _ (HDist.measure (cool p m i)) q18
      have q28 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@Rig.legal_pool _ kx C c I D X Z _ _ qi3 qi1 _ qi2 r q1 :); have q6 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C
        (Stage X k)) U q1 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j + 1) q1 :); have q8 := (@legal_ieval_const (Trip s) (Setlist (Clock.q c) I D m) μ.path q1 :); have q9 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (HFin (Clock.q c))) j q1 :); have q10 := (Plot.app (@legal_view G kx C V c I D m s T μ q1) q9 :); have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Book s)) x q1 :); have q12 := (Plot.app (Plot.app q10 q11)
        (@legal_auto _ _ _ (NSA.instAllLegalEl s.I) v q1) :); have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (PathSeed s)) y q1 :); have q14 := (Plot.app (Plot.app (Plot.app q5 q6) q7) (Plot.app q8 (Plot.app (Plot.app q12 q13) q4)) :);
        have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Stop k)) i q1 :); have q16 := (Plot.app (Plot.app (@legal_stock _ kx C X _ qi1 q1) q14) q15 :); have q21 := (fun (q20 : NSA.Obj.El q1.obj) => @instModMassMeasure (Stop k) G
        (cool p m i) :); have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Stop k) q1 :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HMeasure (Stop k))) (HDist.measure (cool p m i)) q1 :);
        have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (hval j) q1 :); have q25 := (Plot.app (Plot.app (Plot.app q5 q6) q24) (Plot.app q8 (Plot.app (Plot.app q12 q13) q4)) :); have q26 := (@plot_reval _ _ _ _ (fun
        (q17 : NSA.Obj.El q1.obj) => q19) _ q21 q22 q23 (Plot.app (@legal_stock _ kx C X _ qi1 q1) q25) :); (Plot.app (Plot.app (@Scale.legal_sub G q1) q16) q26 :)
      have q29 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => stock (Rig.pool r U
        (hval j + 1) (ieval μ.path (view μ j x v y i_1))) i - rexpect (cool p m i) (stock (Rig.pool r U (hval j) (ieval μ.path (view μ j x v y i_1))))) q28
      have q30 := instHFiniteHFin (Clock.N c)
      have q31 := @Clock.instNonemptyElTime G c
      let q32 := HDist.measure (HDist.unif q3)
      have q33 := @Scale.Small.testable _ _ (@Clock.small_Time G c)
      have q34 := @HMeasure.slim_of_testable _ q32 q33
      have q35 := @instModMassMeasure q3 G (HDist.unif q3)
      have q36 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q32) (fun i_1 => stock (Rig.pool r U (hval j + 1) (ieval μ.path (view μ j x v y i_1))) i - rexpect (cool p m i) (stock (Rig.pool r U
        (hval j) (ieval μ.path (view μ j x v y i_1))))) q29
      have q49 := NSA.instAllLegalEl (fixed (Option ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) × ℕ)))
      have q57 := fun (q37 : Probe) (q38 : NSA.Obj.El q37.obj → NSA.Obj.El q3) (q39 : Plot q38) => have q40 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage X k) q37 :); have q41 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C
        (Stage X k)) (W (HEquiv.eval (walk s.p y (Clock.t c)) v)) q37 :); have q42 := (Plot.app (Plot.app (@Sub.legal_inf G kx C q37) q40) q41 :); have q43 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) (Stage Z m) q37 :);
        have q44 := (Plot.app (Plot.app (@Hom.legal_ker G kx C q37) q40) q43 :); have q45 := (@Rig.legal_run _ kx C c X Z I D r _ qi3 _ qi1 q37 :); have q48 := (fun (q46 : NSA.Obj.El q37.obj) => @tremolo._proof_1 G I D c m (ieval T v)
        (q38 q46) :); have q50 := (@legal_auto _ _ _ q49 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × (Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => Fin ρ.1.1.2 → ℕ → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (Choir I D m) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) D) I) (ieval T v)) (Clock.N c)) q37 :); have q51 := (Transfer.Prog.plot_push _ (fun ρ =>
        Fin ρ.2) q50 q39 :); have q52 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.M c) q37 :); have q53 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q51 q52) :);
        have q54 := (@Plot.app _ _ _ _ _ _ _ _ q45 (fun i => tremolo (ieval T v) (q38 i)) q53 :); have q55 := (Plot.app (@legal_stock _ kx C X _ qi1 q37) (Plot.app q42 (Plot.app q44 q54)) :); have q56 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (Stop k)) i q37 :); (Plot.app q55 q56 :)
      have q58 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => stock (W (HEquiv.eval
        (walk s.p y (Clock.t c)) v) ⊓ Hom.ker (Rig.run r k (tremolo (ieval T v) i_1))) i) q57
      have q59 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q32) (fun i_1 => stock (W (HEquiv.eval (walk s.p y (Clock.t c)) v) ⊓ Hom.ker (Rig.run r k (tremolo (ieval T v) i_1))) i) q58
      have q60 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q34) (rexpect (cool p m i) (stock (W (HEquiv.eval (walk s.p y (Clock.t c)) v)))) rfl
      have q61 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
      have q62 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q34 q35 _ (@instSupportSupp q3 q32)
      have q63 := @Scale.instIsStrictOrderedRingR G
      have q64 := @instDisplayRElRexpectOfNat _ G _ q34
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ q36 (Sums.sub _ q59 q60) q61 q0)); intro z
  rw [r.pool_step, r.pool_congr U (μ.earlier j x v y z), μ.here]
  exact AlmostLE.of_le le_rfl

end March
end Site
end OAI.NumberTheory.EllipticRank.SAM
