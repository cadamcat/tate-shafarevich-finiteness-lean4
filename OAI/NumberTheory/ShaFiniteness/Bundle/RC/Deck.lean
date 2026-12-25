-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Defs

import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Mask
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.ExistsCold
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.ExistsHeat

/-!
# Realification deck
-/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RCPortal

variable [H.Rolls]

theorem exists_deck [StagePortalTheory] [C.FullStock] (X : C.Obj) (Y : H.Obj)
    (V : Venue K R)
    (deep : 1 ≺ t.bar) (pays : ∀ p : Nat.Primes, (std p) ∈ t.pays) :
    ∃ (D F : Stage) (m : F.Motion),
      D.Full ∧ D.Bounded ∧ F.Full ∧ F.Bounded ∧ m.unit = 1 ∧
      Nonempty (Deck V D (fun _ => m)) := by
  have h : 1 ≺ G.res t.bar := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q3 := Scale.res G t.bar
                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                  let q7 := Tropic.Step.one q6
                                  have q10 := fun (q8 : Tropic.Good q6 false false t.bar) => @Iff.mp (0 < t.bar) (¬Tropic.Good q6 true true t.bar) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) t.bar) (And.left (@Roof.bar_bounds G t))
                                    (Tropic.Step.of_zero q6 t.bar true q8)
                                  have q11 := Tropic.Step.cmp_link q6 (Scale.v t.r) t.bar q7 (And.right (@Roof.bar_bounds G t)) q10
                                  let q12 := Scale.R.val q3
                                  let q13 := Tropic.Step.cost q6 2
                                  let q14 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => t.bar - q12) fun h => q7) (Tropic.fork q6 2 (fun h => t.bar) (Tropic.fork q6 3 (fun h =>
                                                                     Scale.v G) fun h => Tropic.Step.cost q6 (Scale.v G)))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q6 (Scale.v t.h))
                                    (Tropic.fork q6 7 (fun h => q12) (Tropic.fork q6 8 (fun h => q13) fun h => 2))) }
                                  have q15 := Tropic.spot_intro q6 q14 4 (Tropic.Step.cost q6 (Scale.v G)) 7 rfl rfl
                                  have q16 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v t.h) (Scale.v G)) (Scale.v t.r))
                                  have q17 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16)
                                  have q18 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) (Scale.v G) q7) (Iff.refl (¬Grow (Scale.v t.h) (Scale.v G) 1)) (@And.left _ _ (@Roof.gaps_h G t))
                                  let q19 := Tropic.Step.two q6
                                  have q20 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v t.h) (Scale.v G)) (Scale.v t.r))
                                  have q21 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q6 q14 3 (Scale.v G) 7 rfl rfl) _ _ q15 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q18) q20
                                  have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q15 q17) _ q21
                                  have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 7 rfl rfl))) _ q22
                                  have q24 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                                  have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 (Scale.v G) 7 rfl rfl) q18 q11 _ q23 q24
                                  have q27 := Tropic.spot_intro q6 q14 5 (Scale.v t.h) 7 rfl rfl
                                  have q28 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.r) (Scale.v t.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_h G t)))
                                  have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q14 _ _ (@Tropic.Mag.ofOne q6 q14 _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl))) _ (@Tropic.Mag.plus q6 q14 _ _ (@Tropic.Mag.marked q6 q14 _ _ _
                                    (@Tropic.spot_intro q6 q14 6 _ 7 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16))) _ (@Tropic.Mag.weak q6 q14 _ q19 _ _ q27 _ _ (@Tropic.spot_intro q6 q14 6 _ 7 rfl rfl)
                                    (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 _ _ q7 q28) q20))
                                  have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl) _ _ q27 q28 q11 _ q29 (@Tropic.checked q6 q14 _ 7 rfl rfl)
                                  have q32 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) t.bar q7) => have q26 := (Tropic.Mag.joinOut _ _ _ _ q25 (@Tropic.Mag.forceOut q6 q14 _ _ q7 _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl) _ _
                                    (@Tropic.spot_intro q6 q14 2 _ 7 rfl rfl) q4 q11 _ (@Tropic.Mag.weak q6 q14 _ _ _ _ (@Tropic.spot_intro q6 q14 2 _ 7 rfl rfl) q7 _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl) (And.right
                                    (@Roof.bar_bounds G t)) q10 (@Tropic.Mag.rightMark q6 _ _ _ q16)) (@Tropic.checked q6 q14 _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q30) :)
                                  have q33 := Tropic.Op.impApp _ _ (@Scale.res_approx G t.bar) (Classical.byContradiction q32)
                                  have q34 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 (t.bar - q12)) (@Iff.refl _) q33
                                  have q41 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl)
                                  have q42 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q41)
                                  have q46 := fun (q44 : Tropic.Good q6 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q44)
                                  have q49 := Tropic.Lin.ofZero _ _ true 2 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.rscale q6 q14 _ _ (Tropic.spot_intro q6 q14 9 2 7 rfl rfl) q7 _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl) 1 2
                                    (@Tropic.Op.castRow q6 2)))
                                  have q52 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2)
                                  have q54 := fun (q48 : ¬Tropic.Cmp q6 q19 2 q7) => have q50 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl) q48 :); have q51 := (Tropic.Lin.times _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q50 2 :); (Tropic.Lin.finish q6 q14 true 2 true (Tropic.Pack.spot (Nat.pow 7 9)) (Tropic.spot_intro q6 q14 9 2 7 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                     (Tropic.Pack.spot (Nat.pow 7 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) 2))
                                                                                                     (Tropic.Lin.plus _ _ _ _ _ q49 _ q51) 0 (@Tropic.checked q6 q14 _ 7 rfl rfl) q52 :)
                                  have q57 := fun (q55 : Tropic.Good q6 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q55)
                                  have q58 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 9 2 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl) (Classical.byContradiction q54) q57 (Tropic.Mag.rootMark q6 q19)
                                  have q64 := fun (q43 : ¬Tropic.Cmp q6 q19 q13 q7) => have q47 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q6 q14 8 q13 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 9 2 7 rfl rfl)
                                    (Tropic.Step.cost_ub _ _ q43) q46 (Tropic.Mag.rootMark q6 q19) :); have q59 := (Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q47 _ q58) :); have q60 := (Tropic.Mag.forceMark _ _ _ _ _
                                    (Tropic.spot_intro q6 q14 8 q13 7 rfl rfl) _ q59 (@Tropic.checked q6 q14 _ 7 rfl rfl) :); have q61 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q14 8 q13 7 rfl rfl) q60 :);
                                    have q62 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q41) _ q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl) _ _
                                    (Tropic.spot_intro q6 q14 8 q13 7 rfl rfl) q43 q11 _ q62 (@Tropic.checked q6 q14 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
                                  have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 8 q13 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl) (Classical.byContradiction q64) q46 (Tropic.Mag.rootMark q6 q19)
                                  have q66 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q14 8 q13 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q42 _ q65) (@Tropic.checked q6 q14 _ 7 rfl rfl)
                                  have q69 := @Iff.mp _ (¬Tropic.Cmp q6 q19 t.bar q7) (Iff.refl (¬Grow 2 t.bar 1)) deep
                                  have q70 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                  have q74 := Tropic.spot_intro q6 q14 0 (t.bar - q12) 7 rfl rfl
                                  have q80 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 t.bar 7 rfl rfl) q69 q11
                                  have q82 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                  have q84 := fun (q1 : ¬Much 2 1 q3) => have q38 := (fun (q37 : ¬Grow 2 q3 1) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :); have q39 := (@Iff.mp _ (Tropic.Cmp q6 2 q12 q7) (@RTrop.grow G 2 q3 1)
                                    (Classical.byContradiction q38) :); have q72 := (fun (q36 : Tropic.Promo q6 true t.bar q12) => have q40 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q10 :);
                                    have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 7 q12 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl) q39 q40 q66 :); have q68 := (Tropic.Mag.weak _ _ _ q19 _ _
                                    (Tropic.spot_intro q6 q14 2 t.bar 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 7 q12 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q36) q10 (Tropic.Mag.rootMark q6 q19) :);
                                    have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 t.bar 7 rfl rfl) q69 q11 _ (Tropic.Mag.plus _ _ _ _ q67 _ q68) q70 :);
                                    (Tropic.Mag.finish _ _ q71 :) :); have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 7 q12 7 rfl rfl) q72 :); have q78 := (fun (q35 : ¬Tropic.Promo q6 true t.bar (t.bar - q12)) =>
                                    have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7))) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q74 q35) :);
                                    have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ _ _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 0 _ 7 rfl rfl) q12 _ (@Tropic.spot_intro q6 q14 7 q12 7 rfl rfl) _ _
                                    (Tropic.spot_intro q6 q14 2 t.bar 7 rfl rfl) (@Tropic.Op.subRow q6 _ q12))) _ q75 :); (Tropic.Lin.finish q6 q14 true t.bar true (Tropic.Pack.spot (Nat.pow 7 2))
                                    (Tropic.spot_intro q6 q14 2 t.bar 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q76 0 (@Tropic.checked q6 q14 _ 7 rfl rfl) (@Iff.mp _ _
                                    (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) t.bar) (And.left (@Roof.bar_bounds G t))) :) :); have q79 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q78) :);
                                    have q81 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q6 q14 2 t.bar 7 rfl rfl) _ _ q74 q79 q10 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ q74 _ _
                                    (Tropic.spot_intro q6 q14 1 q7 7 rfl rfl) q34 (Tropic.Step.cmp_link _ q19 _ _ q79 q10) _ (Tropic.Mag.plus _ _ _ _ q80 _ q81) q82 :); (Tropic.Mag.finish _ _ q83 :)
                                  exact Classical.byContradiction q84)
  have pos : 0 < G.res t.bar := by (set_option backward.isDefEq.respectTransparency false in
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    let q5 := Tropic.Step.one q4
                                    have q8 := fun (q6 : Tropic.Good q4 false false t.bar) => @Iff.mp (0 < t.bar) (¬Tropic.Good q4 true true t.bar) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) t.bar) (And.left (@Roof.bar_bounds G t))
                                      (Tropic.Step.of_zero q4 t.bar true q6)
                                    have q9 := Tropic.Step.cmp_link q4 (Scale.v t.r) t.bar q5 (And.right (@Roof.bar_bounds G t)) q8
                                    let q10 := Scale.R.val (Scale.res G t.bar)
                                    have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q10) fun h => q5) (Tropic.fork q4 2 (fun h => q10) fun h => Scale.v G))
                                                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar) (Tropic.fork q4 6 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                      (Scale.v t.h))) }) 4 (Tropic.Step.cost q4 (Scale.v G)) 7 rfl rfl
                                    have q12 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v t.h) (Scale.v G)) (Scale.v t.r))
                                    have q13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                    have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v t.h) (Scale.v G) q5) (Iff.refl (¬Grow (Scale.v t.h) (Scale.v G) 1)) (@And.left _ _ (@Roof.gaps_h G t))
                                    let q15 := Tropic.Step.two q4
                                    have q16 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q10) fun h => q5) (Tropic.fork q4 2 (fun h => q10) fun h => Scale.v G))
                                                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar) (Tropic.fork q4 6 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                      (Scale.v t.h))) }) 3 (Scale.v G) 7 rfl rfl
                                    have q17 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v t.h) (Scale.v G)) (Scale.v t.r))
                                    have q18 := Tropic.Mag.weak _ _ _ q15 _ _ q16 _ _ q11 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q14) q17
                                    have q19 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q11 q13) _ q18
                                    have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q5 7 rfl rfl))) _ q19
                                    have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q10) fun h => q5) (Tropic.fork q4 2 (fun h => q10) fun h => Scale.v G))
                                                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar) (Tropic.fork q4 6 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                      (Scale.v t.h))) }) 1 q5 7 rfl rfl
                                    have q22 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q10) fun h => q5) (Tropic.fork q4 2 (fun h => q10) fun h => Scale.v G))
                                                                       (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar) (Tropic.fork q4 6 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                      (Scale.v t.h))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                                    have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q16 q14 q9 _ q20 q22
                                    have q25 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v t.r) (Scale.v t.h) q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_h G t)))
                                    have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q21)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 7 _ 7 rfl rfl)
                                      (@Tropic.Mag.leftMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) _ (@Tropic.Mag.weak q4 _ _ q15 _ _ (@Tropic.spot_intro q4 _ 6 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 7 _ 7 rfl rfl)
                                      (@Tropic.Step.cost_lb q4 _) (@Tropic.Step.cmp_z q4 _ _ q5 q25) q17))
                                    have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (@Tropic.spot_intro q4 _ 6 _ 7 rfl rfl) q25 q9 _ q26 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                    have q29 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) t.bar q5) => have q24 := (Tropic.Mag.joinOut _ _ _ _ q23 (@Tropic.Mag.forceOut q4 _ _ _ q5 _ q21 _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) q2 q9 _
                                      (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) q5 _ q21 (And.right (@Roof.bar_bounds G t)) q8 (@Tropic.Mag.rightMark q4 _ _ _ q12)) (@Tropic.checked q4 _ _ 7 rfl rfl)) :);
                                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q27) :)
                                    have q30 := Tropic.Op.impApp _ _ (@Scale.res_approx G t.bar) (Classical.byContradiction q29)
                                    have q31 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (t.bar - q10)) (@Iff.refl _) q30
                                    have q35 := fun (q33 : ¬Tropic.Good q4 true false t.bar) => @Iff.mp (0 < t.bar) (¬Tropic.Good q4 true true t.bar) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) t.bar) (And.left (@Roof.bar_bounds G t))
                                      (Tropic.Step.sign_cover _ _ q33)
                                    have q36 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q10) fun h => q5) (Tropic.fork q4 2 (fun h => q10) fun h => Scale.v G))
                                                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar) (Tropic.fork q4 6 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                      (Scale.v t.h))) }) 5 t.bar 7 rfl rfl
                                    have q37 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q36 (Classical.byContradiction q35)
                                    have q38 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q10) fun h => q5) (Tropic.fork q4 2 (fun h => q10) fun h => Scale.v G))
                                                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar) (Tropic.fork q4 6 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                      (Scale.v t.h))) }) 0 (t.bar - q10) 7 rfl rfl
                                    have q43 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q45 := fun (q42 : Tropic.Cmp q4 2 q10 q5) => Iff.mp (@Iff.refl _) h (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q42)
                                    have q55 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q21 _ _ (@Tropic.spot_intro q4 _ 2 q10 7 rfl rfl) q45 q9
                                    have q57 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q10) fun h => q5) (Tropic.fork q4 2 (fun h => q10) fun h => Scale.v G))
                                                                       (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar) (Tropic.fork q4 6 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                      (Scale.v t.h))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                    have q59 := fun (q1 : ¬0 < Scale.res G t.bar) => have q48 := (fun (q46 : ¬Tropic.Good q4 true true q10) => have q47 := (Iff.mpr (@RTrop.lt G 0 (Scale.res G t.bar)) (@Iff.mpr _ _
                                      (@Tropic.Op.ltNot q4 _ q10) q46) :); (q1 q47 :) :); have q50 := (fun (q41 : Tropic.Good q4 true false q10) => have q49 := (Tropic.Step.sign_zero _ _ q41 (Classical.byContradiction q48) :);
                                      (Tropic.Step.cmp_z _ _ _ _ q45 q49 :) :); have q52 := (fun (q32 : ¬Tropic.Promo q4 true q10 (t.bar - q10)) => have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 5)) q37 (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q32) :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q10 _ (@Tropic.Lin.radd q4 _ _ _
                                      (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) q10 _ (@Tropic.spot_intro q4 _ 2 q10 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ q10))) _ q39 :); (Tropic.Lin.finish q4
                                      ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q10) fun h => q5) (Tropic.fork q4 2 (fun h => q10) fun h => Scale.v G)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                      (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar) (Tropic.fork q4 6 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4 (Scale.v t.h))) }) true q10 false (Tropic.Pack.spot (Nat.pow 7 2))
                                      (@Tropic.spot_intro q4 _ 2 q10 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 7 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q40 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q50 :) :);
                                      have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :); have q54 := (Tropic.Step.cmp_link _ q15 _ _ q53 (Tropic.Step.cmp_z _ _ _ _ q45) :);
                                      have q56 := (Tropic.Mag.weak _ _ _ q15 _ _ (@Tropic.spot_intro q4 _ 2 q10 7 rfl rfl) _ _ q38 q53 (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                      have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q21 q31 q54 _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) q57 :); (Tropic.Mag.finish _ _ q58 :)
                                    exact Classical.byContradiction q59)
  obtain ⟨D,df,db,⟨c⟩⟩ := exists_cold C X
  obtain ⟨F,ff,fb,m,e,⟨q⟩⟩ := exists_heat H Y (G.res t.bar)
    (Module.finrank ℚ K) pos h
    (by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K))
    (HasSt.natCast _).bdd
  exact ⟨D,F,m,df,db,ff,fb,e, ⟨c,
    fun v => q.mask (V.panels v.1) v.2 pos, fun v => q.mask_proj (V.panels v.1) v.2 pos,
    h,pos,pays⟩⟩

end OAI.NumberTheory.ShaFiniteness.RCPortal
