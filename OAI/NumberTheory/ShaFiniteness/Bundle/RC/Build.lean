-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Defs

import OAI.NumberTheory.ShaFiniteness.Bundle.Build
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Kit
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Graph
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Deck
import OAI.NumberTheory.RankCircuits.Square.WC.Pole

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

namespace RCPortal.Deck
variable [H.Rolls] {V : Venue K R}
  {D : Stage} {hotStage : FinPlace K → Stage}
  {M : ∀ v, (hotStage v).Motion}
  {d : Deck V D M}

variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}
  {a : R.Bundle X X'} {b : R.Bundle Y Y'}


variable {F J : Contour D M}

namespace Seed
variable (s : d.Seed a F) (z : d.Seed b J)

abbrev stamp : d.Stamp F := ⟨_,_,a,s⟩

theorem graph_grade [C.Compact] [R.Graded] [D.Strict]
    (f : X ⟶ₕ Y) (w : d.Seed (a.prod b) J)
    {r : ℝ} (h : a.pole b f ≤ₐ[2] G.ofReal r) :
    s.deg ⊤ ≤ w.deg (w.cold.cut f.graph) + ↑r := by
  have k := s.grade w ((HX.Hom.id X).pair f) (s.cold.cut ⊤) (w.cold.cut ⊥) (r := r)
    (by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 qi2 _
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q3 := Curve.Bundle.pole a (Curve.Bundle.prod a b) (Hom.pair (Hom.id X) f)
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         let q6 := q3 - Scale.ofReal G r
         let q7 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q6) (@Scale.R.val G 0)
         let q8 := Scale.R.val q3
         let q9 := q8 - Scale.R.val (Scale.ofReal G r)
         let q10 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
         let q11 := Curve.Bundle.pole a b f
         let q12 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q11 - Scale.ofReal G r)) (@Scale.R.val G 0)
         let q13 := Scale.R.val q11 - Scale.R.val (Scale.ofReal G r)
         let q14 := Tropic.Step.one q5
         let q15 := Tropic.Step.cost q5 2
         let q16 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q7 q9) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                            q10) fun h => Tropic.Step.zero q5))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 q12 q13) fun h => q13) (Tropic.fork q5 7 (fun h => q12) (Tropic.fork q5 8 (fun h => q14)
                                            fun h => q15)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => max (q8 - (Scale.R.val (Curve.Bundle.pole a a (Hom.id X)) + Scale.R.val q11)) 0) fun h => 2) (Tropic.fork q5 12
           (fun h => std r) (Tropic.fork q5 13 (fun h => q8) fun h => Scale.R.val q11))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => Scale.R.val (Curve.Bundle.pole a a (Hom.id X))) fun h => Scale.R.val (Curve.Bundle.pole a a
           (Hom.id X)) + Scale.R.val q11) (Tropic.fork q5 17 (fun h => q8 - (Scale.R.val (Curve.Bundle.pole a a (Hom.id X)) + Scale.R.val q11)) (Tropic.fork q5 18 (fun h => Tropic.Op.sub q5 (max (q8 - (Scale.R.val (Curve.Bundle.pole a a
           (Hom.id X)) + Scale.R.val q11)) 0) (q8 - (Scale.R.val (Curve.Bundle.pole a a (Hom.id X)) + Scale.R.val q11))) fun h => Scale.R.val (Curve.Bundle.pole a a (Hom.id X)) - 0)))) }
         have q17 := Tropic.spot_intro q5 q16 0 (Tropic.Op.sub q5 q7 q9) 25 rfl rfl
         have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q16 1 q9 25 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) (Tropic.Op.subRow q5 q7 q9)
         have q19 := Tropic.spot_intro q5 q16 4 (Tropic.Step.zero q5) 25 rfl rfl
         have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 3 q10 25 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) (Tropic.Op.subRow q5 q7 (Tropic.Step.zero q5))
         have q21 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q20)
         have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
         have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q21) (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q19 q22)
         let q26 := Tropic.Step.two q5
         have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q9 _ (Tropic.spot_intro q5 q16 1 q9 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 12 _ 25 rfl rfl) q8 _
           (@Tropic.spot_intro q5 q16 13 q8 25 rfl rfl) (@Tropic.Op.subRow q5 q8 _))) _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 q13 _ (@Tropic.spot_intro q5 q16 6 q13 25 rfl rfl) _ _
           (@Tropic.spot_intro q5 q16 12 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 14 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 15 _ 25 rfl rfl) _ _
           (@Tropic.spot_intro q5 q16 14 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 16 _ 25 rfl rfl) rfl))
         have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 18 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 17 _ 25 rfl rfl) _ _
           (@Tropic.spot_intro q5 q16 10 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 19 _ 25 rfl rfl) _ _ q19 _ _ (@Tropic.spot_intro q5 q16 15 _ 25 rfl rfl)
           (@Tropic.Op.subRow q5 _ _))
         have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 17 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 16 _ 25 rfl rfl) q8 _ (@Tropic.spot_intro q5 q16 13 q8 25 rfl rfl)
           (@Tropic.Op.subRow q5 q8 _)) _ q29
         have q31 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30)
         have q32 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
         have q36 := fun (q34 : Tropic.Cmp q5 2 q14 q12) => Iff.mp (@Iff.refl _) h (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q34)
         have q38 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 5 _ 25 rfl rfl) q13 _ (Tropic.spot_intro q5 q16 6 q13 25 rfl rfl) q12 _
           (Tropic.spot_intro q5 q16 7 q12 25 rfl rfl) (@Tropic.Op.subRow q5 q12 q13)))
         have q40 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q5 q16 5 _ 25 rfl rfl) (Tropic.Op.maxX q5 q13 (Tropic.Step.zero q5))
         have q49 := @Curve.Bundle.pole_id _ _ _ _ _ _ _ X X' a qi1 qi2 (Roof.fast t)
         have q50 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) q14 (Scale.R.val (Curve.Bundle.pole a a (Hom.id X)) - 0)) (@Iff.refl _) q49
         have q55 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
         have q82 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl)
         have q83 := Tropic.Mag.ofUnit _ _ (Scale.v t.h) _ (Tropic.Mag.negUnit _ _ _ q82)
         have q87 := fun (q85 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q85)
         have q96 := Tropic.Lin.ofZero _ _ true 2 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.rscale q5 q16 _ _ (Tropic.spot_intro q5 q16 11 2 25 rfl rfl) q14 _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)))
         have q99 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2)
         have q101 := fun (q95 : ¬Tropic.Cmp q5 q26 2 q14) => have q97 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) q95 :); have q98 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 25 8))) q97 2 :); (Tropic.Lin.finish q5 q16 true 2 true (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.spot_intro q5 q16 11 2 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.spot (Nat.pow 25 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 8)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) 2))
                                         (Tropic.Lin.plus _ _ _ _ _ q96 _ q98) 0 (@Tropic.checked q5 q16 _ 25 rfl rfl) q99 :)
         have q104 := fun (q102 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q102)
         have q105 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 11 2 25 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) (Classical.byContradiction q101) q104 (Tropic.Mag.twoMark q5 (Scale.v t.h))
         have q113 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q16 18 _ 25 rfl rfl) (@Tropic.Op.maxX q5 _ _)
         have q125 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q82)
         have q143 := fun (q1 : ¬AlmostLE 2 q3 (Scale.ofReal G r)) => have q47 := (fun (q46 : ¬Grow 2 1 (max q6 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q48 := (@Iff.mp _ (Tropic.Cmp q5 2 q14 q7) (@RTrop.grow G _ _ _)
           (Classical.byContradiction q47) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ q48 (Tropic.Step.cmp_z _ _ _ _ q50) :); have q57 := (fun (q45 : Tropic.Good q5 false false q10) => have q52 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
           (Tropic.spot_intro q5 q16 3 q10 25 rfl rfl) q45 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q19 rfl) (Tropic.Pack.spot (Nat.pow 25 3)) q52 :);
           have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q16 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q20)) _ q53 :); (Tropic.Lin.finish q5 q16 false q7 false (Tropic.Pack.spot (Nat.pow 25 2))
           (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 3)))) q54 0 q55 q51 :) :); have q69 := (fun (q63 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q9)) =>
           have q64 := (Tropic.Op.maxComp q5 q9 (Tropic.Step.zero q5) q63 :); have q65 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q16 3 q10 25 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
           (Nat.pow 25 4)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q19 rfl) (Tropic.Pack.spot (Nat.pow 25 3)) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q16 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q20)) _ q66 :);
           (Tropic.Lin.finish q5 q16 false q7 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
           (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 3)))) q67 0 q55 q51 :) :);
           have q70 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q17 (Classical.byContradiction q69) :); have q74 := (fun (q61 : ¬Tropic.Cmp q5 q26 q7 q9) => have q62 := (Tropic.Lin.ofSmall _ _ false _ false _ _
           (Tropic.spot_intro q5 q16 1 q9 25 rfl rfl) q61 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 1)) q62 (Tropic.Pack.spot (Nat.pow 25 0)) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _
           (@Tropic.Lin.ofZero q5 q16 _ q7 _ (@Tropic.Lin.rzNeg q5 q16 _ q18)) _ q71 :); (Tropic.Lin.finish q5 q16 false q7 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) (Tropic.Pack.plus
           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1))
           (Tropic.Pack.spot (Nat.pow 25 0)))) q72 0 (@Tropic.checked q5 q16 _ 25 rfl rfl) q51 :) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q9 25 rfl rfl)
           (Classical.byContradiction q74) q51 (Tropic.Mag.twoMark q5 2) :); have q131 := (fun (q24 : Tropic.Promo q5 true q10 q9) => have q58 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q24) q57 :); have q78 := (fun
           (q33 : Tropic.Promo q5 true q9 q13) => have q43 := (fun (q37 : ¬Tropic.Promo q5 true q13 q12) => have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 7 q12 25 rfl rfl) q37 :);
           have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q39 (Tropic.Pack.spot (Nat.pow 25 5)) q40 :); (Tropic.Lin.finish q5 q16 true q13 true (Tropic.Pack.spot (Nat.pow 25 6))
           (Tropic.spot_intro q5 q16 6 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q41) 0 (@Tropic.checked q5 q16 _ 25 rfl rfl)
           (Tropic.Step.promo_sign _ _ _ _ q33) :) :); have q44 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43) :); have q59 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q33) q58 :);
           have q60 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q16 6 q13 25 rfl rfl) _ _ (Tropic.spot_intro q5 q16 7 q12 25 rfl rfl) q44 q59 (Tropic.Mag.twoMark q5 2) :); have q76 := (Tropic.Mag.plus _ _ _ _
           (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ _ q14 _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) q7 _ (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) q48 (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.rootMark q5 _)) _
           (@Tropic.Mag.weak q5 q16 _ q26 q9 _ (Tropic.spot_intro q5 q16 1 q9 25 rfl rfl) q13 _ (Tropic.spot_intro q5 q16 6 q13 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q33) q58 (@Tropic.Mag.twoMark q5 _))) _
           (Tropic.Mag.plus _ _ _ _ q60 _ q75) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 7 q12 25 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) q36 (Tropic.Step.cmp_link _ q26 _ _ q44 q59) _ q76
           (@Tropic.checked q5 q16 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 6 q13 25 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q19 q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q79 :); have q111 := (fun (q81 : Tropic.Promo q5 true q9 (max (q8 - (Scale.R.val
           (Curve.Bundle.pole a a (Hom.id X)) + Scale.R.val q11)) 0)) => have q93 := (fun (q84 : Tropic.Cmp q5 q26 q15 q14) => have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 q15 25 rfl rfl) _ _
           (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) q84 q87 (Tropic.Mag.twoMark q5 (Scale.v t.h)) :); have q89 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 9 q15 25 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q83 _ q88)
           (@Tropic.checked q5 q16 _ 25 rfl rfl) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) q48 (Tropic.Step.cmp_z _ _ _ _ q50) q89 :);
           have q91 := (Tropic.Mag.plus _ _ _ _ q90 _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q26 q9 _ (Tropic.spot_intro q5 q16 1 q9 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 10 _ 25 rfl rfl)
           (@Tropic.Step.promo_cmp q5 q9 _ _ q81) q58 (Tropic.Mag.twoMark q5 (Scale.v t.h))) _ (@Tropic.Mag.weak q5 q16 _ q26 q7 _ (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 1 q9 25 rfl rfl)
           (Classical.byContradiction q74) q51 (Tropic.Mag.twoMark q5 (Scale.v t.h)))) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 10 _ 25 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) (@Iff.mp _ _
           (@Iff.refl _) (@Curve.Bundle.pole_pair G κ C κH H t R X X Y X' X' Y' a a b qi1 qi2 _ f _)) (@Tropic.Step.cmp_link q5 q26 q9 _ (@Tropic.Step.promo_cmp q5 q9 _ _ q81) q58) _ q91 (@Tropic.checked q5 q16 _ 25 rfl rfl) :);
           (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q16 9 q15 25 rfl rfl) _ _ (Tropic.spot_intro q5 q16 11 2 25 rfl rfl) (Tropic.Step.cost_ub _ _ q93) q87 (Tropic.Mag.twoMark q5
           (Scale.v t.h)) :); have q106 := (Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q94 _ q105) :); have q107 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 9 q15 25 rfl rfl) _ q106
           (@Tropic.checked q5 q16 _ 25 rfl rfl) :); have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) q48 (Tropic.Step.cmp_z _ _ _ _ q50) q107 :);
           have q109 := (Tropic.Mag.plus _ _ _ _ q108 _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q26 q9 _ (Tropic.spot_intro q5 q16 1 q9 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 10 _ 25 rfl rfl)
           (@Tropic.Step.promo_cmp q5 q9 _ _ q81) q58 (Tropic.Mag.twoMark q5 (Scale.v t.h))) _ (@Tropic.Mag.weak q5 q16 _ q26 q7 _ (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 1 q9 25 rfl rfl)
           (Classical.byContradiction q74) q51 (Tropic.Mag.twoMark q5 (Scale.v t.h)))) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 10 _ 25 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl)
           (@Iff.mp _ _ (@Iff.refl _) (@Curve.Bundle.pole_pair G κ C κH H t R X X Y X' X' Y' a a b qi1 qi2 _ f _)) (@Tropic.Step.cmp_link q5 q26 q9 _ (@Tropic.Step.promo_cmp q5 q9 _ _ q81) q58) _ q109
           (@Tropic.checked q5 q16 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :) :); have q112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 10 _ 25 rfl rfl) q111 :); have q119 := (fun (q27 : ¬Tropic.Promo q5 true q9
           (Scale.R.val (Curve.Bundle.pole a a (Hom.id X)) - 0)) => have q114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 19 _ 25 rfl rfl) q27 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
           (Nat.pow 25 18)) q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q112 _ q115 :);
           have q117 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q31 _ q80) _ q116 :); (Tropic.Lin.finish q5 q16 true q9 true (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q5 q16 1 q9 25 rfl rfl) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 25 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
           (Nat.pow 25 17)) (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18))
           (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 25 15))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 25 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19)))))) q117 0 (@Tropic.checked q5 q16 _ 25 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q24) :) :);
           have q120 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q119) :); have q124 := (fun (q25 : Tropic.Cmp q5 q26 q15 q14) => have q121 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) _ _
           (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) q48 (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.forceMark q5 q16 _ _ _ (Tropic.spot_intro q5 q16 9 q15 25 rfl rfl) _ (@Tropic.Mag.plus q5 q16 _ _ q83 _
           (@Tropic.Mag.weak q5 q16 _ q26 q15 _ (Tropic.spot_intro q5 q16 9 q15 25 rfl rfl) q14 _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) q25 q87 (Tropic.Mag.twoMark q5 (Scale.v t.h)))) (@Tropic.checked q5 q16 _ 25 rfl rfl)) :);
           have q122 := (Tropic.Mag.plus _ _ _ _ q121 _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q26 q9 _ (Tropic.spot_intro q5 q16 1 q9 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 19 _ 25 rfl rfl) q120 q58
           (Tropic.Mag.twoMark q5 (Scale.v t.h))) _ (@Tropic.Mag.weak q5 q16 _ q26 q7 _ (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 1 q9 25 rfl rfl) (Classical.byContradiction q74) q51 (Tropic.Mag.twoMark q5
           (Scale.v t.h)))) :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 19 _ 25 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
           (@Curve.Bundle.pole_id G κ C κH H t R X X' a qi1 qi2 _)) (Tropic.Step.cmp_link _ q26 _ _ q120 q58) _ q122 (@Tropic.checked q5 q16 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q123 :) :); have q126 := (Tropic.Mag.plus _ _ _ _ q125 _
           (@Tropic.Mag.plus q5 q16 q26 _ (@Tropic.Mag.weak q5 q16 q26 q26 q15 _ (Tropic.spot_intro q5 q16 9 q15 25 rfl rfl) _ _ (Tropic.spot_intro q5 q16 11 2 25 rfl rfl) (@Tropic.Step.cost_ub q5 _ q124) q87
           (@Tropic.Mag.rootMark q5 q26)) _ (@Tropic.Mag.weak q5 q16 q26 q26 _ _ (Tropic.spot_intro q5 q16 11 2 25 rfl rfl) q14 _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) (Classical.byContradiction q101) q104
           (@Tropic.Mag.rootMark q5 q26))) :); have q127 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 9 q15 25 rfl rfl) _ q126 (@Tropic.checked q5 q16 _ 25 rfl rfl) :); have q128 := (Tropic.Mag.marked _ _ _ _ _
           (Tropic.spot_intro q5 q16 9 q15 25 rfl rfl) q127 :); have q129 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q82) _ q128 :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 8 q14 25 rfl rfl) _ _
           (Tropic.spot_intro q5 q16 9 q15 25 rfl rfl) q124 (Tropic.Step.cmp_z _ _ _ _ q50) _ q129 (@Tropic.checked q5 q16 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q130 :) :); have q132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
           (Tropic.spot_intro q5 q16 1 q9 25 rfl rfl) q131 :); have q133 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q69) :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) q132
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q17 q133) :); have q141 := (fun (q135 : Tropic.Good q5 true true q10) => have q136 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q5 q9
           (Tropic.Step.zero q5)) q135 :); have q137 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q16 3 q10 25 rfl rfl) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 4))
           (Tropic.Lin.ofGood _ _ false q7 false _ _ q19 rfl) (Tropic.Pack.spot (Nat.pow 25 3)) q137 :); have q139 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q16 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q20)) _ q138 :);
           (Tropic.Lin.finish q5 q16 false q7 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q5 q16 2 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
           (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 3)))) q139 0 q55 q51 :) :);
           (Tropic.Lin.finish q5 q16 true q10 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro _ _ 3 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot
              (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 25 0))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q134) 0 (@Tropic.checked q5 q16 _ 25 rfl rfl) q141 :)
         exact Classical.byContradiction q143))
  have e : ((HX.Hom.id X).pair f).preimage ⊥ = ⊥ := by
    ext; simp +contextual [HX.Obj.El.ext_iff]
  rw [← s.cold.cut_preimage w.cold, ← s.cold.cut_image w.cold,e,
    ← HX.Hom.graphOver_eq_image, HX.Hom.graphOver_top,
    s.cold.cut_bot, w.cold.cut_bot,s.cold.cut_top,
    top_inf_eq,sup_bot_eq,w.deg_bot,s.deg_bot,add_zero,zero_add] at k
  exact k

end Seed

namespace Funds
variable [C.Compact] [R.Graded] [R.IsFree]
  [D.Full] [D.Bounded] [∀ v, (hotStage v).Full] [∀ v, (hotStage v).Bounded]
  (p : d.Funds wt)
  (s : d.Seed a F) (z : d.Seed b J)

theorem fee (f : X ⟶ₕ Y) {r : ℝ} (h : a.pole b f ≤ₐ[2] G.ofReal r) :
    (p.kit.bundle s.stamp).Fee (p.kit.bundle z.stamp) (s.cold.map z.cold f) r := by
  rw [Bundle.Fee, Kit.deg_bundle, Kit.deg_prod_bundle]
  rw [← s.cold.cut_graph z.cold f]
  exact s.graph_grade f (s.stamp.prod z.stamp).label.s h

theorem sync (v : FinPlace K) {f g} (h : a.Spec b (std v.1) f g) :
    (p.kit.bundle s.stamp).Sync (p.kit.bundle z.stamp) (s.cold.map z.cold f) v
      ((s.hot v).map (z.hot v) g) := by
  intro x y
  rw [Kit.red_prod_bundle]
  rw [← s.cold.cut_graph z.cold f]
  have e : (p.kit.prod s.stamp z.stamp).red v ((s.cold.prod z.cold).cut f.graph)
      = ((s.hot v).map (z.hot v) g).graph := by
    apply Heat.Link.Models.graph
    rw [← h.graph]
    exact (s.stamp.prod z.stamp).label.s.red v f.graph
  rw [e]
  exact Tower.Hom.mem_graph _


def portal : RCPortal V p.kit.build where
  toDeck := d
  weight := p.weight
  contourLaw := d.contourLaw
  coat u := p.kit.coat u.stamp
  bias₀ u := Relax.bias u.cap
  lower₀ u U _ h := (u.lower U h).trans (p.kit.deg_bundle u.stamp _).ge
  attain₀ u _ _ h := u.relax.attain ((p.kit.deg_bundle u.stamp _).symm.trans h)
  fee₀ u w f _ h := p.fee u w f h
  sync₀ u w v _ _ h := p.sync u w v h

end RCPortal.Deck.Funds

public instance [StagePortalTheory] : RCPortalTheory where
  create V wt k deep pays any := by
    obtain ⟨X,Y,_⟩ := id any
    let y := Y (std (⟨2,Nat.prime_two⟩ : Nat.Primes))
    obtain ⟨_,_,_,_,_,_,_,unit,⟨d⟩⟩ := RCPortal.exists_deck X y V deep pays
    have p : d.Funds wt := ⟨fun _ => unit,k,any⟩
    exact ⟨p.kit.build,inferInstance,⟨p.portal⟩⟩

end OAI.NumberTheory.ShaFiniteness
