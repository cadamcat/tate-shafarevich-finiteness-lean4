-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Low.Fitting

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

namespace Tune
variable {G L : Scale} {t : Tune G L} {C : L.R} {X Y : G.R}
open Oracle Filter

def clip (t : Tune G L) (C : L.R) (X : G.R) :=
  L.res (min C.val (X/t.unit).val)

theorem clip_approx (h : 0 ≤ X) :
    min C.val (X/t.unit).val =ₐ[L.v] (t.clip C X).val :=
  Scale.res_approx (by
    have : 0 ≤ X/t.unit := div_nonneg h t.pos.le
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := min (Scale.R.val C) (Scale.R.val (X / t.unit))
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.two q5
     let q8 := Scale.R.val t.unit
     have q9 := Tropic.Step.inv_good q5 q8 (Tropic.Op.inv q5 q8) rfl true true
     have q10 := Tropic.Step.inv_good q5 q8 (Tropic.Op.inv q5 q8) rfl false false
     have q13 := fun (q7 : Tropic.Good q5 false false q8) => have q11 := (Iff.mp q9 (Tropic.Step.of_zero _ _ true (Iff.mpr q10 q7)) :);
       (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q11 :)
     let q14 := Tropic.Step.one q5
     have q15 := Tropic.Step.cmp_link q5 (Scale.v G) q8 q14 (@Scale.R.mod G t.unit) q13
     let q17 := Scale.R.val X / q8
     let q18 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Scale.R.val C) (Tropic.fork q5 1 (fun h => q2) fun h => q17)) (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h =>
       Tropic.Op.sub q5 (Scale.R.val C) q2) fun h => Tropic.Op.sub q5 q17 q2)) }
     have q19 := Tropic.spot_intro q5 q18 0 (Scale.R.val C) 11 rfl rfl
     have q22 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 4 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 1 q2 11 rfl rfl) _ _ q19 (@Tropic.Op.subRow q5 _ q2))) _
       (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 5 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 1 q2 11 rfl rfl) q17 _ (Tropic.spot_intro q5 q18 2 q17 11 rfl rfl) (@Tropic.Op.subRow q5 q17 q2))
     have q29 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 4 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 1 q2 11 rfl rfl) _ _ q19 (@Tropic.Op.subRow q5 _ q2)))
     have q35 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q5 q18 4 _ 11 rfl rfl) (Tropic.Op.minX q5 (Scale.R.val C) q17)
     have q39 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 5 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 1 q2 11 rfl rfl) q17 _
       (Tropic.spot_intro q5 q18 2 q17 11 rfl rfl) (@Tropic.Op.subRow q5 q17 q2)))
     have q45 := @Iff.mp _ (Tropic.Good q5 true false q17) (@RTrop.le G 0 (X / t.unit)) this
     have q54 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
     have q56 := fun (q1 : ¬Scale.Mod L q2) => have q24 := (fun (q3 : Tropic.Cmp q5 q6 q2 (Scale.R.val C)) => have q16 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (Scale.v L) q2 q14 q1) :);
       have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q18 3 q14 11 rfl rfl) (@Scale.R.mod L C) q16 (Tropic.Mag.rootMark q5 (Scale.v L)) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q18 1 q2 11 rfl rfl) _ _ q19 q3 (Tropic.Step.cmp_z q5 (Scale.v L) q2 q14 q1) (Tropic.Mag.twoMark q5 (Scale.v L)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 3 q14 11 rfl rfl) _ _
       (Tropic.spot_intro q5 q18 1 q2 11 rfl rfl) q1 q15 _ (Tropic.Mag.plus _ _ _ _ q20 _ q21) q22 :); (Tropic.Mag.finish _ _ q23 :) :); have q32 := (fun (q28 : Tropic.Good q5 false false (Tropic.Op.sub q5 (Scale.R.val C) q2)) =>
       have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q19 q24) (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.Lin.ofGood q5 q18 _ q2 _ _ _
       (@Tropic.spot_intro q5 q18 4 _ 11 rfl rfl) q28) :); (Tropic.Lin.finish q5 q18 false q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q18 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot
       (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q30) 0 (@Tropic.checked q5 q18 _ 11 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v L) q2 q14 q1) :) :); have q33 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q17 q2) true
       (Tropic.Op.minComp q5 (Scale.R.val C) q17 q32) :); have q34 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q5 q18 5 _ 11 rfl rfl) q33 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q35
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q34 :); have q41 := (Tropic.Lin.ofGood _ _ false q2 false _ _ (@Tropic.spot_intro q5 q18 5 _ 11 rfl rfl) (Tropic.Op.minComp q5 (Scale.R.val C) q17 q32) :); have q44 := (fun
       (q38 : ¬Tropic.Cmp q5 q6 q2 q17) => have q40 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q18 2 q17 11 rfl rfl) q38 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 2))) q40 (Tropic.Pack.spot (Nat.pow 11 5)) q41 :); (Tropic.Lin.finish q5 q18 false q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q18 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot
       (Nat.pow 11 5)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q42) 0 (@Tropic.checked q5 q18 _ 11 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v L) q2 q14 q1) :) :); have q47 := (fun (q37 : Tropic.Good q5 true true q17) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q44) (Tropic.Step.cmp_z q5 (Scale.v L) q2 q14 q1) (Tropic.Step.sign_zero _ _ q45 q37) :); have q49 := (fun (q25 : ¬Tropic.Promo q5 true q17 (Scale.R.val C)) => have q27 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q17 _ q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q25) :); (Tropic.Lin.finish q5 q18 true q17 true (Tropic.Pack.spot (Nat.pow 11 2))
       (Tropic.spot_intro q5 q18 2 q17 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q36) 0 (@Tropic.checked q5 q18 _ 11 rfl rfl) q47 :) :);
       have q50 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) (Tropic.Step.cmp_z q5 (Scale.v L) q2 q14 q1) :);
       have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q17 11 rfl rfl) (Classical.byContradiction q44) (Tropic.Step.cmp_z q5 (Scale.v L) q2 q14 q1)
       (Tropic.Mag.rootMark q5 q6) :); have q53 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q18 2 q17 11 rfl rfl) _ _ q19 q50 q51 (Tropic.Mag.rootMark q5 q6) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _
       (Tropic.spot_intro q5 q18 1 q2 11 rfl rfl) q24 (Tropic.Step.cmp_link _ q6 _ _ q50 q51) _ (Tropic.Mag.plus _ _ _ _ q52 _ q53) q54 :); (Tropic.Mag.finish _ _ q55 :)
     exact Classical.byContradiction q56))

theorem clip_le (h : 0 ≤ X) :
    (t.clip C X).val ≤ₐ[L.v] (X/t.unit).val := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   have q4 := Tropic.Op.subRow q3 (Scale.R.val (clip t C X)) (Scale.R.val (X / t.unit))
   let q5 := Scale.R.val (clip t C X) - Scale.R.val (X / t.unit)
   let q6 := max q5 0
   let q7 := Tropic.Op.sub q3 q6 (Tropic.Step.zero q3)
   let q8 : (Tropic.Basis q3) := { base := 21, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => Scale.R.val (X / t.unit)) (Tropic.fork q3 2 (fun h => Scale.R.val (clip t C X)) (Tropic.fork q3 3 (fun h =>
                                     Tropic.Op.sub q3 q6 q5) fun h => q6))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => q7) (Tropic.fork q3 6 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 (Scale.R.val (X / t.unit)) (min
     (Scale.R.val C) (Scale.R.val (X / t.unit))))) (Tropic.fork q3 8 (fun h => min (Scale.R.val C) (Scale.R.val (X / t.unit))) (Tropic.fork q3 9 (fun h => min (Scale.R.val C) (Scale.R.val (X / t.unit)) - Scale.R.val (clip t C X)) fun h =>
     Tropic.Step.one q3))) }
   have q9 := Tropic.spot_intro q3 q8 1 (Scale.R.val (X / t.unit)) 21 rfl rfl
   have q10 := Tropic.spot_intro q3 q8 2 (Scale.R.val (clip t C X)) 21 rfl rfl
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 0 q5 21 rfl rfl) _ _ q9 _ _ q10 q4
   have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 q8 3 _ 21 rfl rfl) _ _ (Tropic.spot_intro q3 q8 0 q5 21 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 q6 21 rfl rfl) (Tropic.Op.subRow q3 q6 q5)
   have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
   have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 8 _ 21 rfl rfl) _ _ q9 (@Tropic.Op.subRow q3 _ _))) _
     (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 9 _ 21 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q3 q8 8 _ 21 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 q7 _ (@Tropic.spot_intro q3 q8 5 q7 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 6 _ 21 rfl rfl) q6 _ (Tropic.spot_intro q3 q8 4 q6 21 rfl rfl)
     (@Tropic.Op.subRow q3 q6 _))) _ q14
   have q16 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q15)
   have q17 := Tropic.spot_intro q3 q8 6 (Tropic.Step.zero q3) 21 rfl rfl
   have q18 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
   have q19 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q17 (Tropic.Step.of_zero _ _ false q18)
   have q20 := Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.spot (Nat.pow 21 6)) q19
   have q23 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 q7 _ (@Tropic.spot_intro q3 q8 5 q7 21 rfl rfl) _ _ q17 q6 _ (Tropic.spot_intro q3 q8 4 q6 21 rfl rfl) (@Tropic.Op.subRow q3 q6 _)))
   have q37 := Tropic.spot_intro q3 q8 10 (Tropic.Step.one q3) 21 rfl rfl
   have q43 := Tropic.Op.minY q3 (Scale.R.val C) (Scale.R.val (X / t.unit))
   have q44 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q3 q8 7 _ 21 rfl rfl) q43
   have q52 := fun (q1 : ¬AlmostLE (Scale.v L) (Scale.R.val (clip t C X)) (Scale.R.val (X / t.unit))) => have q27 := (fun (q26 : ¬Tropic.Cmp q3 (Scale.v L) (Tropic.Step.one q3) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :);
     have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (@Tropic.Step.cmp_z q3 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@clip_approx G L t C X h))) :); have q30 := (fun (q22 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q6 q7) =>
     have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q8 5 q7 21 rfl rfl) q22 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q17 rfl)
     (Tropic.Pack.spot (Nat.pow 21 5)) q24 :); (Tropic.Lin.finish q3 q8 false q6 false (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q3 q8 4 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))))
     (Tropic.Lin.plus _ _ _ _ _ q23 _ q25) 0 (@Tropic.checked q3 q8 _ 21 rfl rfl) q28 :) :); have q33 := (fun (q21 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q6 q5)) => have q31 := (Tropic.Op.maxComp q3 q5 (Tropic.Step.zero q3) q21 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q28 q31 :) :); have q34 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q33) :); have q35 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
     (@Tropic.spot_intro q3 q8 3 _ 21 rfl rfl) q34 :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q3 q8 4 q6 21 rfl rfl) (Classical.byContradiction q27) (@Tropic.Step.cmp_z q3 _ _ _ (@Iff.mp _ _ (@Iff.refl _)
     (@clip_approx G L t C X h))) (Tropic.Mag.rootMark q3 (Scale.v L)) :); have q41 := (fun (q36 : Tropic.Promo q3 false q7 (min (Scale.R.val C) (Scale.R.val (X / t.unit)) - Scale.R.val (clip t C X))) =>
     have q39 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.plus q3 q8 _ _ (@Tropic.Mag.weak q3 q8 _ _ q6 _ (Tropic.spot_intro q3 q8 4 q6 21 rfl rfl) q7 _ (Tropic.spot_intro q3 q8 5 q7 21 rfl rfl) (Classical.byContradiction q30) q28
     (@Tropic.Mag.twoMark q3 _)) _ (@Tropic.Mag.weak q3 q8 _ _ q7 _ (Tropic.spot_intro q3 q8 5 q7 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 9 _ 21 rfl rfl) (@Tropic.Step.promo_cmp q3 q7 _ _ q36) (@Tropic.Step.cmp_link q3 _ q6 q7
     (Classical.byContradiction q30) q28) (@Tropic.Mag.twoMark q3 _))) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q8 9 _ 21 rfl rfl) _ _ q37 (@Iff.mp _ _ (@Iff.refl _) (@clip_approx G L t C X h))
     (@Tropic.Step.cmp_link q3 _ q7 _ (@Tropic.Step.promo_cmp q3 q7 _ _ q36) (@Tropic.Step.cmp_link q3 _ q6 q7 (Classical.byContradiction q30) q28)) _ q39 (@Tropic.checked q3 q8 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :) :);
     have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q8 9 _ 21 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 7)) q44 (Tropic.Pack.spot (Nat.pow 21 9)) q42 :);
     have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q35 _ q45 :); have q50 := (fun (q47 : Tropic.Good q3 true true q7) => have q48 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q3 q5
     (Tropic.Step.zero q3)) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q28 q48 :) :);
     (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 21 5)) (@Tropic.spot_intro _ _ 5 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
        (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))))) (Tropic.Pack.spot (Nat.pow 21 6)))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q46) 0
        (@Tropic.checked q3 q8 _ 21 rfl rfl) q50 :)
   exact Classical.byContradiction q52)

theorem clip_mono (h : 0 ≤ X) (e : X ≤ Y) : t.clip C X ≤ t.clip C Y := by
  have : X/t.unit ≤ Y/t.unit := by gcongr; exact t.pos.le
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.R.val t.unit
   have q5 := Tropic.Op.subRow q3 (Scale.R.val X / q4) (min (Scale.R.val C) (Scale.R.val (X / t.unit)))
   let q6 := Scale.R.val (clip t C X)
   let q7 := Scale.R.val (clip t C Y)
   let q8 := Tropic.Op.sub q3 q6 q7
   let q9 := min (Scale.R.val C) (Scale.R.val (Y / t.unit))
   let q10 := Tropic.Step.one q3
   let q11 : (Tropic.Basis q3) := { base := 25, env := Tropic.fork q3 7 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q8) fun h => q7) (Tropic.fork q3 2 (fun h => q6) fun h => Tropic.Op.sub q3 (Scale.R.val X / q4) (min
                                      (Scale.R.val C) (Scale.R.val (X / t.unit))))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => min (Scale.R.val C) (Scale.R.val (X / t.unit))) fun h => Scale.R.val X / q4) (Tropic.fork q3 6 (fun h => min
                                      (Scale.R.val C) (Scale.R.val (X / t.unit)) - q6) fun h => Tropic.Op.sub q3 (Scale.R.val Y / q4) q9))) (Tropic.fork q3 11 (Tropic.fork q3 9 (Tropic.fork q3 8 (fun h => q9) fun h => Scale.R.val Y / q4)
     (Tropic.fork q3 10 (fun h => q9 - q7) fun h => Tropic.Op.sub q3 (Scale.R.val X / q4) (Scale.R.val Y / q4))) (Tropic.fork q3 13 (Tropic.fork q3 12 (fun h => q10) fun h => Tropic.Op.sub q3 (Scale.R.val C) (min (Scale.R.val C)
     (Scale.R.val (X / t.unit)))) (Tropic.fork q3 14 (fun h => Scale.R.val C) fun h => Tropic.Op.sub q3 (Scale.R.val C) q9))) }
   have q12 := Tropic.spot_intro q3 q11 3 (Tropic.Op.sub q3 (Scale.R.val X / q4) (min (Scale.R.val C) (Scale.R.val (X / t.unit)))) 25 rfl rfl
   have q13 := Tropic.spot_intro q3 q11 4 (min (Scale.R.val C) (Scale.R.val (X / t.unit))) 25 rfl rfl
   have q14 := Tropic.spot_intro q3 q11 5 (Scale.R.val X / q4) 25 rfl rfl
   have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q5)
   have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 6 _ 25 rfl rfl) q6 _ (@Tropic.spot_intro q3 q11 2 q6 25 rfl rfl) _ _ q13 (@Tropic.Op.subRow q3 _ q6))
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 0 q8 25 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q7 25 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q6 25 rfl rfl) (Tropic.Op.subRow q3 q6 q7)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 7 _ 25 rfl rfl) q9 _ (@Tropic.spot_intro q3 q11 8 q9 25 rfl rfl) _ _ (@Tropic.spot_intro q3 q11 9 _ 25 rfl rfl) (@Tropic.Op.subRow q3 _ q9)) _
     (@Tropic.Lin.rzPlus q3 q11 _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 10 _ 25 rfl rfl) q7 _ (Tropic.spot_intro q3 q11 1 q7 25 rfl rfl) q9 _ (@Tropic.spot_intro q3 q11 8 q9 25 rfl rfl) (@Tropic.Op.subRow q3 q9 q7)) _
     (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q3 q11 9 _ 25 rfl rfl) _ _ q14 (@Tropic.Op.subRow q3 _ _)))
   have q20 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
   let q26 := Tropic.Step.two q3
   have q38 := Tropic.Step.inv_good q3 q4 (Tropic.Op.inv q3 q4) rfl true true
   have q39 := Tropic.Step.inv_good q3 q4 (Tropic.Op.inv q3 q4) rfl false false
   have q42 := fun (q37 : Tropic.Good q3 false false q4) => have q40 := (Iff.mp q38 (Tropic.Step.of_zero _ _ true (Iff.mpr q39 q37)) :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q40 :)
   have q43 := Tropic.Step.cmp_link q3 (Scale.v G) q4 q10 (@Scale.R.mod G t.unit) q42
   have q49 := Tropic.Op.minY q3 (Scale.R.val C) (Scale.R.val X / q4)
   have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 13 _ 25 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q3 q11 14 _ 25 rfl rfl)
     (@Tropic.Op.subRow q3 _ _)))
   have q53 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzPlus q3 q11 _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 15 _ 25 rfl rfl) q9 _ (@Tropic.spot_intro q3 q11 8 q9 25 rfl rfl) _ _
     (@Tropic.spot_intro q3 q11 14 _ 25 rfl rfl) (@Tropic.Op.subRow q3 _ q9)) _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 10 _ 25 rfl rfl) q7 _ (Tropic.spot_intro q3 q11 1 q7 25 rfl rfl) q9 _
     (@Tropic.spot_intro q3 q11 8 q9 25 rfl rfl) (@Tropic.Op.subRow q3 q9 q7)))
   have q54 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q53)
   have q55 := Tropic.Op.minX q3 (Scale.R.val C) (Scale.R.val X / q4)
   have q56 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q3 q11 13 _ 25 rfl rfl) q55
   have q57 := Tropic.Lin.plus _ _ _ _ _ q54 (Tropic.Pack.spot (Nat.pow 25 13)) q56
   have q74 := Tropic.spot_intro q3 q11 11 (Tropic.Op.sub q3 (Scale.R.val X / q4) (Scale.R.val Y / q4)) 25 rfl rfl
   have q75 := Tropic.Op.leSub q3 (Scale.R.val X / q4) (Scale.R.val Y / q4)
   have q76 := @Iff.mp (Scale.R.val (X / t.unit) ≤ Scale.R.val (Y / t.unit)) (Tropic.Good q3 true true (Tropic.Op.sub q3 (Scale.R.val X / q4) (Scale.R.val Y / q4))) q75 (@Iff.mp _ _ (@RTrop.le G _ _) this)
   have q81 := fun (q1 : ¬clip t C X ≤ clip t C Y) => have q25 := (fun (q22 : Tropic.Good q3 false false q8) => have q23 := (@Iff.mpr _ (Tropic.Good q3 true true q8) (Tropic.Op.leSub q3 q6 q7) (Tropic.Step.of_zero _ _ true q22) :);
     have q24 := (Iff.mpr (@RTrop.le L (clip t C X) (clip t C Y)) q23 :); (q1 q24 :) :); have q33 := (fun (q29 : q6 = q7) => have q30 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q6 q7) q29) :); have q31 := (@Iff.mpr _
     (Tropic.Good q3 true true q8) (Tropic.Op.leSub q3 q6 q7) q30 :); have q32 := (Iff.mpr (@RTrop.le L (clip t C X) (clip t C Y)) q31 :); (q1 q32 :) :); have q34 := (Tropic.Op.impApp _ _ (@Scale.R.gap L (clip t C X) (clip t C Y)) (Iff.mpr
     (@Iff.refl _) q33) :); have q36 := (fun (q28 : ¬Tropic.Cmp q3 (Scale.v L) q10 q8) => @Iff.mp _ (¬¬Grow (Scale.v L) 1 (q6 - q7)) (@Iff.refl _) q34 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q11 12 q10 25 rfl rfl) _ _ (Tropic.spot_intro q3 q11 0 q8 25 rfl rfl) (Classical.byContradiction q36) q43 (Tropic.Mag.rootMark q3 (Scale.v L)) :); have q47 := (fun (q21 : Tropic.Promo q3 false q8 (min
     (Scale.R.val C) (Scale.R.val (X / t.unit)) - q6)) => have q27 := (Tropic.Step.cmp_link _ q26 _ _ (@Tropic.Step.promo_cmp q3 q8 _ _ q21) q25 :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.weak q3 q11 _ q26 q8 _
     (Tropic.spot_intro q3 q11 0 q8 25 rfl rfl) _ _ (@Tropic.spot_intro q3 q11 6 _ 25 rfl rfl) (@Tropic.Step.promo_cmp q3 q8 _ _ q21) q25 (@Tropic.Mag.twoMark q3 _)) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q3 q11 6 _ 25 rfl rfl) _ _ (Tropic.spot_intro q3 q11 12 q10 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@clip_approx G L t C X h)) q27 _ q45 (@Tropic.checked q3 q11 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :);
     have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q11 6 _ 25 rfl rfl) q47 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Lin.ofGood _ _ true q8 false _ _ q12 q49)
     (Tropic.Pack.spot (Nat.pow 25 6)) q48 :); have q60 := (fun (q58 : Tropic.Promo q3 true q8 (q9 - q7)) => have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q11 10 _ 25 rfl rfl) _ _
     (Tropic.spot_intro q3 q11 12 q10 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@clip_approx G L t C Y (@LE.le.trans _ _ _ X Y h e))) (@Tropic.Step.cmp_link q3 q26 q8 _ (@Tropic.Step.promo_cmp q3 q8 _ _ q58) q25) _
     (@Tropic.Mag.plus q3 q11 _ _ q44 _ (@Tropic.Mag.weak q3 q11 _ q26 q8 _ (Tropic.spot_intro q3 q11 0 q8 25 rfl rfl) _ _ (@Tropic.spot_intro q3 q11 10 _ 25 rfl rfl) (@Tropic.Step.promo_cmp q3 q8 _ _ q58) q25 (@Tropic.Mag.twoMark q3 _)))
     (@Tropic.checked q3 q11 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q11 10 _ 25 rfl rfl) q60 :); have q67 := (fun (q65 : Tropic.Good q3 true true q8) => q1
     (@Iff.mpr _ _ (@RTrop.le L (clip t C X) (clip t C Y)) (@Iff.mpr _ _ (Tropic.Op.leSub q3 q6 q7) q65)) :); have q69 := (fun (q51 : ¬Tropic.Cmp q3 q26 q8 (Tropic.Op.sub q3 (Scale.R.val C) q9)) =>
     have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q3 q11 15 _ 25 rfl rfl) q51 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) q62 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 10))) q61 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q48 _ q63 :); (Tropic.Lin.finish q3 q11 true q8 true (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro q3 q11 0 q8 25 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 10)))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q64) 0 (@Tropic.checked q3 q11 _ 25 rfl rfl) q67 :) :); have q70 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q25 :); have q71 := (Tropic.Op.minComp q3
     (Scale.R.val C) (Scale.R.val Y / q4) q70 :); have q72 := (Tropic.Step.of_zero _ (Tropic.Op.sub q3 (Scale.R.val Y / q4) q9) true q71 :); have q73 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q3 q11 7 _ 25 rfl rfl) q72 :);
     have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q74 q76) :); have q78 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q73 _ q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q20 _ q50) _ q78 :);
     (Tropic.Lin.finish q3 q11 true q8 true (Tropic.Pack.spot (Nat.pow 25 0)) (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 2)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) q79 0 (@Tropic.checked q3 q11 _ 25 rfl rfl) q67 :)
   exact Classical.byContradiction q81)

theorem clip_le_of (h : 0 ≤ X) {x} (w : t.Span X x) : t.clip C X ≤ x := by
  unfold Span at w
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (clip t C X)
   let q6 := Tropic.Op.sub q4 q5 (Scale.R.val x)
   let q7 := Tropic.Step.one q4
   let q8 := Scale.R.val t.unit
   have q9 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => q7) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val x))
                                        (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q5) fun h => q5 - Scale.R.val (X / t.unit)) (Tropic.fork q4 6 (fun h => Scale.R.val X / q8) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (max
     (q5 - Scale.R.val (X / t.unit)) 0) (q5 - Scale.R.val (X / t.unit))) fun h => max (q5 - Scale.R.val (X / t.unit)) 0))) }) 2 q6 17 rfl rfl
   have q10 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => q7) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val x))
                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q5) fun h => q5 - Scale.R.val (X / t.unit)) (Tropic.fork q4 6 (fun h => Scale.R.val X / q8) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (max
     (q5 - Scale.R.val (X / t.unit)) 0) (q5 - Scale.R.val (X / t.unit))) fun h => max (q5 - Scale.R.val (X / t.unit)) 0))) }) 3 (Scale.R.val x) 17 rfl rfl
   have q11 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => q7) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val x))
                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q5) fun h => q5 - Scale.R.val (X / t.unit)) (Tropic.fork q4 6 (fun h => Scale.R.val X / q8) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (max
     (q5 - Scale.R.val (X / t.unit)) 0) (q5 - Scale.R.val (X / t.unit))) fun h => max (q5 - Scale.R.val (X / t.unit)) 0))) }) 4 q5 17 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 q5 (Scale.R.val x))
   have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 17 rfl rfl) _ _ q11 (Tropic.Op.subRow q4 q5 (Scale.R.val X / q8))
   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 8 _ 17 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 17 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q4 _ 6 _ 17 rfl rfl) (@Tropic.Op.subRow q4 _ _))
   have q16 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
   let q21 := Tropic.Step.two q4
   have q32 := Tropic.Step.inv_good q4 q8 (Tropic.Op.inv q4 q8) rfl true true
   have q33 := Tropic.Step.inv_good q4 q8 (Tropic.Op.inv q4 q8) rfl false false
   have q36 := fun (q31 : Tropic.Good q4 false false q8) => have q34 := (Iff.mp q32 (Tropic.Step.of_zero _ _ true (Iff.mpr q33 q31)) :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q34 :)
   have q37 := Tropic.Step.cmp_link q4 (Scale.v G) q8 q7 (@Scale.R.mod G t.unit) q36
   have q40 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => q7) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val x))
                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q5) fun h => q5 - Scale.R.val (X / t.unit)) (Tropic.fork q4 6 (fun h => Scale.R.val X / q8) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (max
     (q5 - Scale.R.val (X / t.unit)) 0) (q5 - Scale.R.val (X / t.unit))) fun h => max (q5 - Scale.R.val (X / t.unit)) 0))) }) 8 (max (q5 - Scale.R.val (X / t.unit)) 0) 17 rfl rfl
   have q41 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => q7) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val x))
                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q5) fun h => q5 - Scale.R.val (X / t.unit)) (Tropic.fork q4 6 (fun h => Scale.R.val X / q8) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (max
     (q5 - Scale.R.val (X / t.unit)) 0) (q5 - Scale.R.val (X / t.unit))) fun h => max (q5 - Scale.R.val (X / t.unit)) 0))) }) 1 q7 17 rfl rfl
   have q42 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) q7 (max (q5 - Scale.R.val (X / t.unit)) 0)) (@Iff.refl _) (@clip_le _ L t C _ h)
   have q43 := Tropic.checked q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => q7) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val x))
                                      (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q5) fun h => q5 - Scale.R.val (X / t.unit)) (Tropic.fork q4 6 (fun h => Scale.R.val X / q8) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (max
     (q5 - Scale.R.val (X / t.unit)) 0) (q5 - Scale.R.val (X / t.unit))) fun h => max (q5 - Scale.R.val (X / t.unit)) 0))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 2)))))) 17 rfl rfl
   have q47 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => q7) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val x))
                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q5) fun h => q5 - Scale.R.val (X / t.unit)) (Tropic.fork q4 6 (fun h => Scale.R.val X / q8) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (max
     (q5 - Scale.R.val (X / t.unit)) 0) (q5 - Scale.R.val (X / t.unit))) fun h => max (q5 - Scale.R.val (X / t.unit)) 0))) }) 7 (Tropic.Op.sub q4 (max (q5 - Scale.R.val (X / t.unit)) 0) (q5 - Scale.R.val (X / t.unit))) 17 rfl rfl
   have q48 := Tropic.Op.maxX q4 (q5 - Scale.R.val (X / t.unit)) (Tropic.Step.zero q4)
   have q49 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => q7) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val x))
                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q5) fun h => q5 - Scale.R.val (X / t.unit)) (Tropic.fork q4 6 (fun h => Scale.R.val X / q8) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (max
     (q5 - Scale.R.val (X / t.unit)) 0) (q5 - Scale.R.val (X / t.unit))) fun h => max (q5 - Scale.R.val (X / t.unit)) 0))) }) 0 (Scale.R.val (X / t.unit) - Scale.R.val x) 17 rfl rfl
   have q57 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) q7 (Scale.R.val (X / t.unit) - Scale.R.val x)) (@Iff.refl _) w
   have q59 := Tropic.checked q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => q7) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val x))
                                      (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q5) fun h => q5 - Scale.R.val (X / t.unit)) (Tropic.fork q4 6 (fun h => Scale.R.val X / q8) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (max
     (q5 - Scale.R.val (X / t.unit)) 0) (q5 - Scale.R.val (X / t.unit))) fun h => max (q5 - Scale.R.val (X / t.unit)) 0))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 2)))))) 17 rfl rfl
   have q61 := fun (q1 : ¬clip t C X ≤ x) => have q20 := (fun (q18 : Tropic.Good q4 false false q6) => have q19 := (@Iff.mpr _ (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 q5 (Scale.R.val x)) (Tropic.Step.of_zero _ _ true q18) :); (q1
     (Iff.mpr (@RTrop.le L (clip t C X) x) q19) :) :); have q27 := (fun (q24 : q5 = Scale.R.val x) => have q25 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q5 _) q24) :); have q26 := (@Iff.mpr _
     (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 q5 (Scale.R.val x)) q25 :); (q1 (Iff.mpr (@RTrop.le L (clip t C X) x) q26) :) :); have q28 := (Tropic.Op.impApp _ _ (@Scale.R.gap L (clip t C X) x) (Iff.mpr (Iff.refl
     (¬q5 = Scale.R.val x)) q27) :); have q30 := (fun (q23 : ¬Tropic.Cmp q4 (Scale.v L) q7 q6) => @Iff.mp _ (¬¬Grow (Scale.v L) 1 (q5 - Scale.R.val x)) (@Iff.refl _) q28 (@Iff.mpr _ _ (@Iff.refl _) q23) :);
     have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q7 17 rfl rfl) _ _ q9 (Classical.byContradiction q30) q37 (Tropic.Mag.rootMark q4 (Scale.v L)) :); have q45 := (fun (q17 : Tropic.Promo q4 true q6 (max
     (q5 - Scale.R.val (X / t.unit)) 0)) => have q22 := (Tropic.Step.cmp_link _ q21 _ _ (@Tropic.Step.promo_cmp q4 q6 _ _ q17) q20 :); have q39 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.weak q4 _ _ q21 q6 _ q9 _ _
     (@Tropic.spot_intro q4 _ 8 _ 17 rfl rfl) (@Tropic.Step.promo_cmp q4 q6 _ _ q17) q20 (@Tropic.Mag.twoMark q4 _)) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q41 q42 q22 _ q39 q43 :); (Tropic.Mag.finish _ _ q44 :) :);
     have q46 := (Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q40 q45) :); have q53 := (fun (q51 : Tropic.Good q4 true true q6) => have q52 := (Iff.mpr (@RTrop.le L
     (clip t C X) x) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q5 (Scale.R.val x)) q51) :); (q1 q52 :) :); have q55 := (fun (q2 : ¬Tropic.Promo q4 true q6 (Scale.R.val (X / t.unit) - Scale.R.val x)) => have q50 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Lin.ofGood _ _ true q6 false _ _ q47 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q49 q2) :); (Tropic.Lin.finish q4
     ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (X / t.unit) - Scale.R.val x) fun h => q7) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.R.val x)) (Tropic.fork q4 5 (Tropic.fork q4 4
     (fun h => q5) fun h => q5 - Scale.R.val (X / t.unit)) (Tropic.fork q4 6 (fun h => Scale.R.val X / q8) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (max (q5 - Scale.R.val (X / t.unit)) 0) (q5 - Scale.R.val (X / t.unit))) fun h => max
     (q5 - Scale.R.val (X / t.unit)) 0))) }) true q6 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q4 _ 2 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
     (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q50) 0 (@Tropic.checked q4 _ _ 17 rfl rfl) q53 :) :);
     have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :); have q58 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.weak q4 _ _ q21 q6 _ q9 _ _ q49 q56 q20 (@Tropic.Mag.twoMark q4 _)) :);
     have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q41 q57 (Tropic.Step.cmp_link _ q21 _ _ q56 q20) _ q58 q59 :); (Tropic.Mag.finish _ _ q60 :)
   exact Classical.byContradiction q61)

theorem clip_span (h : 0 ≤ X) (k : t.clip C X < C) : t.Span X (t.clip C X) := by
  unfold Span
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (X / t.unit)
   let q3 := Scale.R.val (clip t C X)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := Tropic.Op.sub q6 q3 (Scale.R.val C)
   let q9 := min (Scale.R.val C) q2 - q3
   have q10 := Tropic.Op.subRow q6 (Scale.R.val C) (min (Scale.R.val C) q2)
   let q11 := Tropic.Step.one q6
   let q12 := q2 - q3
   let q13 := Scale.R.val t.unit
   let q14 := Tropic.Op.sub q6 (Scale.R.val C) q3
   let q15 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q11) (Tropic.fork q6 2 (fun h => q8) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 (Scale.R.val C) (min
                                      (Scale.R.val C) q2)) fun h => min (Scale.R.val C) q2))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Scale.R.val C) (Tropic.fork q6 6 (fun h => q3) fun h => q12)) (Tropic.fork q6 8 (fun h =>
     Scale.R.val X / q13) (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 (Scale.R.val X / q13) (min (Scale.R.val C) q2)) fun h => q14))) }
   have q16 := Tropic.spot_intro q6 q15 3 (Tropic.Op.sub q6 (Scale.R.val C) (min (Scale.R.val C) q2)) 13 rfl rfl
   have q17 := Tropic.spot_intro q6 q15 4 (min (Scale.R.val C) q2) 13 rfl rfl
   have q18 := Tropic.spot_intro q6 q15 5 (Scale.R.val C) 13 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q15 6 q3 13 rfl rfl) _ _ q17 (Tropic.Op.subRow q6 (min (Scale.R.val C) q2) q3)
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 2 q8 13 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q6 q15 6 q3 13 rfl rfl) (Tropic.Op.subRow q6 q3 (Scale.R.val C))
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q10) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q12 _ (Tropic.spot_intro q6 q15 7 q12 13 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 6 q3 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 8 _ 13 rfl rfl)
     (@Tropic.Op.subRow q6 _ q3))) _ (@Tropic.Lin.rzPlus q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 9 _ 13 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro q6 q15 8 _ 13 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ q19)
   have q28 := Tropic.Step.inv_good q6 q13 (Tropic.Op.inv q6 q13) rfl true true
   have q29 := Tropic.Step.inv_good q6 q13 (Tropic.Op.inv q6 q13) rfl false false
   have q32 := fun (q27 : Tropic.Good q6 false false q13) => have q30 := (Iff.mp q28 (Tropic.Step.of_zero _ _ true (Iff.mpr q29 q27)) :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q13) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q30 :)
   have q33 := Tropic.Step.cmp_link q6 (Scale.v G) q13 q11 (@Scale.R.mod G t.unit) q32
   have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q14 _ (Tropic.spot_intro q6 q15 10 q14 13 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 6 q3 13 rfl rfl) _ _ q18 (@Tropic.Op.subRow q6 _ q3))) _
     (@Tropic.Lin.rzNeg q6 q15 _ q20)
   have q54 := fun (q52 : Tropic.Good q6 true true q14) => Iff.mp (Tropic.Op.ltNot q6 q3 (Scale.R.val C)) (Iff.mp (@RTrop.lt L (clip t C X) C) k) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3) q52)
   have q56 := fun (q48 : ¬Tropic.Promo q6 false q14 q8) => have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 q8 13 rfl rfl) q48 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q49)
     (Tropic.Pack.spot (Nat.pow 13 2)) q50 :); (Tropic.Lin.finish q6 q15 true q14 true (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.spot_intro q6 q15 10 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))))) (Tropic.Pack.spot (Nat.pow 13 2))) q51 0
                                                  (@Tropic.checked q6 q15 _ 13 rfl rfl) q54 :)
   have q57 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q56)
   have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
   have q64 := fun (q61 : Tropic.Good q6 false false q14) => have q62 := (@Iff.mpr _ (Tropic.Good q6 true true q14) (Tropic.Op.leSub q6 (Scale.R.val C) q3) (Tropic.Step.of_zero _ _ true q61) :);
     (Iff.mp (Tropic.Op.ltNot q6 q3 (Scale.R.val C)) (Iff.mp (@RTrop.lt L (clip t C X) C) k) q62 :)
   have q69 := fun (q67 : q3 = Scale.R.val C) => Tropic.Step.cmp_link _ q7 _ _ q60 q64 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 _) q67)
   have q70 := Tropic.Op.impApp _ _ (@Scale.R.gap L (clip t C X) C) (Iff.mpr (Iff.refl (¬q3 = Scale.R.val C)) q69)
   have q72 := fun (q66 : ¬Tropic.Cmp q6 (Scale.v L) q11 q8) => @Iff.mp _ (¬¬Grow (Scale.v L) 1 (q3 - Scale.R.val C)) (@Iff.refl _) q70 (@Iff.mpr _ _ (@Iff.refl _) q66)
   have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q8 13 rfl rfl) (Classical.byContradiction q72) q33 (Tropic.Mag.rootMark q6 (Scale.v L))
   have q75 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v L) q11 q9) (@Iff.refl _) (@clip_approx _ L t C _ h)
   have q76 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q78 := fun (q1 : ¬AlmostEq (Scale.v L) q2 q3) => have q26 := (fun (q25 : ¬Tropic.Cmp q6 (Scale.v L) q11 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q26) q33 :); have q36 := (fun (q24 : Tropic.Cmp q6 q7 q12 q9) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q11 13 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@clip_approx G L t C X h)) (Tropic.Step.cmp_link _ _ _ _ q24 q34) _ (@Tropic.Mag.plus q6 q15 _ _ (@Tropic.Mag.weak q6 q15 _ _ q11 _ (Tropic.spot_intro q6 q15 1 q11 13 rfl rfl) q12 _
     (Tropic.spot_intro q6 q15 7 q12 13 rfl rfl) (Classical.byContradiction q26) q33 (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q15 _ q7 q12 _ (Tropic.spot_intro q6 q15 7 q12 13 rfl rfl) q9 _
     (Tropic.spot_intro q6 q15 0 q9 13 rfl rfl) q24 q34 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q15 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :); have q37 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q6 q15 0 q9 13 rfl rfl) q36 :); have q43 := (fun (q22 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 (Scale.R.val C) (min (Scale.R.val C) q2))) => have q38 := (Tropic.Op.minComp q6 (Scale.R.val C)
     (Scale.R.val X / q13) q22 :); have q39 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (@Tropic.spot_intro q6 q15 9 _ 13 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))) q39
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q37 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q23) _ q40 :); (Tropic.Lin.finish q6 q15 false q12 true (Tropic.Pack.spot (Nat.pow 13 7))
     (Tropic.spot_intro q6 q15 7 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 0))))) q41 0 (@Tropic.checked q6 q15 _ 13 rfl rfl) q34 :) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q59 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 q9) =>
     have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 0 q9 13 rfl rfl) q4 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q16 q44)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q21) _ q46 :); (Tropic.Lin.finish q6 q15 true q8 false (Tropic.Pack.spot (Nat.pow 13 2))
     (@Tropic.spot_intro q6 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 0))))) q47 0 (@Tropic.checked q6 q15 _ 13 rfl rfl) q57 :) :); have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) (Tropic.Step.cmp_link _ q7 _ _ q60 q64) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q9 13 rfl rfl) (Classical.byContradiction q59) (Tropic.Step.cmp_link _ q7 _ _ q60 q64) (Tropic.Mag.twoMark q6 (Scale.v L)) :);
     have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q11 13 rfl rfl) q75 q65 _ (Tropic.Mag.plus _ _ _ _ q73 _ q74) q76 :); (Tropic.Mag.finish _ _ q77 :)
   exact Classical.byContradiction q78)

private theorem pair {r s : Read} {S : Site} {x : L.R}
    (hr : Safe S L r) (hs : Safe S L s)
    (h : max (master.eval r) (master.eval s) =ₐ[L.v] x.val) :
    Offers S (either (Oracle.single r) (Oracle.single s)) x := by
  constructor
  · simp [mem_either,hr,hs]
  · simp only [mem_either,Oracle.mem_single]
    rintro _ (rfl|rfl) <;> (first
                            | (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               let q5 := master.eval qi1 - Scale.R.val x
                               let q6 := max q5 0
                               let q7 := Tropic.Step.zero q4
                               let q8 := Tropic.Op.sub q4 q6 q7
                               have q9 := Tropic.Op.subRow q4 (master.eval qi1) (Scale.R.val x)
                               let q10 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => max (master.eval qi1) (master.eval s) - Scale.R.val x) fun h => Tropic.Step.one q4)
                                                                  (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => q8) fun h => q5))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Scale.R.val x) (Tropic.fork q4 6 (fun h =>
                                 master.eval qi1) fun h => Tropic.Op.sub q4 q6 q5)) (Tropic.fork q4 8 (fun h => q7) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (master.eval qi1) (master.eval s)) (master.eval qi1)) fun h => max
                                 (master.eval qi1) (master.eval s)))) }
                               have q11 := Tropic.spot_intro q4 q10 5 (Scale.R.val x) 21 rfl rfl
                               have q12 := Tropic.spot_intro q4 q10 6 (master.eval qi1) 21 rfl rfl
                               have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 4 q5 21 rfl rfl) _ _ q11 _ _ q12 q9
                               have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q10 7 _ 21 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 21 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
                               have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                               have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 9 _ 21 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q4 q10 10 _ 21 rfl rfl)
                                 (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 0 _ 21 rfl rfl) _ _ q11 _ _ (@Tropic.spot_intro q4 q10 10 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                               have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q8 _ (@Tropic.spot_intro q4 q10 3 q8 21 rfl rfl) q7 _ (@Tropic.spot_intro q4 q10 8 q7 21 rfl rfl) q6 _
                                 (Tropic.spot_intro q4 q10 2 q6 21 rfl rfl) (@Tropic.Op.subRow q4 q6 q7))) _ q16
                               have q18 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
                               have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                               have q20 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q10 8 q7 21 rfl rfl) q19
                               have q21 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.spot (Nat.pow 21 8)) q20
                               let q24 := Tropic.Step.two q4
                               have q25 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q8 _ (@Tropic.spot_intro q4 q10 3 q8 21 rfl rfl) q7 _ (Tropic.spot_intro q4 q10 8 q7 21 rfl rfl) q6 _
                                 (Tropic.spot_intro q4 q10 2 q6 21 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)))
                               have q26 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q10 8 q7 21 rfl rfl) rfl
                               have q38 := Tropic.Op.maxX q4 (master.eval qi1) (master.eval s)
                               have q39 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q10 9 _ 21 rfl rfl) q38
                               have q51 := Tropic.spot_intro q4 q10 1 (Tropic.Step.one q4) 21 rfl rfl
                               have q54 := Tropic.spot_intro q4 q10 0 (max (master.eval qi1) (master.eval s) - Scale.R.val x) 21 rfl rfl
                               have q55 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) (max (master.eval qi1) (master.eval s) - Scale.R.val x)) (@Iff.refl _) h
                               have q56 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
                               have q58 := fun (q1 : ¬AlmostLE (Scale.v L) (master.eval qi1) (Scale.R.val x)) => have q30 := (fun (q29 : ¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :);
                                 have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) h)) :); have q33 := (fun (q23 : ¬Tropic.Cmp q4 q24 q6 q8) =>
                                 have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q10 3 q8 21 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 8)) q26 (Tropic.Pack.spot
                                 (Nat.pow 21 3)) q27 :); (Tropic.Lin.finish q4 q10 false q6 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q4 q10 2 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
                                 (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q4 q10 _ 21 rfl rfl) q31 :) :); have q35 := (fun (q22 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) =>
                                 Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 (Tropic.Op.maxComp q4 q5 q7 q22) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :);
                                 have q37 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q4 q10 7 _ 21 rfl rfl) q36 :); have q46 := (fun (q43 : Tropic.Good q4 true true q8) => have q44 := (Tropic.Step.sign_zero _ q8
                                 (Tropic.Op.maxY q4 q5 q7) q43 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 q44 :) :); have q48 := (fun (q2 : ¬Tropic.Promo q4 true q8 (max (master.eval qi1)
                                 (master.eval s) - Scale.R.val x)) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q10 0 _ 21 rfl rfl) q2 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                 (Nat.pow 21 9)) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q37 _ q41 :);
                                 (Tropic.Lin.finish q4 q10 true q8 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q4 _ 3 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
                                 (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))))) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q42) 0 (@Tropic.checked q4 q10 _ 21 rfl rfl) q46 :) :);
                                 have q49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 :);
                                 have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ (Tropic.spot_intro q4 q10 2 q6 21 rfl rfl) (Classical.byContradiction q30) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) h)) (Tropic.Mag.rootMark q4
                                 (Scale.v L)) :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q4 q10 _ _ (@Tropic.Mag.weak q4 q10 _ q24 q6 _ (Tropic.spot_intro q4 q10 2 q6 21 rfl rfl) q8 _
                                 (Tropic.spot_intro q4 q10 3 q8 21 rfl rfl) (Classical.byContradiction q33) q31 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q10 _ q24 q8 _ (Tropic.spot_intro q4 q10 3 q8 21 rfl rfl) _ _
                                 (@Tropic.spot_intro q4 q10 0 _ 21 rfl rfl) q49 q50 (@Tropic.Mag.twoMark q4 _))) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q51 q55 (Tropic.Step.cmp_link _ q24 _ _ q49 q50) _ q53 q56 :);
                                 (Tropic.Mag.finish _ _ q57 :)
                               exact Classical.byContradiction q58)
                            | (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               let q5 := master.eval qi1 - Scale.R.val x
                               let q6 := max q5 0
                               let q7 := Tropic.Step.zero q4
                               let q8 := Tropic.Op.sub q4 q6 q7
                               have q9 := Tropic.Op.subRow q4 (master.eval qi1) (Scale.R.val x)
                               let q10 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => max (master.eval r) (master.eval qi1) - Scale.R.val x) fun h => Tropic.Step.one q4)
                                                                  (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => q8) fun h => q5))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Scale.R.val x) (Tropic.fork q4 6 (fun h =>
                                 master.eval qi1) fun h => Tropic.Op.sub q4 q6 q5)) (Tropic.fork q4 8 (fun h => q7) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (master.eval r) (master.eval qi1)) (master.eval qi1)) fun h => max
                                 (master.eval r) (master.eval qi1)))) }
                               have q11 := Tropic.spot_intro q4 q10 5 (Scale.R.val x) 21 rfl rfl
                               have q12 := Tropic.spot_intro q4 q10 6 (master.eval qi1) 21 rfl rfl
                               have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 4 q5 21 rfl rfl) _ _ q11 _ _ q12 q9
                               have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q10 7 _ 21 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q6 21 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
                               have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                               have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 9 _ 21 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q4 q10 10 _ 21 rfl rfl)
                                 (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 0 _ 21 rfl rfl) _ _ q11 _ _ (@Tropic.spot_intro q4 q10 10 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                               have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q8 _ (@Tropic.spot_intro q4 q10 3 q8 21 rfl rfl) q7 _ (@Tropic.spot_intro q4 q10 8 q7 21 rfl rfl) q6 _
                                 (Tropic.spot_intro q4 q10 2 q6 21 rfl rfl) (@Tropic.Op.subRow q4 q6 q7))) _ q16
                               have q18 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
                               have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                               have q20 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q10 8 q7 21 rfl rfl) q19
                               have q21 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.spot (Nat.pow 21 8)) q20
                               let q24 := Tropic.Step.two q4
                               have q25 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q8 _ (@Tropic.spot_intro q4 q10 3 q8 21 rfl rfl) q7 _ (Tropic.spot_intro q4 q10 8 q7 21 rfl rfl) q6 _
                                 (Tropic.spot_intro q4 q10 2 q6 21 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)))
                               have q26 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q10 8 q7 21 rfl rfl) rfl
                               have q38 := Tropic.Op.maxY q4 (master.eval r) (master.eval qi1)
                               have q39 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q10 9 _ 21 rfl rfl) q38
                               have q51 := Tropic.spot_intro q4 q10 1 (Tropic.Step.one q4) 21 rfl rfl
                               have q54 := Tropic.spot_intro q4 q10 0 (max (master.eval r) (master.eval qi1) - Scale.R.val x) 21 rfl rfl
                               have q55 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) (max (master.eval r) (master.eval qi1) - Scale.R.val x)) (@Iff.refl _) h
                               have q56 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
                               have q58 := fun (q1 : ¬AlmostLE (Scale.v L) (master.eval qi1) (Scale.R.val x)) => have q30 := (fun (q29 : ¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :);
                                 have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) h)) :); have q33 := (fun (q23 : ¬Tropic.Cmp q4 q24 q6 q8) =>
                                 have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q10 3 q8 21 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 8)) q26 (Tropic.Pack.spot
                                 (Nat.pow 21 3)) q27 :); (Tropic.Lin.finish q4 q10 false q6 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q4 q10 2 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
                                 (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q4 q10 _ 21 rfl rfl) q31 :) :); have q35 := (fun (q22 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) =>
                                 Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 (Tropic.Op.maxComp q4 q5 q7 q22) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :);
                                 have q37 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q4 q10 7 _ 21 rfl rfl) q36 :); have q46 := (fun (q43 : Tropic.Good q4 true true q8) => have q44 := (Tropic.Step.sign_zero _ q8
                                 (Tropic.Op.maxY q4 q5 q7) q43 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 q44 :) :); have q48 := (fun (q2 : ¬Tropic.Promo q4 true q8 (max (master.eval r)
                                 (master.eval qi1) - Scale.R.val x)) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q10 0 _ 21 rfl rfl) q2 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                 (Nat.pow 21 9)) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q37 _ q41 :);
                                 (Tropic.Lin.finish q4 q10 true q8 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q4 _ 3 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
                                 (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))))) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q42) 0 (@Tropic.checked q4 q10 _ 21 rfl rfl) q46 :) :);
                                 have q49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 :);
                                 have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ (Tropic.spot_intro q4 q10 2 q6 21 rfl rfl) (Classical.byContradiction q30) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) h)) (Tropic.Mag.rootMark q4
                                 (Scale.v L)) :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q4 q10 _ _ (@Tropic.Mag.weak q4 q10 _ q24 q6 _ (Tropic.spot_intro q4 q10 2 q6 21 rfl rfl) q8 _
                                 (Tropic.spot_intro q4 q10 3 q8 21 rfl rfl) (Classical.byContradiction q33) q31 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q10 _ q24 q8 _ (Tropic.spot_intro q4 q10 3 q8 21 rfl rfl) _ _
                                 (@Tropic.spot_intro q4 q10 0 _ 21 rfl rfl) q49 q50 (@Tropic.Mag.twoMark q4 _))) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q51 q55 (Tropic.Step.cmp_link _ q24 _ _ q49 q50) _ q53 q56 :);
                                 (Tropic.Mag.finish _ _ q57 :)
                               exact Classical.byContradiction q58))
  · rcases le_total (master.eval r) (master.eval s) with k|k
    · exact ⟨s,by simp [mem_either],by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := master.eval s
                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                        let q6 := Tropic.Step.two q5
                                        let q7 := q2 - Scale.R.val x
                                        let q8 := max (master.eval r) q2
                                        let q9 := Tropic.Op.sub q5 q8 q2
                                        let q10 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8 - Scale.R.val x) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q7)
                                                                           (Tropic.fork q5 3 (fun h => Scale.R.val x) fun h => q2))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q9) fun h => q8) (Tropic.fork q5 7 (fun h =>
                                          Tropic.Op.sub q5 q8 (master.eval r)) (Tropic.fork q5 8 (fun h => master.eval r) fun h => Tropic.Op.sub q5 (master.eval r) q2))) }
                                        have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 5 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 4 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 6 q8 13 rfl rfl) (Tropic.Op.subRow q5 q8 q2)
                                        have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 3 _ 13 rfl rfl) q8 _
                                          (Tropic.spot_intro q5 q10 6 q8 13 rfl rfl) (@Tropic.Op.subRow q5 q8 _))
                                        have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ q7 _ (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 4 q2 13 rfl rfl)
                                          (@Tropic.Op.subRow q5 q2 _)) _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
                                        have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 8 _ 13 rfl rfl) q8 _
                                          (Tropic.spot_intro q5 q10 6 q8 13 rfl rfl) (@Tropic.Op.subRow q5 q8 _)) _ (@Tropic.Lin.rzPlus q5 q10 _ (@Tropic.Lin.rzNeg q5 q10 _ q11) _ (@Tropic.Lin.radd q5 q10 _ _
                                          (@Tropic.spot_intro q5 q10 9 _ 13 rfl rfl) q2 _ (Tropic.spot_intro q5 q10 4 q2 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 8 _ 13 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                        have q25 := Tropic.spot_intro q5 q10 9 (Tropic.Op.sub q5 (master.eval r) q2) 13 rfl rfl
                                        have q26 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (master.eval r) q2)) (Tropic.Op.leSub q5 (master.eval r) q2) k
                                        have q33 := fun (q18 : ¬Tropic.Good q5 false false q9) => have q22 := (fun (q20 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q8 (master.eval r))) => q18 (Tropic.Op.maxComp q5
                                          (master.eval r) q2 q20) :); have q23 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q22) :); have q24 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                                          (@Tropic.spot_intro q5 q10 7 _ 13 rfl rfl) q23 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))
                                          (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q25 q26) :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q19) _ q27 :); have q31 := (fun (q29 : Tropic.Good q5 true true q9) =>
                                          have q30 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q5 (master.eval r) q2) q29 :); (q18 q30 :) :);
                                          (Tropic.Lin.finish q5 q10 true q9 true (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q5 q10 5 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9))
                                             (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 13 9))))) q28 0 (@Tropic.checked q5 q10 _ 13 rfl rfl) q31 :)
                                        have q43 := Tropic.spot_intro q5 q10 1 (Tropic.Step.one q5) 13 rfl rfl
                                        have q46 := Tropic.spot_intro q5 q10 0 (q8 - Scale.R.val x) 13 rfl rfl
                                        have q47 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v L) (Tropic.Step.one q5) (q8 - Scale.R.val x)) (@Iff.refl _) h
                                        have q48 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 13 2)))))) 13 rfl rfl
                                        have q50 := fun (q1 : ¬AlmostEq (Scale.v L) q2 (Scale.R.val x)) => have q16 := (fun (q15 : ¬Tropic.Cmp q5 (Scale.v L) (Tropic.Step.one q5) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :);
                                          have q17 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) h)) :); have q35 := (fun (q14 : Tropic.Cmp q5 q6 q7 q9) =>
                                          Tropic.Step.cmp_link _ _ _ _ q14 q17 (Classical.byContradiction q33) :); have q36 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q10 5 q9 13 rfl rfl) q35 :); have q41 := (fun
                                          (q3 : ¬Tropic.Cmp q5 q6 q7 (q8 - Scale.R.val x)) => have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q5 q10 0 _ 13 rfl rfl) q3 :); have q38 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q36 (Tropic.Pack.spot (Nat.pow 13 0)) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q13) _ q38 :);
                                          (Tropic.Lin.finish q5 q10 false q7 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                          (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot
                                          (Nat.pow 13 0)))) q39 0 (@Tropic.checked q5 q10 _ 13 rfl rfl) q17 :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q17 :);
                                          have q44 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q10 2 q7 13 rfl rfl) (Classical.byContradiction q16) (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) h))
                                          (Tropic.Mag.rootMark q5 (Scale.v L)) :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.weak q5 q10 _ q6 q7 _ (Tropic.spot_intro q5 q10 2 q7 13 rfl rfl) _ _
                                          (@Tropic.spot_intro q5 q10 0 _ 13 rfl rfl) (Classical.byContradiction q41) q17 (@Tropic.Mag.twoMark q5 _)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q43 q47 q42 _ q45 q48 :);
                                          (Tropic.Mag.finish _ _ q49 :)
                                        exact Classical.byContradiction q50)⟩
    · exact ⟨r,by simp [mem_either],by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := master.eval r
                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                        let q5 := max q2 (master.eval s)
                                        let q6 := Tropic.Op.sub q4 q5 q2
                                        let q7 := q2 - Scale.R.val x
                                        let q8 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h =>
                                                                          Tropic.Op.sub q4 q5 (master.eval s)) fun h => master.eval s))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (master.eval s) q2) fun h => q7)
                                          (Tropic.fork q4 7 (fun h => Scale.R.val x) (Tropic.fork q4 8 (fun h => q5 - Scale.R.val x) fun h => Tropic.Step.one q4))) }
                                        have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q5 13 rfl rfl) (Tropic.Op.subRow q4 q5 q2)
                                        have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 4 _ 13 rfl rfl) q5 _ (Tropic.spot_intro q4 q8 2 q5 13 rfl rfl)
                                          (@Tropic.Op.subRow q4 q5 _)) _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 5 _ 13 rfl rfl) q2 _ (Tropic.spot_intro q4 q8 1 q2 13 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 4 _ 13 rfl rfl)
                                          (@Tropic.Op.subRow q4 _ q2))
                                        have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                                        have q13 := Tropic.spot_intro q4 q8 7 (Scale.R.val x) 13 rfl rfl
                                        have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 6 q7 13 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q4 q8 1 q2 13 rfl rfl) (Tropic.Op.subRow q4 q2 (Scale.R.val x))
                                        have q15 := Tropic.Lin.rzPlus _ _ _ q9 _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 8 _ 13 rfl rfl) _ _ q13 q5 _ (Tropic.spot_intro q4 q8 2 q5 13 rfl rfl)
                                          (@Tropic.Op.subRow q4 q5 _)))
                                        have q16 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                                        have q19 := Tropic.spot_intro q4 q8 9 (Tropic.Step.one q4) 13 rfl rfl
                                        have q33 := Tropic.spot_intro q4 q8 5 (Tropic.Op.sub q4 (master.eval s) q2) 13 rfl rfl
                                        have q34 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (master.eval s) q2)) (Tropic.Op.leSub q4 (master.eval s) q2) k
                                        have q44 := fun (q1 : ¬AlmostEq (Scale.v L) q2 (Scale.R.val x)) => have q21 := (fun (q20 : ¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                                          have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) h)) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _
                                          (Tropic.spot_intro q4 q8 6 q7 13 rfl rfl) (Classical.byContradiction q21) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) h)) (Tropic.Mag.rootMark q4 (Scale.v L)) :); have q26 := (fun
                                          (q18 : Tropic.Cmp q4 (Tropic.Step.two q4) q7 (q5 - Scale.R.val x)) => have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 q8 _ _ q7 _ (Tropic.spot_intro q4 q8 6 q7 13 rfl rfl) _ _
                                          (@Tropic.spot_intro q4 q8 8 _ 13 rfl rfl) q18 q22 (@Tropic.Mag.twoMark q4 _)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q8 8 _ 13 rfl rfl) _ _ q19 (@Iff.mp _ _
                                          (@Iff.refl _) h) (Tropic.Step.cmp_link _ _ _ _ q18 q22) _ q24 (@Tropic.checked q4 q8 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q25 :) :); have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                          (@Tropic.spot_intro q4 q8 8 _ 13 rfl rfl) q26 :); have q30 := (fun (q12 : Tropic.Good q4 false false q6) => have q17 := (Tropic.Lin.ofGood _ _ false q7 true _ _
                                          (Tropic.spot_intro q4 q8 0 q6 13 rfl rfl) q12 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q17 (Tropic.Pack.spot (Nat.pow 13 8)) q27 :);
                                          (Tropic.Lin.finish q4 q8 false q7 false (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q4 q8 6 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8))
                                          (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 8))))
                                          (Tropic.Lin.plus _ _ _ _ _ q16 _ q28) 0 (@Tropic.checked q4 q8 _ 13 rfl rfl) q22 :) :); have q31 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q4 q2 (master.eval s) q30) :);
                                          have q32 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q4 q8 3 _ 13 rfl rfl) q31 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q32
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q33 q34) :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q11) _ q35 :);
                                          have q42 := (fun (q37 : Tropic.Good q4 true true q6) => have q38 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q4 q2 (master.eval s)) q37 :); have q39 := (Tropic.Lin.ofGood _ _ false q7 true _ _
                                          (Tropic.spot_intro q4 q8 0 q6 13 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q39 (Tropic.Pack.spot (Nat.pow 13 8)) q27 :);
                                          (Tropic.Lin.finish q4 q8 false q7 false (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q4 q8 6 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8))
                                          (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 8))))
                                          (Tropic.Lin.plus _ _ _ _ _ q16 _ q40) 0 (@Tropic.checked q4 q8 _ 13 rfl rfl) q22 :) :);
                                          (Tropic.Lin.finish q4 q8 true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                             (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 13 5))))) q36 0 (@Tropic.checked q4 q8 _ 13 rfl rfl) q42 :)
                                        exact Classical.byContradiction q44)⟩

theorem penalty_clip (low : Low L) (thin : Thin G.v)
    {I : NSA.Obj} {F : I → G.R} {c : I → L.R}
    (read : Readout F (fun _ x => 0 ≤ x)) (nn : ∀ i, 0 ≤ F i) (g : Global c) :
    Penalty (fun i => t.clip (c i) (F i)) := by
  obtain ⟨r,hr,S⟩ := read
  obtain ⟨b,hb⟩ := g
  refine Reward.of_menus (hm := by (set_option backward.isDefEq.respectTransparency false in
                         let q5 := GermKit.U.standard Type
                         let q6 := fixed ℝ
                         let q14 := Scale.R.val t.unit
                         have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                           (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :);
                           have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q97 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → ℝ) (q11 : Rep q9.stage b q10) =>
                           have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                           have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type World) :); have q17 := (Transfer.Prog.models_push _
                           (fun ρ => Type) q5 _ q6 _ (fun i => ℝ) q16 (@Transfer.tr_std q9.stage Type ℝ) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                           Type) q5 _ Read _ (fun i => World → ℝ) q15 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q95 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q9.stage q14 q12) =>
                           have q94 := (fun (q21 : Reidx q9.stage) (q22 : (i : ShelfModel.Sample) → q2 (q9.run (q21.run i)) → World → ℝ) (q23 : Rep q21.stage r q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                           (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q9.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q9) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                           Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage Type World) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => ℝ) q25
                           (@Transfer.tr_std q21.stage Type ℝ) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _ (fun i => World → ℝ)
                           (@Transfer.Prog.models_empty q21.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q28 (@Transfer.tr_std q21.stage Type Prop) :);
                           have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Menu _ (fun i => (World → ℝ) → Prop) q24 q30 :);
                           have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q88 := (fun (q33 : NSA.Obj.El (Arr I Menu)) (q34 : Reidx q21.stage) (q35 : (i : ShelfModel.Sample) → q2 (q9.run (q21.run
                           (q34.run i))) → (World → ℝ) → Prop) (q36 : Rep q34.stage q33 q35) => have q86 : (∀ (q37 : NSA.Obj.El I) (q38 : Reidx q34.stage) (q39 : (i : ShelfModel.Sample) → q2 (q9.run (q21.run (q34.run
                                                                                                  (q38.run i))))), Rep q38.stage (α := fun (i : ShelfModel.Sample) => q2 (q9.run (q21.run (q34.run
                                                                                                  (q38.run i))))) q37 q39 → Transfer.Tr q38.stage (either (single (iconst Worlds (-ieval b q37))) (single
                                                                                                  (-(q14⁻¹ • ieval r q37))) = ieval q33 q37) fun (i : ShelfModel.Sample) => Eq (α := (World → ℝ) → Prop) (fun (r : World → ℝ) => (Sigma.mk
                                                                                                  (β := fun (ρ : (_ : Unit) × ((World → ℝ) → Prop)) => (World → ℝ) → Prop) (Sigma.mk (β := fun (ρ : Unit) => (World → ℝ) → Prop) () fun
                                                                                                  (x : World → ℝ) => x = fun (x : World) => -q10 (q21.run (q34.run (q38.run i))) (q39 i)) fun (x : World → ℝ) => x = -((q12 (q21.run (q34.run
                                                                                                  (q38.run i))))⁻¹ • q22 (q34.run (q38.run i)) (q39 i)) : (_ : (_ : Unit) × ((World → ℝ) → Prop)) × ((World → ℝ) → Prop)).1.2 r ∨ (Sigma.mk
                                                                                                  (β := fun (ρ : (_ : Unit) × ((World → ℝ) → Prop)) => (World → ℝ) → Prop) (Sigma.mk (β := fun (ρ : Unit) => (World → ℝ) → Prop) () fun
                                                                                                  (x : World → ℝ) => x = fun (x : World) => -q10 (q21.run (q34.run (q38.run i))) (q39 i)) fun (x : World → ℝ) => x = -((q12 (q21.run (q34.run
                                                                                                  (q38.run i))))⁻¹ • q22 (q34.run (q38.run i)) (q39 i)) : (_ : (_ : Unit) × ((World → ℝ) → Prop)) × ((World → ℝ) → Prop)).2 r) ((Sigma.mk
                                                                                                  (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) =>
                                                                                                  Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst
                                                                                                  (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) =>
                                                                                                  Type)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun
                                                                                                  (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd
                                                                                                  (β := fun (ρ : (_ : Unit) × Type u_1) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_1) => Type) (Sigma.mk (β := fun (ρ : Unit) =>
                                                                                                  Type u_1) () (q2 (q9.run (q21.run (q34.run (q38.run i)))))) ((World → ℝ) → Prop)) (q35 (q38.run i)))
                                                                                                  (q39 i) : (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) =>
                                                                                                  Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst
                                                                                                  (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) =>
                                                                                                  Type)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1)).1.2 (Sigma.mk (β := fun
                                                                                                  (ρ : (ρ : (_ : (_ : Unit) × Type u_1) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) =>
                                                                                                  Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst
                                                                                                  (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd (β := fun (ρ : (_ : Unit) × Type u_1) =>
                                                                                                  Type)).fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1)) (Sigma.mk (β := fun
                                                                                                  (ρ : (_ : (_ : Unit) × Type u_1) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type u_1) => Type).snd (β := fun (ρ : Unit) => Type u_1) → ρ.snd
                                                                                                  (β := fun (ρ : (_ : Unit) × Type u_1) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type u_1) => Type) (Sigma.mk (β := fun (ρ : Unit) =>
                                                                                                  Type u_1) () (q2 (q9.run (q21.run (q34.run (q38.run i)))))) ((World → ℝ) → Prop)) (q35 (q38.run i))) (q39 i)).2)) := (fun (q37 : NSA.Obj.El I)
                           (q38 : Reidx q34.stage) (q39 : (i : ShelfModel.Sample) → q2 (q9.run (q21.run (q34.run (q38.run i))))) (q40 : Rep q38.stage q37 q39) => let q41 := (iconst Worlds (-ieval b q37) :); let q42 := (single q41 :);
                           let q43 := (q14⁻¹ • ieval r q37 :); let q44 := (-q43 :); let q45 := (single q44 :); have q46 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q21) q34) q38 :); have q47 := (Transfer.Prog.models_push _
                           (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q9.run (q21.run (q34.run (q38.run i))))) (@Transfer.Prog.models_empty q38.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                           Type) q5 _ q6 _ (fun i => ℝ) q47 (@Transfer.tr_std q38.stage Type ℝ) :); have q49 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q21) q34) q38 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                           (Arr I q6) _ b _ (fun i => q10 (q21.run (q34.run (q38.run i)))) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q37 _ q39 q50 q40 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@ieval._proof_1 I q6 b q37) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (ieval b q37) _ (fun i => q10 (q21.run (q34.run (q38.run i))) (q39 i))
                           (@Transfer.Prog.models_empty q38.stage) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg (ieval b q37)) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                           Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q38.stage) (@Transfer.tr_std q38.stage Type World) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q6 _ (fun i => ℝ) q55
                           (@Transfer.tr_std q38.stage Type ℝ) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q6 _ (-ieval b q37) _ (fun i => -q10 (q21.run (q34.run (q38.run i))) (q39 i)) q56 q54 :);
                           have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 q6 Worlds (-ieval b q37)) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ q41 _ (fun i x => -q10 (q21.run (q34.run
                           (q38.run i))) (q39 i)) (@Transfer.Prog.models_empty q38.stage) q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (single._proof_1 q41) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                           (World → ℝ) → Prop) Menu _ q42 _ (fun i x => x = fun x => -q10 (q21.run (q34.run (q38.run i))) (q39 i)) (@Transfer.Prog.models_empty q38.stage) q60 :);
                           have q62 := (@instNegElArrFixed._proof_1 Worlds ℝ Real.instNeg q43 :); have q63 := (@instSMulHyElArrFixed._proof_1 Worlds ℝ ℝ instSMulOfMul (q14⁻¹) (ieval r q37) :); have q64 := (Rep.reidx (Rep.reidx
                           (Rep.reidx q13 q21) q34) q38 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q14 _ (fun i => q12 (q21.run (q34.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) q64 :);
                           have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q14) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q14⁻¹) _ (fun i => (q12 (q21.run (q34.run
                           (q38.run i))))⁻¹) q55 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _ (fun i => World → ℝ) q47 (@Transfer.Prog.rep_readType _ _ _ _ _ q56) :); have q69 := (Transfer.Prog.models_push _
                           (fun ρ => ρ.1.2 → ρ.2) (Arr I Read) _ r _ (fun i => q22 (q34.run (q38.run i))) q68 (Rep.reidx (@Rep.reidx _ _ _ r q22 q23 q34) q38) :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
                           ρ.1.1.2) I _ q37 _ q39 q69 q40 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Read r q37) _ q70 :); have q72 := (@Transfer.Prog.models_push q38.stage ((_ : (_ : PUnit.{1}) × Type) × ℝ)
                           (fun ρ => ρ.1.2 → ℝ) (Arr Worlds q6) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty Worlds) q14⁻¹) (ieval r q37) (fun i =>
                           ⟨⟨PUnit.unit, World⟩, (q12 (q21.run (q34.run (q38.run i))))⁻¹⟩) (fun i => q22 (q34.run (q38.run i)) (q39 i)) q67 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) (Arr Worlds q6) _ q43 _
                           (fun i => (q12 (q21.run (q34.run (q38.run i))))⁻¹ • q22 (q34.run (q38.run i)) (q39 i)) q55 (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q72) :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
                           World → ℝ) Read _ q44 _ (fun i => -((q12 (q21.run (q34.run (q38.run i))))⁻¹ • q22 (q34.run (q38.run i)) (q39 i))) (@Transfer.Prog.models_empty q38.stage) (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q73) :);
                           have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (single._proof_1 q44) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ q45 _ (fun i x => x = -((q12 (q21.run (q34.run
                           (q38.run i))))⁻¹ • q22 (q34.run (q38.run i)) (q39 i))) q61 q75 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (either._proof_1 q42 q45) _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
                           Type) q5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q56) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i =>
                           Prop) q78 (@Transfer.tr_std q38.stage Type Prop) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Menu _ (fun i =>
                           (World → ℝ) → Prop) q47 q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Menu) _ q33 _ (fun i => q35 (q38.run i)) q81 (@Rep.reidx _ _ _ q33 q35 q36 q38) :);
                           have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q37 _ q39 q82 q40 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu q33 q37) _ q83 :); (Transfer.tr_eq _ _ (either q42 q45)
                           (ieval q33 q37) _ _ q77 q84 :) :); (Transfer.tr_all _ _ (fun i => either (single (iconst Worlds (-ieval b i))) (single (-(q14⁻¹ • ieval r i))) = ieval q33 i) (fun i i_1 => (fun r => (r = fun x => -q10 (q21.run
                           (q34.run i)) i_1) ∨ r = -((q12 (q21.run (q34.run i)))⁻¹ • q22 (q34.run i) i_1)) = q35 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q21) q34) q86 :) :); have q89 := (@Transfer.tr_ex q21.stage (Arr I Menu)
                           (fun i => q2 (q9.run (q21.run i)) → (World → ℝ) → Prop) (fun g => ∀ (i : NSA.Obj.El I), either (single (iconst Worlds (-ieval b i))) (single (-(q14⁻¹ • ieval r i))) = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run
                           (q21.run i))), (fun r => (r = fun x => -q10 (q21.run i) i_1) ∨ r = -((q12 (q21.run i))⁻¹ • q22 i i_1)) = g i_1) q32 q88 :); have q92 := (fun (q90 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run (q21.run q90)))
                           ((World → ℝ) → Prop) (fun i r => (r = fun x => -q10 (q21.run q90) i) ∨ r = -((q12 (q21.run q90))⁻¹ • q22 q90 i)) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q89 q92) :) :); (Transfer.discharge _ _
                           (Arr I Read) _ _ q20 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℝ) q95 :) :); (Transfer.discharge _ _ (Arr I q6) _ _ q8 q97 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q98 :)
                         exact AutoInt.of_spec (Transfer.doneClose _ _ q100))) ⟨_,S⟩ (fun i => either (Oracle.single (iconst _ (-b i)))
    (Oracle.single (-(t.unit.val⁻¹ • (r i))))) (fun i => ?_)
  apply pair
  · exact ⟨fun _ _ _ => by rw [Observer.eval_const]; exact low.guarded (by (set_option backward.isDefEq.respectTransparency false in
                                                                            let q2 := -ieval b i
                                                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                            let q5 := Tropic.Step.one q4
                                                                            have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) q5 (ieval b i - Scale.R.val (c i))) (@Iff.refl _) (hb i)
                                                                            let q8 := Tropic.Step.two q4
                                                                            have q9 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                                                                 ieval b i - Scale.R.val (c i))) (Tropic.fork q4 3 (fun h => ieval b i) (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4)
                                                                              fun h => Scale.R.val (c i))) }) 1 q2 11 rfl rfl
                                                                            have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                                                                  ieval b i - Scale.R.val (c i))) (Tropic.fork q4 3 (fun h => ieval b i) (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4)
                                                                              fun h => Scale.R.val (c i))) }) 3 (ieval b i) 11 rfl rfl
                                                                            have q11 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                                                                  ieval b i - Scale.R.val (c i))) (Tropic.fork q4 3 (fun h => ieval b i) (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4)
                                                                              fun h => Scale.R.val (c i))) }) 4 (Tropic.Step.zero q4) 11 rfl rfl
                                                                            have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.negRow q4 (ieval b i))
                                                                            have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ q10
                                                                              (@Tropic.Op.subRow q4 _ _))
                                                                            have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                                                                            have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q14) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                              (Tropic.Lin.ofGood _ _ false q2 true _ _ q11 rfl)
                                                                            have q18 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                                                                  ieval b i - Scale.R.val (c i))) (Tropic.fork q4 3 (fun h => ieval b i) (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4)
                                                                              fun h => Scale.R.val (c i))) }) 5 (Scale.R.val (c i)) 11 rfl rfl
                                                                            have q19 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                                                                  ieval b i - Scale.R.val (c i))) (Tropic.fork q4 3 (fun h => ieval b i) (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4)
                                                                              fun h => Scale.R.val (c i))) }) 0 q5 11 rfl rfl
                                                                            have q24 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                                                                  ieval b i - Scale.R.val (c i))) (Tropic.fork q4 3 (fun h => ieval b i) (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4)
                                                                              fun h => Scale.R.val (c i))) }) 2 (ieval b i - Scale.R.val (c i)) 11 rfl rfl
                                                                            have q31 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                                                               ieval b i - Scale.R.val (c i))) (Tropic.fork q4 3 (fun h => ieval b i) (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h =>
                                                                              Scale.R.val (c i))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                                            have q33 := fun (q1 : ¬Scale.Mod L q2) => have q23 := (fun (q16 : Tropic.Cmp q4 q8 q2 (Scale.R.val (c i))) => have q17 := (Tropic.Step.cmp_link _ _ _ _ q16
                                                                              (Tropic.Step.cmp_z q4 (Scale.v L) q2 q5 q1) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ q19 (@Scale.R.mod L (c i)) q17 (Tropic.Mag.rootMark q4
                                                                              (Scale.v L)) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q18 q16 (Tropic.Step.cmp_z q4 (Scale.v L) q2 q5 q1) (Tropic.Mag.twoMark q4 (Scale.v L)) :);
                                                                              have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q5 11 rfl rfl) _ _ q9 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _
                                                                              (Tropic.Mag.plus _ _ _ _ q20 _ q21) (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :) :); have q27 := (fun (q7 : ¬Tropic.Cmp q4 q8 q2
                                                                              (ieval b i - Scale.R.val (c i))) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q18 q23)
                                                                              (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q24 q7) :); (Tropic.Lin.finish q4
                                                                              ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => ieval b i - Scale.R.val (c i))) (Tropic.fork q4 3
                                                                              (fun h => ieval b i) (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => Scale.R.val (c i))) }) false q2 true (Tropic.Pack.spot (Nat.pow 11 1))
                                                                              (@Tropic.spot_intro q4 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q15 _ q25) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v L) q2 q5 q1) :) :);
                                                                              have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z q4 (Scale.v L) q2 q5 q1) :); have q29 := (Tropic.Mag.strong _ _
                                                                              (Scale.v L) _ _ _ q24 _ _ q19 q6 q28 :); have q30 := (Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q9 _ _ q24 (Classical.byContradiction q27)
                                                                              (Tropic.Step.cmp_z q4 (Scale.v L) q2 q5 q1) (Tropic.Mag.twoMark q4 (Scale.v L))) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q9 q1
                                                                              (Tropic.Step.cmp_z _ _ _ _ q6) _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
                                                                            exact Classical.byContradiction q33)),
      fun n => (n low).elim⟩
  · refine ⟨fun _ ω k => ?_,fun n => (n low).elim⟩
    obtain ⟨m,h⟩ := k i
    rw [Observer.eval_neg,Observer.eval_smul,← div_eq_inv_mul]
    have : 0 ≤ G.res (ω.eval (r i))/t.unit := div_nonneg h t.pos.le
    have := t.norm_approx (Scale.res_approx m)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := ω.eval (ieval r i)
     let q3 := Scale.R.val t.unit
     let q4 := -(q2 / q3)
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.two q7
     let q9 := Tropic.Step.cost q7 q4
     let q10 := Tropic.Step.one q7
     let q12 := Tropic.Step.zero q7
     have q13 := Tropic.Step.inv_good q7 q3 (Tropic.Op.inv q7 q3) rfl true true
     have q14 := Tropic.Step.inv_good q7 q3 (Tropic.Op.inv q7 q3) rfl false false
     have q17 := fun (q11 : Tropic.Good q7 false false q3) => have q15 := (Iff.mp q13 (Tropic.Step.of_zero _ _ true (Iff.mpr q14 q11)) :);
       (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 q12 q3) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q15 :)
     have q18 := Tropic.Step.cmp_link q7 (Scale.v G) q3 q10 (@Scale.R.mod G t.unit) q17
     let q21 := max q4 0
     have q22 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v L) precision q10) (Iff.refl (¬Grow (Scale.v L) precision 1)) qi1
     let q23 := q2 / q3 - Scale.R.val (Scale.res G q2 / t.unit)
     let q24 := Tropic.Step.cost q7 q21
     let q25 := Tropic.Op.sub q7 q21 q12
     let q26 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q10) fun h => q4)) (Tropic.fork q7 3 (fun h => q23) (Tropic.fork q7 4 (fun h => ceiling)
                                        fun h => q24))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => precision) (Tropic.fork q7 7 (fun h => q25) fun h => q12)) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q21) fun h => q2 / q3)
       (Tropic.fork q7 11 (fun h => Tropic.Op.sub q7 q21 q4) fun h => Scale.R.val (Scale.res G q2) / q3))) }
     have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q26 1 q10 17 rfl rfl)
     have q28 := Tropic.Mag.ofUnit _ _ (Scale.v L) _ (Tropic.Mag.negUnit _ _ _ q27)
     have q30 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q27)
     have q33 := fun (q31 : Tropic.Good q7 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q31)
     have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q4 _ (@Tropic.spot_intro q7 q26 2 q4 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 10 _ 17 rfl rfl) q12 _
       (@Tropic.spot_intro q7 q26 8 q12 17 rfl rfl) (@Tropic.Op.negRow q7 _))) _ (@Tropic.Lin.radd q7 q26 _ _ (@Tropic.spot_intro q7 q26 11 _ 17 rfl rfl) q4 _ (@Tropic.spot_intro q7 q26 2 q4 17 rfl rfl) q21 _
       (Tropic.spot_intro q7 q26 9 q21 17 rfl rfl) (@Tropic.Op.subRow q7 q21 q4))
     have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q25 _ (Tropic.spot_intro q7 q26 7 q25 17 rfl rfl) q12 _ (@Tropic.spot_intro q7 q26 8 q12 17 rfl rfl) q21 _
       (Tropic.spot_intro q7 q26 9 q21 17 rfl rfl) (@Tropic.Op.subRow q7 q21 q12))) _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q23 _ (Tropic.spot_intro q7 q26 3 q23 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 12 _ 17 rfl rfl) _ _
       (@Tropic.spot_intro q7 q26 10 _ 17 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
     have q38 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q37)
     have q41 := Tropic.Lin.ofZero _ _ false q21 _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q25 _ (Tropic.spot_intro q7 q26 7 q25 17 rfl rfl) q12 _ (@Tropic.spot_intro q7 q26 8 q12 17 rfl rfl) q21 _
       (Tropic.spot_intro q7 q26 9 q21 17 rfl rfl) (@Tropic.Op.subRow q7 q21 q12)))
     have q42 := Tropic.Lin.ofGood _ _ false q21 false _ _ (Tropic.spot_intro q7 q26 8 q12 17 rfl rfl) rfl
     have q54 := Tropic.spot_intro q7 q26 12 (Scale.R.val (Scale.res G q2) / q3) 17 rfl rfl
     have q55 := @Iff.mp _ (Tropic.Good q7 true false (Scale.R.val (Scale.res G q2) / q3)) (@RTrop.le G _ _) qi2
     have q72 := fun (q29 : ¬Tropic.Cmp q7 q8 q24 q10) => have q34 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q26 5 q24 17 rfl rfl) _ _ (Tropic.spot_intro q7 q26 9 q21 17 rfl rfl) (Tropic.Step.cost_ub _ _ q29) q33
       (Tropic.Mag.rootMark q7 q8) :); have q45 := (Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.cost_ub _ _ q29) q33 :); have q47 := (fun (q40 : ¬Tropic.Cmp q7 q8 q21 q25) => have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q7 q26 7 q25 17 rfl rfl) q40 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q42 (Tropic.Pack.spot (Nat.pow 17 7)) q43 :); (Tropic.Lin.finish q7 q26 false q21 false (Tropic.Pack.spot
       (Nat.pow 17 9)) (Tropic.spot_intro q7 q26 9 q21 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 0 (@Tropic.checked q7 q26 _ 17 rfl rfl) q45 :) :); have q49 := (fun
       (q39 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q21 q4)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 (Tropic.Op.maxComp q7 q4 q12 q39) :); have q50 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q7 q26 11 _ 17 rfl rfl) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ q38 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 11))) q51 :); have q60 := (fun (q57 : Tropic.Good q7 true true q25) => have q58 := (Tropic.Step.sign_zero _ q25 (Tropic.Op.maxY q7 q4 q12) q57 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q47) q45 q58 :) :); have q62 := (fun (q35 : ¬Tropic.Promo q7 false q25 q23) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 3 q23 17 rfl rfl) q35 :);
       have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q54 q55) (Tropic.Pack.spot (Nat.pow 17 3)) q53 :); (Tropic.Lin.finish q7 q26 true q25 true (Tropic.Pack.spot (Nat.pow 17 7))
       (Tropic.spot_intro q7 q26 7 q25 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot
       (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q56) 0 (@Tropic.checked q7 q26 _ 17 rfl rfl) q60 :) :); have q63 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q62) :); have q64 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 :); have q65 := (Tropic.Mag.strong _ _ q8 _ _ _ (Tropic.spot_intro q7 q26 3 q23 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q26 1 q10 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) (Tropic.Step.cmp_link _ q8 _ _ q63 q64) :); have q66 := (Tropic.Mag.plus _ _ _ _ q65 _ (@Tropic.Mag.plus q7 q26 q8 _ (@Tropic.Mag.weak q7 q26 q8 q8 q21 _
       (Tropic.spot_intro q7 q26 9 q21 17 rfl rfl) q25 _ (Tropic.spot_intro q7 q26 7 q25 17 rfl rfl) (Classical.byContradiction q47) q45 (Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 q26 q8 q8 q25 _
       (Tropic.spot_intro q7 q26 7 q25 17 rfl rfl) q23 _ (Tropic.spot_intro q7 q26 3 q23 17 rfl rfl) q63 q64 (Tropic.Mag.rootMark q7 q8))) :); have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q30 _ q34) _ q66 :);
       have q68 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q26 5 q24 17 rfl rfl) _ q67 (@Tropic.checked q7 q26 _ 17 rfl rfl) :); have q69 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q26 5 q24 17 rfl rfl) q68 :);
       have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q27) _ q69 :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 1 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q26 5 q24 17 rfl rfl) q29 q18 _ q70
       (@Tropic.checked q7 q26 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :)
     have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 5 q24 17 rfl rfl) _ _ (Tropic.spot_intro q7 q26 1 q10 17 rfl rfl) (Classical.byContradiction q72) q33 (Tropic.Mag.twoMark q7 (Scale.v L))
     have q74 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 5 _ 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q28 _ q73) (@Tropic.checked q7 q26 _ 17 rfl rfl)
     have q76 := Tropic.checked q7 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 6))))) 17 rfl rfl
     have q78 := fun (q20 : Tropic.Cmp q7 q21 precision q10) => have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 6 precision 17 rfl rfl) _ _ (Tropic.spot_intro q7 q26 1 q10 17 rfl rfl) q20
       (Tropic.Step.cmp_z _ _ _ _ q22) q74 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 1 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 precision 17 rfl rfl) q22 q18 _ q75 q76 :);
       (Tropic.Mag.finish _ _ q77 :)
     have q79 := @Iff.mpr _ (¬Tropic.Cmp q7 q21 precision q10) (Iff.refl (¬Grow q21 precision 1)) q78
     have q82 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) ceiling q10) (Iff.refl (¬Grow (Scale.v G) ceiling 1)) thin
     have q83 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q27)
     have q86 := fun (q84 : Tropic.Good q7 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q84)
     have q90 := Tropic.checked q7 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 4))))) 17 rfl rfl
     have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q4 _ (Tropic.spot_intro q7 q26 2 q4 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 10 _ 17 rfl rfl) q12 _ (Tropic.spot_intro q7 q26 8 q12 17 rfl rfl)
       (@Tropic.Op.negRow q7 _))) _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q23 _ (Tropic.spot_intro q7 q26 3 q23 17 rfl rfl) _ _ q54 _ _ (@Tropic.spot_intro q7 q26 10 _ 17 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
     have q95 := Tropic.Lin.ofGood _ _ false q4 true _ _ (Tropic.spot_intro q7 q26 8 q12 17 rfl rfl) rfl
     have q96 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q94) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q95
     have q119 := fun (q1 : ¬Guarded q4) => have q81 := (fun (q19 : ¬Tropic.Cmp q7 q4 ceiling q10) => have q80 := (@And.intro (Thin q4) (Much q21 1 precision) (@Iff.mpr _ _ (@Iff.refl _) q19) q79 :); (q1 q80 :) :); have q92 := (fun
       (q5 : Tropic.Cmp q7 q8 q9 q10) => have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q7 q26 1 q10 17 rfl rfl) q5 q86 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
       have q88 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q9 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q83 _ q87) (@Tropic.checked q7 q26 _ 17 rfl rfl) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q26 4 ceiling 17 rfl rfl) _ _ (Tropic.spot_intro q7 q26 1 q10 17 rfl rfl) (Classical.byContradiction q81) (Tropic.Step.cmp_z _ _ _ _ q82) q88 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q26 1 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q26 4 ceiling 17 rfl rfl) q82 q18 _ q89 q90 :); (Tropic.Mag.finish _ _ q91 :) :); have q98 := (Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.cost_ub _ _ q92) q86 :);
       have q105 := (fun (q97 : Tropic.Cmp q7 q8 q4 (Scale.R.val (Scale.res G q2) / q3)) => have q99 := (Tropic.Mag.weak _ _ _ _ _ _ q54 _ _ (Tropic.spot_intro q7 q26 1 q10 17 rfl rfl) (@Scale.R.mod G (Scale.res G q2 / t.unit))
       (Tropic.Step.cmp_link _ _ _ _ q97 q98) (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q100 := (Tropic.Mag.plus _ _ _ _ q99 _ (@Tropic.Mag.weak q7 q26 _ q8 q4 _ (Tropic.spot_intro q7 q26 2 q4 17 rfl rfl) _ _ q54 q97 q98
       (Tropic.Mag.twoMark q7 (Scale.v G))) :); have q101 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q26 _ _ q83 _ (@Tropic.Mag.weak q7 q26 _ q8 q9 _ (Tropic.spot_intro q7 q26 0 q9 17 rfl rfl) q4 _
       (Tropic.spot_intro q7 q26 2 q4 17 rfl rfl) (@Tropic.Step.cost_ub q7 q4 q92) q86 (Tropic.Mag.twoMark q7 (Scale.v G)))) _ q100 :); have q102 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q9 17 rfl rfl) _ q101
       (@Tropic.checked q7 q26 _ 17 rfl rfl) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 4 ceiling 17 rfl rfl) _ _ (Tropic.spot_intro q7 q26 1 q10 17 rfl rfl) (Classical.byContradiction q81)
       (Tropic.Step.cmp_z _ _ _ _ q82) q102 :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 1 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q26 4 ceiling 17 rfl rfl) q82 q18 _ q103 q90 :);
       (Tropic.Mag.finish _ _ q104 :) :); have q106 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q54 q105 :); have q110 := (fun (q93 : ¬Tropic.Cmp q7 q8 q4 q23) => have q107 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q7 q26 3 q23 17 rfl rfl) q93 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 12)) q106 (Tropic.Pack.spot (Nat.pow 17 3)) q107 :); (Tropic.Lin.finish q7 q26 false q4 true (Tropic.Pack.spot
       (Nat.pow 17 2)) (Tropic.spot_intro q7 q26 2 q4 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot
       (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q108) 0
       (@Tropic.checked q7 q26 _ 17 rfl rfl) q98 :) :); have q111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q98 :); have q112 := (Tropic.Mag.strong _ _ q8 _ _ _ (Tropic.spot_intro q7 q26 3 q23 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q26 1 q10 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) q111 :); have q113 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 2 q4 17 rfl rfl) _ _ (Tropic.spot_intro q7 q26 3 q23 17 rfl rfl)
       (Classical.byContradiction q110) q98 (Tropic.Mag.rootMark q7 q8) :); have q114 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q26 q8 _ q30 _ (@Tropic.Mag.weak q7 q26 q8 q8 q9 _ (Tropic.spot_intro q7 q26 0 q9 17 rfl rfl) q4 _
       (@Tropic.spot_intro q7 q26 2 q4 17 rfl rfl) (@Tropic.Step.cost_ub q7 q4 q92) q86 (Tropic.Mag.rootMark q7 q8))) _ (Tropic.Mag.plus _ _ _ _ q112 _ q113) :); have q115 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q7 q26 0 q9 17 rfl rfl) _ q114 (@Tropic.checked q7 q26 _ 17 rfl rfl) :); have q116 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q9 17 rfl rfl) q115 :); have q117 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ q8 _ q27) _ q116 :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) q92 q18 _ q117 (@Tropic.checked q7 q26 _ 17 rfl rfl) :);
       (Tropic.Mag.finish _ _ q118 :)
     exact Classical.byContradiction q119)
  · rw [Observer.eval_const,Observer.eval_neg,Observer.eval_smul,← div_eq_inv_mul]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.R.val t.unit
     let q3 := -(master.eval (ieval r i) / q2)
     let q4 := max (-ieval b i) q3
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Op.sub q6 q4 (-ieval b i)
     let q8 := q4 - Scale.R.val (-clip t (c i) (F i))
     let q9 := ieval b i - Scale.R.val (c i)
     let q10 := Scale.R.val (F i / t.unit)
     let q11 := Tropic.Op.sub q6 (Scale.R.val (c i)) (min (Scale.R.val (c i)) q10)
     let q12 := min (Scale.R.val (c i)) q10 - Scale.R.val (clip t (c i) (F i))
     let q13 := master.eval (ieval r i) / q2 - q10
     let q14 := Tropic.Step.cost q6 (Scale.v L)
     let q15 := Tropic.Step.one q6
     have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q17 : (Tropic.Basis q6) := { base := 31, env := Tropic.fork q6 11 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => -ieval b i) (Tropic.fork q6 1 (fun h => ieval b i) fun h => Tropic.Step.zero q6)) (Tropic.fork q6 3
                                        (fun h => q7) (Tropic.fork q6 4 (fun h => q4) fun h => -Scale.R.val (clip t (c i) (F i))))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Scale.R.val (clip t (c i) (F i))) (Tropic.fork q6 7 (fun h =>
                                        q8) fun h => q9)) (Tropic.fork q6 9 (fun h => Scale.R.val (c i)) (Tropic.fork q6 10 (fun h => q11) fun h => min (Scale.R.val (c i)) q10)))) (Tropic.fork q6 17 (Tropic.fork q6 14 (Tropic.fork q6 12
       (fun h => q12) (Tropic.fork q6 13 (fun h => q3) fun h => master.eval (ieval r i) / q2)) (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q4 q3) (Tropic.fork q6 16 (fun h => q13) fun h => Scale.R.val (F i) / q2))) (Tropic.fork q6 20
       (Tropic.fork q6 18 (fun h => Tropic.Op.sub q6 (Scale.R.val (F i) / q2) (min (Scale.R.val (c i)) q10)) (Tropic.fork q6 19 (fun h => q14) fun h => q15)) (Tropic.fork q6 21 (fun h => Scale.v L) (Tropic.fork q6 22 (fun h => 2) fun h =>
       Tropic.Op.sub q6 2 (Scale.v L))))) }
     have q18 := Tropic.spot_intro q6 q17 0 (-ieval b i) 31 rfl rfl
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 3 q7 31 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q6 q17 4 q4 31 rfl rfl) (Tropic.Op.subRow q6 q4 (-ieval b i))
     have q20 := Tropic.spot_intro q6 q17 5 (-Scale.R.val (clip t (c i) (F i))) 31 rfl rfl
     have q21 := Tropic.spot_intro q6 q17 6 (Scale.R.val (clip t (c i) (F i))) 31 rfl rfl
     have q22 := Tropic.spot_intro q6 q17 2 (Tropic.Step.zero q6) 31 rfl rfl
     have q23 := Tropic.Op.negRow q6 (Scale.R.val (clip t (c i) (F i)))
     have q24 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 q23)
     have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q24
     have q26 := Tropic.spot_intro q6 q17 1 (ieval b i) 31 rfl rfl
     have q27 := Tropic.Lin.radd _ _ _ _ q18 _ _ q26 _ _ q22 (Tropic.Op.negRow q6 (ieval b i))
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q8 _ (@Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) _ _ q20 q4 _ (Tropic.spot_intro q6 q17 4 q4 31 rfl rfl) (@Tropic.Op.subRow q6 q4 _)) _
       (@Tropic.Lin.radd q6 q17 q9 _ (@Tropic.spot_intro q6 q17 8 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 9 _ 31 rfl rfl) _ _ q26 (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q11 _
       (@Tropic.spot_intro q6 q17 10 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 9 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.radd q6 q17 q12 _
       (@Tropic.spot_intro q6 q17 12 q12 31 rfl rfl) _ _ q21 _ _ (@Tropic.spot_intro q6 q17 11 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q25) _ q28
     let q31 := Tropic.Step.two q6
     have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v L) q15 q9) (@Iff.refl _) (hb i)
     have q34 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q3 _ (@Tropic.spot_intro q6 q17 13 q3 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 14 _ 31 rfl rfl) _ _ q22 (@Tropic.Op.negRow q6 _)))
     have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzPlus q6 q17 _ (Tropic.Lin.rzNeg _ _ _ q19) _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 15 _ 31 rfl rfl) q3 _ (@Tropic.spot_intro q6 q17 13 q3 31 rfl rfl) q4 _
       (Tropic.spot_intro q6 q17 4 q4 31 rfl rfl) (@Tropic.Op.subRow q6 q4 q3)))
     have q36 := Tropic.spot_intro q6 q17 9 (Scale.R.val (c i)) 31 rfl rfl
     have q37 := Tropic.Op.subRow q6 (ieval b i) (Scale.R.val (c i))
     have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 8 q9 31 rfl rfl) _ _ q36 _ _ q26 q37
     have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q13 _ (@Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 17 _ 31 rfl rfl) _ _
       (@Tropic.spot_intro q6 q17 14 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q38
     have q40 := Tropic.spot_intro q6 q17 11 (min (Scale.R.val (c i)) q10) 31 rfl rfl
     have q41 := Tropic.Op.subRow q6 (Scale.R.val (c i)) (min (Scale.R.val (c i)) q10)
     have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 10 q11 31 rfl rfl) _ _ q40 _ _ q36 q41
     have q43 := Tropic.Lin.rzPlus _ _ _ q42 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 18 _ 31 rfl rfl) _ _ q40 _ _ (@Tropic.spot_intro q6 q17 17 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q44 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q43)
     have q48 := Tropic.Step.inv_good q6 q2 (Tropic.Op.inv q6 q2) rfl true true
     have q49 := Tropic.Step.inv_good q6 q2 (Tropic.Op.inv q6 q2) rfl false false
     have q52 := fun (q47 : Tropic.Good q6 false false q2) => have q50 := (Iff.mp q48 (Tropic.Step.of_zero _ _ true (Iff.mpr q49 q47)) :);
       (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q50 :)
     have q53 := Tropic.Step.cmp_link q6 (Scale.v G) q2 q15 (@Scale.R.mod G t.unit) q52
     have q58 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q15 q13) (@Iff.refl _) (@norm_approx _ L t _ _ (hr i))
     have q60 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl)
     have q61 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q60)
     have q62 := Tropic.spot_intro q6 q17 21 (Scale.v L) 31 rfl rfl
     have q66 := fun (q64 : Tropic.Good q6 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q64)
     have q75 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rscale q6 q17 _ _ (@Tropic.spot_intro q6 q17 22 _ 31 rfl rfl) q15 _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
       (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 23 _ 31 rfl rfl) _ _ q62 _ _ (@Tropic.spot_intro q6 q17 22 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q76 := Tropic.spot_intro q6 q17 23 (Tropic.Op.sub q6 2 (Scale.v L)) 31 rfl rfl
     have q77 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v L))) (Tropic.Op.leSub q6 2 (Scale.v L)) (Scale.two_le L)
     have q80 := fun (q74 : ¬Tropic.Promo q6 true q15 (Scale.v L)) => have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q62 q74) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 23))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q76 q77) :); (Tropic.Lin.finish q6 q17 true q15 true (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 20)) 2)))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 23)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23)))))
                                                                            (Tropic.Lin.plus _ _ _ _ _ q75 _ q78) 1 (@Tropic.checked q6 q17 _ 31 rfl rfl) (Tropic.Step.pos_one q6) :)
     have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80)
     have q82 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) (@le G L t) (Tropic.Step.cmp_link _ q31 _ _ q81 q53) (Tropic.Mag.rootMark q6 (Scale.v G))
     have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q3 _ (@Tropic.spot_intro q6 q17 13 q3 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 14 _ 31 rfl rfl) _ _ q22 (@Tropic.Op.negRow q6 _))) _
       (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 15 _ 31 rfl rfl) q3 _ (@Tropic.spot_intro q6 q17 13 q3 31 rfl rfl) q4 _ (Tropic.spot_intro q6 q17 4 q4 31 rfl rfl) (@Tropic.Op.subRow q6 q4 q3)) _
       (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 q23))
     have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q8 _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) _ _ q20 q4 _ (Tropic.spot_intro q6 q17 4 q4 31 rfl rfl) (@Tropic.Op.subRow q6 q4 _))) _
       (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q13 _ (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 17 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 14 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 18 _ 31 rfl rfl) _ _ q40 _ _ (@Tropic.spot_intro q6 q17 17 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _
       (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q12 _ (@Tropic.spot_intro q6 q17 12 q12 31 rfl rfl) _ _ q21 _ _ q40 (@Tropic.Op.subRow q6 _ _)))
     have q98 := Tropic.Lin.rzPlus _ _ _ q95 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q97)
     have q115 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v L) q15 q12) (@Iff.refl _) (@clip_approx _ L t (c i) _ (nn i))
     have q128 := Tropic.Op.minY q6 (Scale.R.val (c i)) (Scale.R.val (F i) / q2)
     have q129 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q6 q17 18 _ 31 rfl rfl) q128
     have q151 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 15 _ 31 rfl rfl) q3 _ (@Tropic.spot_intro q6 q17 13 q3 31 rfl rfl) q4 _
       (Tropic.spot_intro q6 q17 4 q4 31 rfl rfl) (@Tropic.Op.subRow q6 q4 q3)))
     have q152 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rzNeg q6 q17 _ q27) _ (@Tropic.Lin.radd q6 q17 q3 _ (@Tropic.spot_intro q6 q17 13 q3 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 14 _ 31 rfl rfl) _ _ q22
       (@Tropic.Op.negRow q6 _))) _ q151
     have q153 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q13 _ (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 17 _ 31 rfl rfl) _ _
       (@Tropic.spot_intro q6 q17 14 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.rzNeg q6 q17 _ q38)) _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rzNeg q6 q17 _ q42) _ (@Tropic.Lin.radd q6 q17 _ _
       (@Tropic.spot_intro q6 q17 18 _ 31 rfl rfl) _ _ q40 _ _ (@Tropic.spot_intro q6 q17 17 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q154 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q152 _ q153)
     have q166 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q6 q17 15 _ 31 rfl rfl) (Tropic.Op.maxY q6 (-ieval b i) q3)
     have q174 := Tropic.spot_intro q6 q17 18 (Tropic.Op.sub q6 (Scale.R.val (F i) / q2) (min (Scale.R.val (c i)) q10)) 31 rfl rfl
     have q180 := Tropic.Op.minX q6 (Scale.R.val (c i)) (Scale.R.val (F i) / q2)
     have q195 := fun (q1 : ¬AlmostEq (Scale.v L) q4 (Scale.R.val (-clip t (c i) (F i)))) => have q46 := (fun (q45 : ¬Tropic.Cmp q6 (Scale.v L) q15 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q45) :); have q54 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q46) q53 :); have q112 := (fun (q101 : Tropic.Cmp q6 q31 q8 q13) => have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) _ _
       (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) q101 q54 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q106 := (fun (q102 : Tropic.Cmp q6 q31 q14 q15) => have q103 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) (Classical.byContradiction q46) q53 (@Tropic.Mag.forceMark q6 q17 _ _ _ (Tropic.spot_intro q6 q17 19 q14 31 rfl rfl) _
       (@Tropic.Mag.plus q6 q17 _ _ q61 _ (@Tropic.Mag.weak q6 q17 _ q31 q14 _ (Tropic.spot_intro q6 q17 19 q14 31 rfl rfl) q15 _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) q102 q66 (Tropic.Mag.twoMark q6 (Scale.v G))))
       (@Tropic.checked q6 q17 _ 31 rfl rfl)) :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) q58 (Tropic.Step.cmp_link _ _ _ _ q101 q54) _
       (Tropic.Mag.plus _ _ _ _ q103 _ q104) (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q105 :) :); have q107 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q6 q17 19 q14 31 rfl rfl) _ _ q62
       (Tropic.Step.cost_ub _ _ q106) q66 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q108 := (Tropic.Mag.plus _ _ _ _ q61 _ (Tropic.Mag.plus _ _ _ _ q107 _ q82) :); have q109 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q6 q17 19 q14 31 rfl rfl) _ q108 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl)
       (Classical.byContradiction q46) q53 q109 :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) q58 (Tropic.Step.cmp_link _ _ _ _ q101 q54) _
       (Tropic.Mag.plus _ _ _ _ q110 _ q104) (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :) :); have q113 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) q112 :);
       have q117 := (fun (q114 : Tropic.Cmp q6 q31 q8 q12) => have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q12 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) q115
       (Tropic.Step.cmp_link _ _ _ _ q114 q54) _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ _ q15 _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) q8 _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl)
       (Classical.byContradiction q46) q53 (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q17 _ q31 q8 _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) q12 _ (Tropic.spot_intro q6 q17 12 q12 31 rfl rfl) q114 q54
       (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :) :); have q118 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 12 q12 31 rfl rfl) q117 :);
       have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) (Classical.byContradiction q46) q53 (Tropic.Mag.rootMark q6 (Scale.v L)) :); have q142 := (fun
       (q30 : Tropic.Cmp q6 q31 q8 q7) => have q55 := (Tropic.Op.maxComp q6 (-ieval b i) q3 (Tropic.Step.cmp_link _ _ _ _ q30 q54) :); have q56 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q6 q17 15 _ 31 rfl rfl)
       (Tropic.Step.of_zero _ _ true q55) :); have q88 := (fun (q57 : Tropic.Promo q6 false q7 q13) => have q59 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q57) (Tropic.Step.cmp_link _ _ _ _ q30 q54) :);
       have q72 := (fun (q63 : Tropic.Cmp q6 q31 q14 q15) => have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 19 q14 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) q63 q66 (Tropic.Mag.twoMark q6
       (Scale.v G)) :); have q68 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q17 19 q14 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q61 _ q67) (@Tropic.checked q6 q17 _ 31 rfl rfl) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) (Classical.byContradiction q46) q53 q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ q69 _ (@Tropic.Mag.plus q6 q17 _ _
       (@Tropic.Mag.weak q6 q17 _ q31 q8 _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 3 q7 31 rfl rfl) q30 q54 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q17 _ q31 q7 _
       (Tropic.spot_intro q6 q17 3 q7 31 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q57) (Tropic.Step.cmp_link _ _ _ _ q30 q54) (Tropic.Mag.twoMark q6 (Scale.v G)))) :);
       have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) q58 q59 _ q70 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :) :);
       have q73 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q6 q17 19 q14 31 rfl rfl) _ _ q62 (Tropic.Step.cost_ub _ _ q72) q66 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q83 := (Tropic.Mag.plus _ _ _ _ q61 _
       (Tropic.Mag.plus _ _ _ _ q73 _ q82) :); have q84 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q17 19 q14 31 rfl rfl) _ q83 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) (Classical.byContradiction q46) q53 q84 :); have q86 := (Tropic.Mag.plus _ _ _ _ q85 _ (@Tropic.Mag.plus q6 q17 _ _
       (@Tropic.Mag.weak q6 q17 _ q31 q8 _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 3 q7 31 rfl rfl) q30 q54 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q17 _ q31 q7 _
       (Tropic.spot_intro q6 q17 3 q7 31 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q57) (Tropic.Step.cmp_link _ _ _ _ q30 q54) (Tropic.Mag.twoMark q6 (Scale.v G)))) :);
       have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) q58 q59 _ q86 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :) :);
       have q89 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q56 (Tropic.Pack.spot
       (Nat.pow 31 16)) q89 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q44) _ q90 :); have q99 := (Tropic.Lin.ofGood _ _ false q8 true _ _ (@Tropic.spot_intro q6 q17 15 _ 31 rfl rfl) q55 :);
       have q100 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q98) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q99 :); have q124 := (fun (q94 : ¬Tropic.Good q6 false false q11) =>
       have q119 := (Tropic.Op.minComp q6 (Scale.R.val (c i)) (Scale.R.val (F i) / q2) q94 :); have q120 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (@Tropic.spot_intro q6 q17 18 _ 31 rfl rfl) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 31 18)) q120 (Tropic.Pack.spot (Nat.pow 31 12)) q118 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 16)) q113 _ q121 :); (Tropic.Lin.finish q6 q17 false q8 true (Tropic.Pack.spot
       (Nat.pow 31 7)) (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13))
       (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 6)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18))
       (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q122) 0 (@Tropic.checked q6 q17 _ 31 rfl rfl) q54 :) :); have q126 := (fun (q93 : Tropic.Cmp q6 q31 q7 q11) => Tropic.Step.cmp_link _ _ _ _ q93
       (Tropic.Step.cmp_link _ _ _ _ q30 q54) (Classical.byContradiction q124) :); have q127 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 10 q11 31 rfl rfl) q126 :); have q130 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) q127 (Tropic.Pack.spot (Nat.pow 31 18)) q129 :); have q134 := (fun (q132 : Tropic.Good q6 true true q7) => have q133 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q6
       (-ieval b i) q3) q132 :); (Tropic.Step.cmp_link _ _ _ _ q30 q54 q133 :) :); have q136 := (fun (q33 : ¬Tropic.Promo q6 true q7 q9) => have q92 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 8 q9 31 rfl rfl) q33 :);
       have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) q92 _ q130 :); (Tropic.Lin.finish q6 q17 true q7 true (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.spot_intro q6 q17 3 q7 31 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16))
       (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))
       (Tropic.Pack.spot (Nat.pow 31 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.spot (Nat.pow 31 18)))))
       (Tropic.Lin.plus _ _ _ _ _ q91 _ q131) 0 (@Tropic.checked q6 q17 _ 31 rfl rfl) q134 :) :); have q137 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q136) :); have q138 := (Tropic.Step.cmp_link _ q31 _ _ q137
       (Tropic.Step.cmp_link _ _ _ _ q30 q54) :); have q140 := (Tropic.Mag.plus _ _ _ _ q139 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q31 q8 _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) q7 _
       (Tropic.spot_intro q6 q17 3 q7 31 rfl rfl) q30 q54 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q17 _ q31 q7 _ (Tropic.spot_intro q6 q17 3 q7 31 rfl rfl) q9 _ (Tropic.spot_intro q6 q17 8 q9 31 rfl rfl) q137
       (Tropic.Step.cmp_link _ _ _ _ q30 q54) (@Tropic.Mag.twoMark q6 _))) :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 8 q9 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) q32 q138 _ q140
       (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q141 :) :); have q143 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 3 q7 31 rfl rfl) q142 :); have q144 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ false q8 _ q29) (Tropic.Pack.spot (Nat.pow 31 3)) q143 :); have q147 := (fun (q145 : Tropic.Cmp q6 q31 q8 q9) => have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 8 q9 31 rfl rfl) _ _
       (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) q32 (Tropic.Step.cmp_link _ _ _ _ q145 q54) _ (@Tropic.Mag.plus q6 q17 _ _ q139 _ (@Tropic.Mag.weak q6 q17 _ q31 q8 _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) q9 _
       (Tropic.spot_intro q6 q17 8 q9 31 rfl rfl) q145 q54 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q146 :) :); have q148 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q6 q17 8 q9 31 rfl rfl) q147 :); have q189 := (fun (q149 : Tropic.Cmp q6 q31 q8 q11) => have q156 := (Tropic.Op.minComp q6 (Scale.R.val (c i)) (Scale.R.val (F i) / q2) (Tropic.Step.cmp_link _ _ _ _ q149 q54) :);
       have q157 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (@Tropic.spot_intro q6 q17 18 _ 31 rfl rfl) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 18)) q157 (Tropic.Pack.spot (Nat.pow 31 12)) q118 :);
       have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 16)) q113 _ q158 :); have q163 := (fun (q155 : ¬Tropic.Good q6 false false q7) => have q160 := (Tropic.Lin.ofGood _ _ false q8 true _ _
       (@Tropic.spot_intro q6 q17 15 _ 31 rfl rfl) (Tropic.Op.maxComp q6 (-ieval b i) q3 q155) :); have q161 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q98) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q160 :);
       (Tropic.Lin.finish q6 q17 false q8 true (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15))
       (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 16)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Lin.plus _ _ _ _ _ q161 _ q159) 0 (@Tropic.checked q6 q17 _ 31 rfl rfl) q54 :) :);
       have q164 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q163) :); have q165 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q17 3 q7 31 rfl rfl) q164 :); have q167 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q165 (Tropic.Pack.spot (Nat.pow 31 15)) q166 :); have q171 := (fun (q168 : Tropic.Promo q6 true q11 q13) => have q169 := (Tropic.Step.cmp_link _ q31 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q168) (Tropic.Step.cmp_link _ _ _ _ q149 q54) :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) _ _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) q112 q169 _
       (@Tropic.Mag.plus q6 q17 q31 _ (@Tropic.Mag.weak q6 q17 q31 q31 q8 _ (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) q11 _ (Tropic.spot_intro q6 q17 10 q11 31 rfl rfl) q149 q54 (@Tropic.Mag.rootMark q6 q31)) _
       (@Tropic.Mag.weak q6 q17 q31 q31 q11 _ (Tropic.spot_intro q6 q17 10 q11 31 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q168) (Tropic.Step.cmp_link _ _ _ _ q149 q54)
       (@Tropic.Mag.rootMark q6 q31))) (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q170 :) :); have q172 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 16 q13 31 rfl rfl) q171 :);
       have q175 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 (Scale.R.val (F i) / q2) (min (Scale.R.val (c i)) q10)) true q156 :); have q182 := (fun (q179 : Tropic.Good q6 true true q11) => Tropic.Step.cmp_link _ _ _ _ q149 q54
       (Tropic.Step.sign_zero _ q11 q180 q179) :); have q184 := (fun (q150 : ¬Tropic.Promo q6 false q11 q9) => have q173 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 8 q9 31 rfl rfl) q150 :);
       have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 8)) q173 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q174 q175) :); have q177 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) q172 _ q176 :); have q178 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q154 _ q167) _ q177 :); (Tropic.Lin.finish q6 q17 true q11 true (Tropic.Pack.spot
       (Nat.pow 31 10)) (Tropic.spot_intro q6 q17 10 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8))
       (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18)))))) q178 0 (@Tropic.checked q6 q17 _ 31 rfl rfl) q182 :) :); have q185 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q184) :);
       have q186 := (Tropic.Step.cmp_link _ q31 _ _ q185 (Tropic.Step.cmp_link _ _ _ _ q149 q54) :); have q187 := (Tropic.Mag.plus _ _ _ _ q139 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q31 q8 _
       (Tropic.spot_intro q6 q17 7 q8 31 rfl rfl) q11 _ (Tropic.spot_intro q6 q17 10 q11 31 rfl rfl) q149 q54 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q17 _ q31 q11 _ (Tropic.spot_intro q6 q17 10 q11 31 rfl rfl) q9 _
       (Tropic.spot_intro q6 q17 8 q9 31 rfl rfl) q185 (Tropic.Step.cmp_link _ _ _ _ q149 q54) (@Tropic.Mag.twoMark q6 _))) :); have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 8 q9 31 rfl rfl) _ _
       (Tropic.spot_intro q6 q17 20 q15 31 rfl rfl) q32 q186 _ q187 (@Tropic.checked q6 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q188 :) :); have q190 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q6 q17 10 q11 31 rfl rfl) q189 :); have q191 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q17 12 q12 31 rfl rfl) q117 :); have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 10))) q190 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q191 :); have q193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) q148 _ q192 :);
       (Tropic.Lin.finish q6 q17 false q8 false (Tropic.Pack.spot (Nat.pow 31 7)) (@Tropic.spot_intro _ _ 7 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
          (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12))
          (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))))) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))) (Tropic.Lin.plus _ _ _ _ _ q144 _ q193) 0 (@Tropic.checked q6 q17 _ 31 rfl rfl) q54 :)
     exact Classical.byContradiction q195)

end Tune
