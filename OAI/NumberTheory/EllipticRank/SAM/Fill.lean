-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Return
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Incidence

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Flag
variable {X Y Z : V.Flag}

theorem pair_marker (X : V.Flag) (U : V.Sub) : X.pair U.flag = X.moment U :=
  (X.pair_comm _).trans (U.pair_flag X)

theorem moment_mono (h : X.Within 0 1) : Monotone X.moment := by
  intro u v e
  have l := moment_mono_slope ((within_iff (ma := by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           have q5 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                                           exact Classical.byContradiction q5)) (mb := by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           let q4 := Tropic.Step.one q3
                                           let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                           have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3
                                             (Scale.v G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                           exact Classical.byContradiction q7)) _ _ _).mp h).1 e
  rw [moment_const,moment_const] at l
  simpa using l

theorem pair_mono (h : X.Within 0 1) (e : Y ≤ Z) : X.pair Y ≤ X.pair Z := by
  rw [pair_comm X Y,pair_comm X Z,pair,pair]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), moment X (Y.cut t) - moment X (cut 0 t) ≤ moment X (Z.cut t) - moment X (cut 0 t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q5 := fun (q1 : Probe) => have q2 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q3 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) X q1 :); (Plot.app (Plot.app (@legal_moment G kx C q1) q2) q3 :)
      have q6 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (lift_layer Y _ q5)
      have q9 := fun (q7 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal LE.le q7 ((density Y (moment X) q5).val q7) ((density Z (moment X) q5).val q7)) (q0 q7)
      exact Eq.mpr (id (congr q6 (lift_layer Z _ q5))) (Piece.Layer.both q9)); intro t)
  exact sub_le_sub (moment_mono h (e t)) le_rfl

theorem moment_nonneg (h : X.Within 0 1) (u : V.Sub) : 0 ≤ X.moment u :=
  X.moment_bot ▸ moment_mono h bot_le

theorem moment_slope (h : X.Within 0 1) {u v : V.Sub} (e : u ≤ v) :
    X.moment v - X.moment u ≤ v.dim - u.dim := by
  have l := moment_mono_slope ((within_iff (ma := by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           have q5 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                                           exact Classical.byContradiction q5)) (mb := by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           let q4 := Tropic.Step.one q3
                                           let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                           have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3
                                             (Scale.v G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                           exact Classical.byContradiction q7)) _ _ _).mp h).2 e
  simpa using l

theorem moment_le (h : X.Within 0 1) (u : V.Sub) : X.moment u ≤ u.dim :=
  by simpa using moment_slope h (bot_le (a:=u))

theorem moment_mid (X Y : V.Flag) (U) :
    (X.moment U + Y.moment U) / 2 ≤ (X.mid Y).moment U := by
  simp only [←pair_marker]; exact mid_pair ..

theorem tr_mid (X Y : V.Flag) : (X.mid Y).tr = (X.tr + Y.tr) / 2 := by
  rw [mid,tr_scale,tr_add,show max (G.res (1/2)) 0 = 1/2 by (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q3 := max (Scale.res G (1 / 2)) 0
                                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                             let q7 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val G 2)
                                                             let q8 := Scale.R.val (Scale.res G (1 / 2))
                                                             let q9 := 1 / 2 - q8
                                                             let q12 := @max (NSA.Obj.El (fixed ℝ)) _ q8 (@Scale.R.val G 0)
                                                             let q13 := Tropic.Op.sub q6 q12 q8
                                                             let q14 := Tropic.Step.one q6
                                                             let q15 := Tropic.Step.zero q6
                                                             let q16 := Tropic.Op.sub q6 q12 q7
                                                             let q17 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q14) (Tropic.fork q6 2 (fun h => q7)
                                                                                                (Tropic.fork q6 3 (fun h => q8) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q12) fun h => Tropic.Op.sub q6 q12 q15)
                                                               (Tropic.fork q6 7 (fun h => q15) (Tropic.fork q6 8 (fun h => q16) fun h => Tropic.Op.inv q6 2))) }
                                                             have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 4 q13 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q12 13 rfl rfl)
                                                               (Tropic.Op.subRow q6 q12 q8)
                                                             have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q17 6 _ 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 7 q15 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q12 13 rfl rfl)
                                                               (Tropic.Op.subRow q6 q12 q15)
                                                             have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                                             have q21 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q15)
                                                             have q22 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q6 q17 7 q15 13 rfl rfl) q21
                                                             have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q22
                                                             have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (Tropic.spot_intro q6 q17 8 q16 13 rfl rfl) q7 _
                                                               (@Tropic.spot_intro q6 q17 2 q7 13 rfl rfl) q12 _ (Tropic.spot_intro q6 q17 5 q12 13 rfl rfl) (@Tropic.Op.subRow q6 q12 q7))) _ (@Tropic.Lin.rzNeg q6 q17 _
                                                               (@Tropic.Lin.radd q6 q17 q9 _ (@Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) q8 _ (Tropic.spot_intro q6 q17 3 q8 13 rfl rfl) q7 _ (@Tropic.spot_intro q6 q17 2 q7 13 rfl rfl)
                                                               (@Tropic.Op.subRow q6 q7 q8)))
                                                             have q27 := Tropic.Lin.ofZero _ _ false q16 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q26)
                                                             let q30 := Tropic.Step.two q6
                                                             let q36 := Scale.R.val q3
                                                             have q41 := Tropic.Op.impApp _ _ (@Scale.res_approx G (1 / 2)) (@Scale.R.mod G (1 / 2))
                                                             have q42 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q14 q9) (Iff.refl (¬Grow (Scale.v G) 1 q9)) q41
                                                             have q45 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 13 8)))))) 13 rfl rfl
                                                             have q70 := Tropic.Op.scaleMul _ _ _ q7 _ _ (Tropic.Op.divRow q6 q14 2) (Tropic.Op.oneRow q6)
                                                             have q71 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                                             have q72 := Tropic.Op.scalePos q6 q7 1 0 (Tropic.Op.chain _ q7 _ 1 1 _ _ q70 q71)
                                                             have q78 := fun (q76 : Tropic.Good q6 false false q7) => Tropic.Op.scalePos q6 q7 1 0 (Tropic.Op.chain _ q7 _ 1 1 _ _ q70 q71) (Tropic.Step.of_zero q6 q7 true q76)
                                                             have q81 := Tropic.spot_intro q6 q17 9 (Tropic.Op.inv q6 2) 13 rfl rfl
                                                             have q82 := Tropic.Lin.rscale _ _ _ _ q81 _ _ (Tropic.spot_intro q6 q17 1 q14 13 rfl rfl) _ _ q71
                                                             have q83 := Tropic.Lin.rzPlus _ _ _ q82 _ (@Tropic.Lin.rzTimes q6 q17 _ (@Tropic.Lin.rscale q6 q17 q7 _ (Tropic.spot_intro q6 q17 2 q7 13 rfl rfl) _ _ q81 1 1 q70) 2)
                                                             have q88 := fun (q80 : ¬Tropic.Cmp q6 q30 q14 q7) => have q84 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 2 q7 13 rfl rfl) q80 :);
                                                               have q85 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q84 2 :); have q86 := (Tropic.Lin.plus _ _ _ _ _
                                                               (Tropic.Lin.ofZero _ _ true q14 _ q83) _ q85 :); (Tropic.Lin.finish q6 q17 true q14 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q6 q17 1 q14 13 rfl rfl)
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 9)) 2)
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                   (Nat.pow 13 9)) 1))) 2)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) 2)) q86 0
                                                                                                                   (@Tropic.checked q6 q17 _ 13 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                             have q89 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q7 13 rfl rfl) (Classical.byContradiction q88)
                                                               (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q6 (Scale.v G))
                                                             have q90 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 13 1)))))) 13 rfl rfl
                                                             have q92 := fun (q1 : ¬q3 = 1 / 2) => have q33 := (fun (q31 : Tropic.Good q6 false false q16) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 _) (@Iff.mpr _ _
                                                               (@Tropic.Op.eqSub q6 q12 q7) q31)) :); have q37 := (fun (q35 : @Eq (NSA.Obj.El (fixed ℝ)) q36 (@Scale.R.val G (1 / 2))) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 _) q35) :);
                                                               have q38 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 (1 / 2)) (Iff.mpr (@Iff.refl _) q37) :); have q40 := (fun (q34 : ¬Tropic.Cmp q6 (Scale.v G) q14 q16) => @Iff.mp _ (@Not
                                                               (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q36 (@Scale.R.val G (1 / 2))))))
                                                               (@Iff.refl _) q38 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q14 13 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q17 8 q16 13 rfl rfl) (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q47 := (fun
                                                               (q29 : Tropic.Cmp q6 q30 q16 q9) => have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 8 q16 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) q29 q33
                                                               (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q17 1 q14 13 rfl rfl) q42 (Tropic.Step.cmp_link _ _ _ _ q29 q33) _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :) :);
                                                               have q48 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) q47 :); have q51 := (fun (q25 : Tropic.Good q6 false false q13) =>
                                                               have q28 := (Tropic.Lin.ofGood _ _ false q16 true _ _ (Tropic.spot_intro q6 q17 4 q13 13 rfl rfl) q25 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 13 4))) q28 (Tropic.Pack.spot (Nat.pow 13 0)) q48 :); (Tropic.Lin.finish q6 q17 false q16 true (Tropic.Pack.spot (Nat.pow 13 8))
                                                               (Tropic.spot_intro q6 q17 8 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot
                                                               (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8))
                                                               (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                               (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
                                                               (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q49) 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q33 :) :); have q52 := (Tropic.Step.of_zero _
                                                               (Tropic.Op.sub q6 q12 q15) true (Tropic.Op.maxComp q6 q8 q15 q51) :); have q53 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q6 q17 6 _ 13 rfl rfl) q52 :);
                                                               have q60 := (fun (q55 : Tropic.Good q6 true true q13) => have q56 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxX q6 q8 q15) q55 :);
                                                               have q57 := (Tropic.Lin.ofGood _ _ false q16 true _ _ (Tropic.spot_intro q6 q17 4 q13 13 rfl rfl) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 13 4))) q57 (Tropic.Pack.spot (Nat.pow 13 0)) q48 :); (Tropic.Lin.finish q6 q17 false q16 true (Tropic.Pack.spot (Nat.pow 13 8))
                                                               (Tropic.spot_intro q6 q17 8 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot
                                                               (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8))
                                                               (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                               (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
                                                               (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q58) 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q33 :) :); have q62 := (fun
                                                               (q11 : ¬Tropic.Promo q6 false q13 q8) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 3 q8 13 rfl rfl) q11 :); have q54 := (Tropic.Lin.plus _ _ _ _
                                                               (Tropic.Pack.spot (Nat.pow 13 3)) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q53 :); (Tropic.Lin.finish q6 q17 true q13 true (Tropic.Pack.spot (Nat.pow 13 4))
                                                               (@Tropic.spot_intro q6 _ 4 q13 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6))
                                                               (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q54) 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q60 :) :);
                                                               have q63 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q62) :); have q65 := (fun (q10 : Tropic.Promo q6 true q7 q8) => Tropic.Step.promo_sign _ _ _ _ q10
                                                               (Tropic.Step.sign_cover _ _ q63) :); have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 3 q8 13 rfl rfl) q65 :); have q74 := (fun
                                                               (q4 : ¬Tropic.Promo q6 true q7 q9) => have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) q4 :); have q68 := (Tropic.Lin.plus _ _ _ _
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _
                                                               (@Tropic.Lin.ofZero q6 _ _ q7 _ (@Tropic.Lin.radd q6 _ q9 _ (@Tropic.spot_intro q6 _ 0 q9 13 rfl rfl) q8 _ (@Tropic.spot_intro q6 _ 3 q8 13 rfl rfl) q7 _
                                                               (@Tropic.spot_intro q6 _ 2 q7 13 rfl rfl) (@Tropic.Op.subRow q6 q7 q8))) _ q68 :); (Tropic.Lin.finish q6 q17 true q7 true (Tropic.Pack.spot (Nat.pow 13 2))
                                                               (@Tropic.spot_intro q6 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 13 0))))) q69 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74) :);
                                                               have q79 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q6 q17 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) q75 q78 (Tropic.Mag.twoMark q6
                                                               (Scale.v G)) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q14 13 rfl rfl) q42
                                                               (Tropic.Step.cmp_link _ q30 _ _ q75 q78) _ (Tropic.Mag.plus _ _ _ _ q79 _ q89) q90 :); (Tropic.Mag.finish _ _ q91 :)
                                                             exact Classical.byContradiction q92)]; ring

theorem moment_lip (U : V.Sub) (X Y : V.Flag) :
    |X.moment U - Y.moment U| ≤ X.d Y * (1 + V.dim) := by
  simp only [←pair_marker]
  apply (pair_lip ..).trans
  apply mul_le_mul_of_nonneg_left _ (d_nonneg ..)
  linarith only [norm_unit U.flag_within,sq_nonneg (U.flag.norm-1/2)]

variable {W : C.Obj} (f : V ⟶ₕ W)

/-- Moment of restricted rank (see `fill_lift`); also related to leakage
(`fill_leak`). -/
def fill (X : V.Flag) := X.tr - X.moment f.ker

theorem legal_fill : Legal (@fill G kx C) := by unfold fill; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Scale.legal_sub J_3) (Plot.app
                                                  (Plot.app (legal_tr J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                  (plot_id J_3)))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (legal_moment J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›) (Plot.app (Plot.app (Plot.app (Hom.legal_ker J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))

theorem fill_mid (X Y : V.Flag) : fill f (X.mid Y) ≤ (fill f X + fill f Y) / 2 := by
  rw [fill,tr_mid,fill,fill]; linarith only [moment_mid X Y f.ker]

theorem fill_lip (X Y : V.Flag) : |fill f X - fill f Y| ≤ X.d Y * (2 + 2 * V.dim) := by
  rw [fill,fill,←moment_top,←moment_top]
  exact abs_le.mpr (by constructor <;>
    linarith only [abs_le.mp (moment_lip ⊤ X Y),abs_le.mp (moment_lip f.ker X Y)])

theorem fill_marker (U : V.Sub) : fill f U.flag = (f.image U).dim := by
  rw [fill,U.tr_flag,U.moment_flag,inf_comm]
  linarith only [f.dim_inf_ker_add_image U]

theorem fill_nonneg (h : X.Within 0 1) : 0 ≤ fill f X :=
  sub_nonneg.mpr (by rw [←moment_top]; exact moment_mono h le_top)

theorem fill_le (h : X.Within 0 1) : fill f X ≤ V.dim := by
  rw [fill,←moment_top]
  apply (sub_le_self _ (moment_nonneg h _)).trans
  simpa using moment_le h ⊤

/-- Fill pays for pairing with a marker through nullity there. -/
theorem pay_marker (U) (h : X.Within 0 1) :
    X.moment U ≤ fill f X + (U ⊓ f.ker).dim := by
  rw [fill,←moment_top]
  linarith only [X.supermodular_moment U f.ker,moment_le h (U ⊓ f.ker),
    moment_mono h (le_top (a:=U ⊔ f.ker))]

theorem fill_lift (X : V.Flag) : fill f X = X.lift (fun U => (f.image U).dim) := by
  rw [fill,tr,moment]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @Eq (Scale.R G) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (X.cut t)) (@Sub.dim G kx C V (cut 0 t))) (Sub.dim
     (Hom.ker f ⊓ X.cut t) - Sub.dim (Hom.ker f ⊓ cut 0 t))) (Sub.dim (Hom.image f (X.cut t)) - Sub.dim (Hom.image f (cut 0 t))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : Probe) => have q2 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); (Plot.app (@Sub.legal_dim G kx C q1) q2 :)
      have q4 := @congrArg _ (Scale.R G → Scale.R G) _ _ HSub.hSub (lift_layer X _ q3)
      have q16 := fun (q5 : Probe) => have q14 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q5.obj)) (q8 : NSA.Obj.El q6.obj → Obj.Sub V) (q9 : Plot q8) => have q10 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q6 :);
        have q11 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C V) (Hom.ker f) q6 :); have q12 := (Plot.app (Plot.app (@Sub.legal_inf G kx C q6) q10) q11 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q6) q10) (Plot.app q12 q9) :) :);
        (@plot_fun q5 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim
           (Hom.ker f ⊓ b)) q14 :)
      have q17 := @Piece.integral_sub G (density X Sub.dim q3) (density X (fun b => Sub.dim (Hom.ker f ⊓ b)) q16)
      have q18 := Eq.trans (congr q4 (lift_layer X _ q16)) (Eq.symm q17)
      have q31 := fun (q19 : Probe) => have q29 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q19.obj)) (q22 : NSA.Obj.El q20.obj → Obj.Sub V) (q23 : Plot q22) => have q24 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) W q20 :);
        have q25 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q20 :); have q26 := (Plot.app (Plot.app (@Hom.legal_image G kx C q20) q25) q24 :); have q27 := (@legal_auto _ _ _ (@Hom.instAllLegal G kx C V W) f q20 :); (Plot.app
        (Plot.app (@Sub.legal_dim G kx C q20) q24) (Plot.app (Plot.app q26 q27) q23) :) :); (@plot_fun q19 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace)
                                                                                               (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i U => Sub.dim (Hom.image f U)) q29 :)
      have q32 := congr (@congrArg _ (Scale.R G → Prop) _ _ Eq q18) (lift_layer X _ q31)
      have q35 := fun (q33 : NSA.Obj.El (fixed ℝ)) => have q34 := (@id (@Eq Prop (Piece.Layer.Rule.Goal Eq q33 ((density X Sub.dim q3 - density X (fun b => Sub.dim (Hom.ker f ⊓ b)) q16).val q33) ((density X (fun U => Sub.dim
        (Hom.image f U)) q31).val q33)) (@Eq (Scale.R G) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (X.cut q33)) (@Sub.dim G kx C V (cut 0 q33))) (Sub.dim
        (Hom.ker f ⊓ X.cut q33) - Sub.dim (Hom.ker f ⊓ cut 0 q33))) (Sub.dim (Hom.image f (X.cut q33)) - Sub.dim (Hom.image f (cut 0 q33))))) (@congrFun' _ Prop _ _ (@congrArg _ _ _ _ Eq (@Piece.sub_val G _ _ q33)) _) :);
        (Eq.mpr q34 (q0 q33) :)
      exact Eq.mpr (id q32) (Piece.Layer.both q35)); intro t)
  rw [inf_comm,inf_comm f.ker]
  linarith only [f.dim_inf_ker_add_image (X.cut t),f.dim_inf_ker_add_image ((0 : V.Flag).cut t)]

theorem fill_leak (h : X.Within 0 1) : fill f X = X.leak f 0 := by
  rw [fill_lift]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.dim (Hom.image f (X.cut t)) - Sub.dim (Hom.image f (cut 0 t)) = Sub.leak (Hom.image f (X.cut t)) (cut 0 t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q13 := fun (q1 : Probe) => have q11 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Sub V) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) W q2 :);
        have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q2 :); have q8 := (Plot.app (Plot.app (@Hom.legal_image G kx C q2) q7) q6 :); have q9 := (@legal_auto _ _ _ (@Hom.instAllLegal G kx C V W) f q2 :); (Plot.app (Plot.app
        (@Sub.legal_dim G kx C q2) q6) (Plot.app (Plot.app q8 q9) q5) :) :); (@plot_fun q1 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x =>
                                                                                Scale.instLawRWitnessInternalSpaceDyn G) (fun i U => Sub.dim (Hom.image f U)) q11 :)
      have q14 := @congrArg _ (Scale.R G → Prop) _ _ Eq (lift_layer X _ q13)
      have q17 := fun (q15 : NSA.Obj.El (fixed ℝ)) => have q16 := (@id (Piece.Layer.Rule.Goal Eq q15 ((density X (fun U => Sub.dim (Hom.image f U)) q13).val q15) ((leakDensity X f 0).val q15) = (Sub.dim (Hom.image f (X.cut q15)) - Sub.dim
        (Hom.image f (cut 0 q15)) = Sub.leak (Hom.image f (X.cut q15)) (cut 0 q15))) (@congrArg _ Prop _ _ _ (@leakDensity_val G kx C V W X f _ q15)) :); (Eq.mpr q16 (q0 q15) :)
      exact Eq.mpr (id (congr q14 (@leak_layer G kx C V W X f 0))) (Piece.Layer.both q17)); intro t)
  simp only [cut_zero]
  split
  · rw [h.low ‹_›]; simp
  · simp

end OAI.NumberTheory.EllipticRank.SAM
