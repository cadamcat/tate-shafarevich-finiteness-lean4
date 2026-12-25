-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Numbers

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain

def peel (b x : ℝˢ) := max 0 (x-|b|/2) + min 0 (x+|b|/2)

def peeling (G : Scale) (b : ℝˢ) : Curve G where
  run := peel b
  mono := by intro x y h; unfold peel; gcongr
  mod := by intros; unfold peel; (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 qi2
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q3 := |b| / 2
                                  let q4 := qi1 - q3
                                  let q5 := max 0 q4
                                  let q6 := min 0 (qi1 + q3)
                                  let q7 := q5 + q6
                                  have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                  have q12 := fun (q8 : Tropic.Good q10 false false (Tropic.Step.one q10)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                  let q14 := Tropic.Step.zero q10
                                  let q15 := Tropic.Op.sub q10 q14 q6
                                  let q16 := Tropic.Op.sub q10 q5 q14
                                  let q17 : (Tropic.Basis q10) := { base := 71, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) fun h => q7) (Tropic.fork q10 2 (fun h => qi1)
                                                                      fun h => q15)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Tropic.Op.neg q10 b) fun h => b) (Tropic.fork q10 6 (fun h => q14) (Tropic.fork q10 7 (fun h =>
                                                                      Tropic.Op.sub q10 |b| b) fun h => |b|)))) (Tropic.fork q10 12 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => Tropic.Op.sub q10 |b| (Tropic.Op.neg q10 b)) fun h => q3)
                                    (Tropic.fork q10 11 (fun h => qi1 + q3) fun h => q6)) (Tropic.fork q10 14 (Tropic.fork q10 13 (fun h => Tropic.Op.sub q10 (qi1 + q3) q6) fun h => q16) (Tropic.fork q10 15 (fun h => q5) (Tropic.fork q10 16
                                    (fun h => q4) fun h => Tropic.Op.sub q10 q5 q4)))) }
                                  have q18 := Tropic.spot_intro q10 q17 7 (Tropic.Op.sub q10 |b| b) 71 rfl rfl
                                  have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro q10 q17 5 b 71 rfl rfl) _ _ (Tropic.spot_intro q10 q17 8 (|b|) 71 rfl rfl) (Tropic.Op.subRow q10 (|b|) b)
                                  have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 9 _ 71 rfl rfl) _ _ (@Tropic.spot_intro q10 q17 4 _ 71 rfl rfl) _ _ (Tropic.spot_intro q10 q17 8
                                    (|b|) 71 rfl rfl) (@Tropic.Op.subRow q10 _ _))
                                  have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
                                  have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 4 _ 71 rfl rfl) b _ (@Tropic.spot_intro q10 _ 5 b 71 rfl rfl) q14 _ (@Tropic.spot_intro q10 _ 6 q14 71 rfl rfl)
                                    (@Tropic.Op.negRow q10 b)) _ q21
                                  have q23 := Tropic.Op.flipMul _ _ _ _ (Tropic.Op.divRow q10 (|b|) 2)
                                  have q24 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
                                  have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q17 10 q3 71 rfl rfl) _ _ (Tropic.spot_intro q10 q17 8 (|b|) 71 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q23 q24)
                                  have q26 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 qi1 _ (@Tropic.spot_intro q10 q17 2 qi1 71 rfl rfl) q3 _ (Tropic.spot_intro q10 q17 10 q3 71 rfl rfl) _ _
                                    (@Tropic.spot_intro q10 q17 11 _ 71 rfl rfl) rfl)) 4
                                  have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q25 2) _ q26
                                  have q28 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 q15 _ (@Tropic.spot_intro q10 q17 3 q15 71 rfl rfl) q6 _ (@Tropic.spot_intro q10 q17 12 q6 71 rfl rfl) q14 _
                                    (@Tropic.spot_intro q10 q17 6 q14 71 rfl rfl) (@Tropic.Op.subRow q10 q14 q6))) 4
                                  have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzTimes q10 q17 _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 13 _ 71 rfl rfl) q6 _ (@Tropic.spot_intro q10 q17 12 q6 71 rfl rfl) _ _
                                    (@Tropic.spot_intro q10 q17 11 _ 71 rfl rfl) (@Tropic.Op.subRow q10 _ q6)) 4)
                                  have q30 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
                                  have q31 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)
                                  have q32 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q10 q17 6 q14 71 rfl rfl) q31
                                  have q33 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6))) q32 3
                                  have q37 := Tropic.Lin.ofGood _ _ true q15 false _ _ q18 (Tropic.Op.maxX q10 b (Tropic.Op.neg q10 b))
                                  let q39 := Tropic.Step.two q10
                                  have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q17 3 q15 71 rfl rfl) _ _ (Tropic.spot_intro q10 q17 12 q6 71 rfl rfl) _ _ (Tropic.spot_intro q10 q17 6 q14 71 rfl rfl)
                                    (Tropic.Op.subRow q10 q14 q6)
                                  have q41 := Tropic.Lin.rzPlus _ _ _ q40 _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 q5 _ (@Tropic.spot_intro q10 q17 15 q5 71 rfl rfl) q6 _ (Tropic.spot_intro q10 q17 12 q6 71 rfl rfl) q7 _
                                    (Tropic.spot_intro q10 q17 1 q7 71 rfl rfl) rfl))
                                  have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 q16 _ (@Tropic.spot_intro q10 q17 14 q16 71 rfl rfl) q14 _ (Tropic.spot_intro q10 q17 6 q14 71 rfl rfl) q5 _
                                    (@Tropic.spot_intro q10 q17 15 q5 71 rfl rfl) (@Tropic.Op.subRow q10 q5 q14))) _ q41
                                  have q43 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q10 q17 6 q14 71 rfl rfl) rfl
                                  have q44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 6)) q43 2
                                  have q45 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q42) _ q44
                                  have q47 := Tropic.spot_intro q10 q17 0 (Tropic.Step.one q10) 71 rfl rfl
                                  have q49 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 q4 _ (@Tropic.spot_intro q10 q17 16 q4 71 rfl rfl) q3 _ (Tropic.spot_intro q10 q17 10 q3 71 rfl rfl) qi1 _
                                    (Tropic.spot_intro q10 q17 2 qi1 71 rfl rfl) (@Tropic.Op.subRow q10 qi1 q3))) 4
                                  have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q25 2) _ q49
                                  have q51 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 q16 _ (Tropic.spot_intro q10 q17 14 q16 71 rfl rfl) q14 _ (Tropic.spot_intro q10 q17 6 q14 71 rfl rfl) q5 _
                                    (@Tropic.spot_intro q10 q17 15 q5 71 rfl rfl) (@Tropic.Op.subRow q10 q5 q14))) 4
                                  have q52 := Tropic.Lin.rzPlus _ _ _ q51 _ (@Tropic.Lin.rzTimes q10 q17 _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 17 _ 71 rfl rfl) q4 _ (@Tropic.spot_intro q10 q17 16 q4 71 rfl rfl) q5 _
                                    (@Tropic.spot_intro q10 q17 15 q5 71 rfl rfl) (@Tropic.Op.subRow q10 q5 q4)) 4)
                                  have q53 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q50 _ q52)
                                  have q54 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)
                                  have q55 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q10 q17 6 q14 71 rfl rfl) q54
                                  have q56 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 6)) q55 5
                                  have q60 := Tropic.Lin.ofGood _ _ true q16 false _ _ q18 (Tropic.Op.maxX q10 b (Tropic.Op.neg q10 b))
                                  have q66 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q10 q17 9 _ 71 rfl rfl) (Tropic.Op.maxY q10 b (Tropic.Op.neg q10 b))
                                  have q89 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q10 q17 9 _ 71 rfl rfl) (Tropic.Op.maxY q10 b (Tropic.Op.neg q10 b))
                                  have q101 := Tropic.checked q10 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 71 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 3))))))) 71 rfl rfl
                                  have q103 := fun (q1 : ¬Scale.Mod G q7) => have q61 := (Tropic.Step.cmp_z q10 (Scale.v G) q7 (Tropic.Step.one q10) q1 :); have q79 := (fun (q46 : Tropic.Cmp q10 q39 q7 q16) =>
                                    have q62 := (Tropic.Op.maxComp q10 q14 q4 (Tropic.Step.cmp_link _ _ _ _ q46 q61) :); have q63 := (Tropic.Step.of_zero _ (Tropic.Op.sub q10 q5 q4) true q62 :);
                                    have q64 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q10 q17 17 _ 71 rfl rfl) q63 :); have q65 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17))) q64 4 :);
                                    have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 9)) q66 _ q65 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 7)) q60 _ q67 :); have q71 := (fun
                                    (q69 : Tropic.Good q10 true true q16) => have q70 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxX q10 q14 q4) q69 :); (Tropic.Step.cmp_link _ _ _ _ q46 q61 q70 :) :); have q73 := (fun
                                    (q48 : ¬Tropic.Promo q10 true q16 qi1) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q17 2 qi1 71 rfl rfl) q48 :); have q58 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 71 2))) q57 4 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q53) _ (Tropic.Lin.plus _ _ _ _ _ q56 _ q58) :);
                                    (Tropic.Lin.finish q10 q17 true q16 true (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.spot_intro q10 q17 14 q16 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 4)) (Tropic.Pack.spot (Nat.pow 71 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 7)) (Tropic.Pack.spot (Nat.pow 71 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 8)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 16)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.Pack.spot (Nat.pow 71 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 15))))) 4) (Tropic.Pack.times
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 17)) (Tropic.Pack.spot (Nat.pow 71 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 15)))) 4)))) (Tropic.Pack.plus (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 71 6)) 5) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))) 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 7)) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 71 9)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17))) 4)))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q68) 3 (@Tropic.checked q10 q17 _ 71 rfl rfl) q71 :) :);
                                    have q74 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73) :); have q75 := (Tropic.Step.cmp_link _ q39 _ _ q74 (Tropic.Step.cmp_link _ _ _ _ q46 q61) :);
                                    have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q17 2 qi1 71 rfl rfl) _ _ q47 qi2 q75 (Tropic.Mag.rootMark q10 (Scale.v G)) :); have q77 := (Tropic.Mag.plus _ _ _ _ q76 _
                                    (@Tropic.Mag.plus q10 q17 _ _ (@Tropic.Mag.weak q10 q17 _ q39 q7 _ (Tropic.spot_intro q10 q17 1 q7 71 rfl rfl) q16 _ (Tropic.spot_intro q10 q17 14 q16 71 rfl rfl) q46 q61 (@Tropic.Mag.twoMark q10 _)) _
                                    (@Tropic.Mag.weak q10 q17 _ q39 q16 _ (Tropic.spot_intro q10 q17 14 q16 71 rfl rfl) qi1 _ (Tropic.spot_intro q10 q17 2 qi1 71 rfl rfl) q74 (Tropic.Step.cmp_link _ _ _ _ q46 q61)
                                    (@Tropic.Mag.twoMark q10 _))) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ q47 _ _ (Tropic.spot_intro q10 q17 1 q7 71 rfl rfl) q1 q12 _ q77 (@Tropic.checked q10 q17 _ 71 rfl rfl) :);
                                    (Tropic.Mag.finish _ _ q78 :) :); have q80 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q17 14 q16 71 rfl rfl) q79 :); have q84 := (fun (q38 : ¬Tropic.Cmp q10 q39 q7 q15) =>
                                    have q81 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q17 3 q15 71 rfl rfl) q38 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 14)) q80 (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 71 3))) q81 :); (Tropic.Lin.finish q10 q17 false q7 false (Tropic.Pack.spot (Nat.pow 71 1)) (Tropic.spot_intro q10 q17 1 q7 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.Pack.spot (Nat.pow 71 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 15)))))
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6)))) (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1))))))) (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 71 6)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 3))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q82) 0
                                    (@Tropic.checked q10 q17 _ 71 rfl rfl) q61 :) :); have q85 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q84) q61 :); have q86 := (Tropic.Step.of_zero _ (Tropic.Op.sub q10
                                    (qi1 + q3) q6) true (Tropic.Op.minComp _ _ _ q85) :); have q87 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q10 q17 13 _ 71 rfl rfl) q86 :); have q88 := (Tropic.Lin.times _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 13))) q87 4 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 9)) q89 _ q88 :); have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                    (Nat.pow 71 7)) q37 _ q90 :); have q95 := (fun (q92 : Tropic.Good q10 true true q15) => have q93 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.minX q10 q14 (qi1 + q3)) q92 :); (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q84) q61 q93 :) :); have q97 := (fun (q13 : ¬Tropic.Promo q10 false q15 qi1) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                    (Tropic.spot_intro q10 q17 2 qi1 71 rfl rfl) q13 :); have q35 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 2)) q34 4 :); have q36 := (Tropic.Lin.plus _ _ _ _ _
                                    (Tropic.Lin.ofZero _ _ true q15 _ q30) _ (Tropic.Lin.plus _ _ _ _ _ q33 _ q35) :); (Tropic.Lin.finish q10 q17 true q15 true (Tropic.Pack.spot (Nat.pow 71 3)) (@Tropic.spot_intro q10 _ 3 q15 71 rfl rfl)
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 4)) (Tropic.Pack.spot (Nat.pow 71 5))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 71 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 7)) (Tropic.Pack.spot (Nat.pow 71 5))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 71 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 71 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 71 8)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 2)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 71 11))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.Pack.spot (Nat.pow 71 12)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6))))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 13)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 71 11)))) 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6))) 3) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 2)) 4)))
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 7)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 13))) 4))))
                                    (Tropic.Lin.plus _ _ _ _ _ q36 _ q91) 3 (@Tropic.checked q10 q17 _ 71 rfl rfl) q95 :) :); have q98 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q97) :);
                                    have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q17 2 qi1 71 rfl rfl) _ _ q47 qi2 (Tropic.Step.cmp_link _ q39 _ _ q98 q85) (Tropic.Mag.rootMark q10 (Scale.v G)) :);
                                    have q100 := (Tropic.Mag.plus _ _ _ _ q99 _ (@Tropic.Mag.plus q10 q17 _ _ (@Tropic.Mag.weak q10 q17 _ q39 q7 _ (Tropic.spot_intro q10 q17 1 q7 71 rfl rfl) q15 _
                                    (Tropic.spot_intro q10 q17 3 q15 71 rfl rfl) (Classical.byContradiction q84) q61 (@Tropic.Mag.twoMark q10 _)) _ (@Tropic.Mag.weak q10 q17 _ q39 q15 _ (Tropic.spot_intro q10 q17 3 q15 71 rfl rfl) qi1 _
                                    (Tropic.spot_intro q10 q17 2 qi1 71 rfl rfl) q98 q85 (@Tropic.Mag.twoMark q10 _))) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ q47 _ _
                                    (Tropic.spot_intro q10 q17 1 q7 71 rfl rfl) q1 q12 _ q100 q101 :); (Tropic.Mag.finish _ _ q102 :)
                                  exact Classical.byContradiction q103)
  legal := by unfold peel; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
    ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 0) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
    (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto (|b| / 2) J)))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => min ρ.1.2 ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 0) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ =>
    ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto (|b| / 2) J))))))

omit [Deep G] in
theorem peel_soft {p : G.R} (b) : (peeling G b).Gentle p 1 := by
  unfold peeling peel; constructor
  · intros; dsimp; (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 qi3
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 := |b| / 2
                    let q4 := qi2 - q3
                    let q5 := max 0 q4
                    let q6 := min 0 (qi1 + q3)
                    let q7 := q5 + min 0 (qi2 + q3) - (max 0 (qi1 - q3) + q6)
                    have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                    let q10 := Tropic.Step.zero q9
                    let q11 := Tropic.Op.sub q9 q5 q4
                    let q12 := Tropic.Op.sub q9 q7 (1 * (qi2 - qi1))
                    let q13 := Tropic.Op.sub q9 q10 q6
                    let q14 : (Tropic.Basis q9) := { base := 99, env := Tropic.fork q9 15 (Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => Tropic.Op.neg q9 b) fun h => b) (Tropic.fork q9 2 (fun h => q10)
                                                       fun h => Tropic.Op.sub q9 |b| b)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => |b|) fun h => Tropic.Op.sub q9 |b| (Tropic.Op.neg q9 b)) (Tropic.fork q9 6 (fun h => q3) fun h => q4)))
                                                       (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => qi2) fun h => q11) (Tropic.fork q9 10 (fun h => q5) fun h => Tropic.Op.sub q9 q10 (min 0 (qi2 + q3))))
                                                       (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => min 0 (qi2 + q3)) fun h => q5 + min 0 (qi2 + q3)) (Tropic.fork q9 14 (fun h => Tropic.Op.sub q9 (max 0 (qi1 - q3)) q10) fun h => max 0
                                                       (qi1 - q3))))) (Tropic.fork q9 23 (Tropic.fork q9 19 (Tropic.fork q9 17 (Tropic.fork q9 16 (fun h => qi1) fun h => qi1 + q3) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (qi1 + q3) q6)
                      fun h => q6)) (Tropic.fork q9 21 (Tropic.fork q9 20 (fun h => max 0 (qi1 - q3) + q6) fun h => q7) (Tropic.fork q9 22 (fun h => qi2 - qi1) fun h => 1 * (qi2 - qi1)))) (Tropic.fork q9 27 (Tropic.fork q9 25
                      (Tropic.fork q9 24 (fun h => q12) fun h => Tropic.Op.sub q9 q5 q10) (Tropic.fork q9 26 (fun h => qi2 + q3) fun h => Tropic.Op.sub q9 (qi2 + q3) (min 0 (qi2 + q3)))) (Tropic.fork q9 29 (Tropic.fork q9 28 (fun h => q13)
                      fun h => Tropic.Op.sub q9 qi1 qi2) (Tropic.fork q9 30 (fun h => qi1 - q3) fun h => Tropic.Op.sub q9 (max 0 (qi1 - q3)) (qi1 - q3))))) }
                    have q15 := Tropic.spot_intro q9 q14 0 (Tropic.Op.neg q9 b) 99 rfl rfl
                    have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q9 q14 1 b 99 rfl rfl) _ _ (Tropic.spot_intro q9 q14 2 q10 99 rfl rfl) (Tropic.Op.negRow q9 b)
                    have q17 := Tropic.spot_intro q9 q14 3 (Tropic.Op.sub q9 |b| b) 99 rfl rfl
                    have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q9 q14 1 b 99 rfl rfl) _ _ (Tropic.spot_intro q9 q14 4 (|b|) 99 rfl rfl) (Tropic.Op.subRow q9 (|b|) b)
                    have q19 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q18)
                    have q20 := Tropic.Op.flipMul _ _ _ _ (Tropic.Op.divRow q9 (|b|) 2)
                    have q21 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                    have q22 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q14 6 q3 99 rfl rfl) _ _ (Tropic.spot_intro q9 q14 4 (|b|) 99 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q20 q21)
                    have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 5 _ 99 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q9 q14 4 (|b|) 99 rfl rfl)
                      (@Tropic.Op.subRow q9 _ _))) _ (Tropic.Lin.rzTimes _ _ _ q22 2)
                    have q24 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q4 _ (@Tropic.spot_intro q9 q14 7 q4 99 rfl rfl) q3 _ (Tropic.spot_intro q9 q14 6 q3 99 rfl rfl) qi2 _
                      (@Tropic.spot_intro q9 q14 8 qi2 99 rfl rfl) (@Tropic.Op.subRow q9 qi2 q3))) 2
                    have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzTimes q9 q14 _ (@Tropic.Lin.radd q9 q14 q11 _ (@Tropic.spot_intro q9 q14 9 q11 99 rfl rfl) q4 _ (@Tropic.spot_intro q9 q14 7 q4 99 rfl rfl) q5 _
                      (@Tropic.spot_intro q9 q14 10 q5 99 rfl rfl) (@Tropic.Op.subRow q9 q5 q4)) 2)
                    have q26 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 11 _ 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 12 _ 99 rfl rfl) q10 _
                      (Tropic.spot_intro q9 q14 2 q10 99 rfl rfl) (@Tropic.Op.subRow q9 q10 _))) 2
                    have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzTimes q9 q14 _ (@Tropic.Lin.radd q9 q14 q5 _ (@Tropic.spot_intro q9 q14 10 q5 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 12 _ 99 rfl rfl) _ _
                      (@Tropic.spot_intro q9 q14 13 _ 99 rfl rfl) rfl) 2)
                    have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q23) _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27)
                    have q29 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 14 _ 99 rfl rfl) q10 _ (Tropic.spot_intro q9 q14 2 q10 99 rfl rfl) _ _
                      (@Tropic.spot_intro q9 q14 15 _ 99 rfl rfl) (@Tropic.Op.subRow q9 _ q10))) 2
                    have q30 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 qi1 _ (@Tropic.spot_intro q9 q14 16 qi1 99 rfl rfl) q3 _ (Tropic.spot_intro q9 q14 6 q3 99 rfl rfl) _ _
                      (@Tropic.spot_intro q9 q14 17 _ 99 rfl rfl) rfl)) 2
                    have q31 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 15 _ 99 rfl rfl) q6 _ (@Tropic.spot_intro q9 q14 19 q6 99 rfl rfl) _ _
                      (@Tropic.spot_intro q9 q14 20 _ 99 rfl rfl) rfl)) 2
                    have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 18 _ 99 rfl rfl) q6 _ (@Tropic.spot_intro q9 q14 19 q6 99 rfl rfl) _ _
                      (@Tropic.spot_intro q9 q14 17 _ 99 rfl rfl) (@Tropic.Op.subRow q9 _ q6)) 2) _ q31
                    have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30) _ q32
                    have q34 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q7 _ (@Tropic.spot_intro q9 q14 21 q7 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 20 _ 99 rfl rfl) _ _
                      (@Tropic.spot_intro q9 q14 13 _ 99 rfl rfl) (@Tropic.Op.subRow q9 _ _))) 2
                    have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzTimes q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 22 _ 99 rfl rfl) qi1 _ (@Tropic.spot_intro q9 q14 16 qi1 99 rfl rfl) qi2 _
                      (@Tropic.spot_intro q9 q14 8 qi2 99 rfl rfl) (@Tropic.Op.subRow q9 qi2 qi1)) 2)
                    have q36 := Tropic.spot_intro q9 q14 23 (1 * (qi2 - qi1)) 99 rfl rfl
                    have q37 := Tropic.spot_intro q9 q14 22 (qi2 - qi1) 99 rfl rfl
                    have q38 := Tropic.Op.scaleMul _ (Tropic.Step.one q9) (qi2 - qi1) (1 * (qi2 - qi1)) _ _ rfl (Tropic.Op.oneRow q9)
                    have q39 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ q36 _ _ q37 _ _ q38) 2
                    have q40 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q12 _ (@Tropic.spot_intro q9 q14 24 q12 99 rfl rfl) _ _ q36 q7 _ (@Tropic.spot_intro q9 q14 21 q7 99 rfl rfl)
                      (@Tropic.Op.subRow q9 q7 _))) 2
                    have q41 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q40)
                    have q42 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q41)
                    have q43 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
                    have q44 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q14 2 q10 99 rfl rfl) q43
                    have q45 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q42) (Tropic.Pack.spot (Nat.pow 99 2)) q44
                    have q46 := Tropic.Lin.ofGood _ _ true q12 false _ _ q17 (Tropic.Op.maxX q9 b (Tropic.Op.neg q9 b))
                    have q47 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q9 q14 5 _ 99 rfl rfl) (Tropic.Op.maxY q9 b (Tropic.Op.neg q9 b))
                    have q48 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 3)) q46 (Tropic.Pack.spot (Nat.pow 99 5)) q47
                    have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 25 _ 99 rfl rfl) q10 _ (Tropic.spot_intro q9 q14 2 q10 99 rfl rfl) q5 _ (@Tropic.spot_intro q9 q14 10 q5 99 rfl rfl)
                      (@Tropic.Op.subRow q9 q5 q10)) _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 11 _ 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 12 _ 99 rfl rfl) q10 _
                      (Tropic.spot_intro q9 q14 2 q10 99 rfl rfl) (@Tropic.Op.subRow q9 q10 _)))
                    have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q14 28 q13 99 rfl rfl) _ _ (Tropic.spot_intro q9 q14 19 q6 99 rfl rfl) _ _ (Tropic.spot_intro q9 q14 2 q10 99 rfl rfl) (Tropic.Op.subRow q9 q10 q6)
                    have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 14 _ 99 rfl rfl) q10 _ (Tropic.spot_intro q9 q14 2 q10 99 rfl rfl) _ _
                      (@Tropic.spot_intro q9 q14 15 _ 99 rfl rfl) (@Tropic.Op.subRow q9 _ q10))) _ q51
                    have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q14 q5 _ (@Tropic.spot_intro q9 q14 10 q5 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 12 _ 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 13 _ 99 rfl rfl) rfl) _ q52
                    have q54 := Tropic.Lin.radd _ _ _ _ q37 _ _ (Tropic.spot_intro q9 q14 16 qi1 99 rfl rfl) _ _ (Tropic.spot_intro q9 q14 8 qi2 99 rfl rfl) (Tropic.Op.subRow q9 qi2 qi1)
                    have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q7 _ (@Tropic.spot_intro q9 q14 21 q7 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 20 _ 99 rfl rfl) _ _
                      (@Tropic.spot_intro q9 q14 13 _ 99 rfl rfl) (@Tropic.Op.subRow q9 _ _))) _ q54
                    have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 15 _ 99 rfl rfl) q6 _ (Tropic.spot_intro q9 q14 19 q6 99 rfl rfl) _ _
                      (@Tropic.spot_intro q9 q14 20 _ 99 rfl rfl) rfl)) _ q55
                    have q57 := Tropic.spot_intro q9 q14 29 (Tropic.Op.sub q9 qi1 qi2) 99 rfl rfl
                    have q58 := Tropic.Lin.radd _ _ _ _ q57 _ _ (Tropic.spot_intro q9 q14 8 qi2 99 rfl rfl) _ _ (Tropic.spot_intro q9 q14 16 qi1 99 rfl rfl) (Tropic.Op.subRow q9 qi1 qi2)
                    have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q12 _ (Tropic.spot_intro q9 q14 24 q12 99 rfl rfl) _ _ q36 q7 _ (@Tropic.spot_intro q9 q14 21 q7 99 rfl rfl)
                      (@Tropic.Op.subRow q9 q7 _))) _ q58
                    have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q36 _ _ q37 _ _ q38) _ q59
                    have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q53) _ (Tropic.Lin.rzPlus _ _ _ q56 _ q60)
                    have q62 := Tropic.spot_intro q9 q14 25 (Tropic.Op.sub q9 q5 q10) 99 rfl rfl
                    have q64 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q9 q14 11 _ 99 rfl rfl) (Tropic.Op.minX q9 q10 (qi2 + q3))
                    let q68 := Tropic.Step.two q9
                    have q73 := Tropic.spot_intro q9 q14 26 (qi2 + q3) 99 rfl rfl
                    have q74 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q14 8 qi2 99 rfl rfl) _ _ (Tropic.spot_intro q9 q14 6 q3 99 rfl rfl) _ _ q73 rfl
                    have q75 := Tropic.Lin.rzPlus _ _ _ q74 _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 27 _ 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 12 _ 99 rfl rfl) _ _ q73
                      (@Tropic.Op.subRow q9 _ _)))
                    have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q14 _ _ q62 q10 _ (Tropic.spot_intro q9 q14 2 q10 99 rfl rfl) q5 _ (@Tropic.spot_intro q9 q14 10 q5 99 rfl rfl) (@Tropic.Op.subRow q9 q5 q10)) _ q75
                    have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 14 _ 99 rfl rfl) q10 _ (Tropic.spot_intro q9 q14 2 q10 99 rfl rfl) _ _
                      (@Tropic.spot_intro q9 q14 15 _ 99 rfl rfl) (@Tropic.Op.subRow q9 _ q10))) _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 qi1 _ (Tropic.spot_intro q9 q14 16 qi1 99 rfl rfl) q3 _
                      (Tropic.spot_intro q9 q14 6 q3 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 17 _ 99 rfl rfl) rfl))
                    have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q14 q5 _ (@Tropic.spot_intro q9 q14 10 q5 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 12 _ 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 13 _ 99 rfl rfl) rfl) _ q77
                    have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 15 _ 99 rfl rfl) q6 _ (Tropic.spot_intro q9 q14 19 q6 99 rfl rfl) _ _
                      (@Tropic.spot_intro q9 q14 20 _ 99 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q7 _ (@Tropic.spot_intro q9 q14 21 q7 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 20 _ 99 rfl rfl) _ _
                      (@Tropic.spot_intro q9 q14 13 _ 99 rfl rfl) (@Tropic.Op.subRow q9 _ _)))
                    have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 18 _ 99 rfl rfl) q6 _ (Tropic.spot_intro q9 q14 19 q6 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 17 _ 99 rfl rfl)
                      (@Tropic.Op.subRow q9 _ q6)) _ q79
                    have q81 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q36 _ _ q37 _ _ q38) _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q12 _ (Tropic.spot_intro q9 q14 24 q12 99 rfl rfl) _ _ q36 q7 _
                      (@Tropic.spot_intro q9 q14 21 q7 99 rfl rfl) (@Tropic.Op.subRow q9 q7 _)))
                    have q82 := Tropic.Lin.rzPlus _ _ _ q80 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q81)
                    have q83 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q76 _ q78) _ q82
                    have q85 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q9 q14 14 _ 99 rfl rfl) (Tropic.Op.maxX q9 q10 (qi1 - q3))
                    have q86 := Tropic.spot_intro q9 q14 18 (Tropic.Op.sub q9 (qi1 + q3) q6) 99 rfl rfl
                    have q89 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q9 q14 27 _ 99 rfl rfl) (Tropic.Op.minY q9 q10 (qi2 + q3))
                    have q99 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 qi1 qi2)) (Tropic.Op.leSub q9 qi1 qi2) qi3
                    have q107 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 11)) q64 2
                    have q108 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 14)) q85 2
                    have q110 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q14 9 q11 99 rfl rfl) _ _ (Tropic.spot_intro q9 q14 7 q4 99 rfl rfl) _ _ (Tropic.spot_intro q9 q14 10 q5 99 rfl rfl) (Tropic.Op.subRow q9 q5 q4)
                    have q111 := Tropic.Lin.rzPlus _ _ _ q110 _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 11 _ 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 12 _ 99 rfl rfl) q10 _
                      (Tropic.spot_intro q9 q14 2 q10 99 rfl rfl) (@Tropic.Op.subRow q9 q10 _)))
                    have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q4 _ (@Tropic.spot_intro q9 q14 7 q4 99 rfl rfl) q3 _ (Tropic.spot_intro q9 q14 6 q3 99 rfl rfl) qi2 _
                      (Tropic.spot_intro q9 q14 8 qi2 99 rfl rfl) (@Tropic.Op.subRow q9 qi2 q3))) _ q111
                    have q113 := Tropic.spot_intro q9 q14 30 (qi1 - q3) 99 rfl rfl
                    have q114 := Tropic.Lin.radd _ _ _ _ q113 _ _ (Tropic.spot_intro q9 q14 6 q3 99 rfl rfl) _ _ (Tropic.spot_intro q9 q14 16 qi1 99 rfl rfl) (Tropic.Op.subRow q9 qi1 q3)
                    have q115 := Tropic.Lin.rzPlus _ _ _ q114 _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 31 _ 99 rfl rfl) _ _ q113 _ _ (@Tropic.spot_intro q9 q14 15 _ 99 rfl rfl)
                      (@Tropic.Op.subRow q9 _ _)))
                    have q116 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q14 q5 _ (Tropic.spot_intro q9 q14 10 q5 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 12 _ 99 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 13 _ 99 rfl rfl) rfl) _ q115
                    have q117 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q112 _ q116) _ (@Tropic.Lin.rzPlus q9 q14 _ (@Tropic.Lin.rzPlus q9 q14 _ q51 _ q79) _ (Tropic.Lin.rzPlus _ _ _ q54 _ q81))
                    have q124 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q9 q14 31 _ 99 rfl rfl) (Tropic.Op.maxY q9 q10 (qi1 - q3))
                    have q135 := fun (q1 : ¬q7 ≤ 1 * (qi2 - qi1)) => have q71 := (fun (q69 : Tropic.Good q9 false false q12) => have q70 := (@Iff.mpr _ (Tropic.Good q9 true true q12) (Tropic.Op.leSub q9 q7 (1 * (qi2 - qi1)))
                      (Tropic.Step.of_zero _ _ true q69) :); (q1 q70 :) :); have q93 := (fun (q91 : Tropic.Good q9 true true q12) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q9 q7 (1 * (qi2 - qi1))) q91) :); have q103 := (fun
                      (q49 : Tropic.Good q9 false false (Tropic.Op.sub q9 q5 q10)) => have q63 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q62 (Tropic.Step.of_zero _ _ true q49) :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 99 25))) q63 (Tropic.Pack.spot (Nat.pow 99 11)) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q61) _ q65 :); have q84 := (Tropic.Lin.plus _ _ _ _ _
                      (Tropic.Lin.ofZero _ _ true q12 _ q83) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 25))) q63 :); have q95 := (fun (q72 : ¬Tropic.Good q9 false false q13) => have q87 := (Tropic.Step.of_zero _ (Tropic.Op.sub q9
                      (qi1 + q3) q6) true (Tropic.Op.minComp _ _ _ q72) :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 14)) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 18)))
                      (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q86 q87) :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 27)) q89 _ q88 :); (Tropic.Lin.finish q9 q14 true q12 true (Tropic.Pack.spot (Nat.pow 99 24))
                      (Tropic.spot_intro q9 q14 24 q12 99 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 25))
                      (Tropic.Pack.spot (Nat.pow 99 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 8)) (Tropic.Pack.spot (Nat.pow 99 6)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 27)) (Tropic.Pack.spot (Nat.pow 99 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 99 26))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 10)) (Tropic.Pack.spot (Nat.pow 99 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 13))))
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 14)) (Tropic.Pack.spot (Nat.pow 99 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 15))))) (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 16)) (Tropic.Pack.spot (Nat.pow 99 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 17)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 18)) (Tropic.Pack.spot (Nat.pow 99 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 99 15)) (Tropic.Pack.spot (Nat.pow 99 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 21))
                      (Tropic.Pack.spot (Nat.pow 99 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 22)) (Tropic.Pack.spot (Nat.pow 99 16)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                      (Nat.pow 99 22)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 24)) (Tropic.Pack.spot (Nat.pow 99 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 21)))))))))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 27)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 18))))))
                      (Tropic.Lin.plus _ _ _ _ _ q84 _ q90) 0 (@Tropic.checked q9 q14 _ 99 rfl rfl) q93 :) :); have q97 := (fun (q67 : Tropic.Cmp q9 q68 q12 q13) => Tropic.Step.cmp_link _ _ _ _ q67 q71 (Classical.byContradiction q95) :);
                      have q98 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q14 28 q13 99 rfl rfl) q97 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 28))) q98 (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 99 29))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q57 q99) :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 14)) q85 _ q100 :); (Tropic.Lin.finish q9 q14 true q12 true
                      (Tropic.Pack.spot (Nat.pow 99 24)) (Tropic.spot_intro q9 q14 24 q12 99 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 99 25)) (Tropic.Pack.spot (Nat.pow 99 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 11))
                      (Tropic.Pack.spot (Nat.pow 99 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 10)) (Tropic.Pack.spot (Nat.pow 99 12)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 14)) (Tropic.Pack.spot (Nat.pow 99 2))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 99 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 28)) (Tropic.Pack.spot (Nat.pow 99 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 2)))))))
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 15)) (Tropic.Pack.spot (Nat.pow 99 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 20)))))
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 21)) (Tropic.Pack.spot (Nat.pow 99 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 13))))) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 22)) (Tropic.Pack.spot (Nat.pow 99 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                      (Nat.pow 99 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 22)) 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 24))
                      (Tropic.Pack.spot (Nat.pow 99 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 29)) (Tropic.Pack.spot (Nat.pow 99 8))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 99 16)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 25))) (Tropic.Pack.spot (Nat.pow 99 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 14))
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 29)))))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q101) 0 (@Tropic.checked q9 q14 _ 99 rfl rfl) q93 :) :);
                      have q104 := (Tropic.Step.of_zero _ q11 true (Tropic.Op.maxComp q9 q10 q4 q103) :); have q105 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q14 9 q11 99 rfl rfl) q104 :);
                      have q106 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 9))) q105 2 :); have q120 := (fun (q118 : Tropic.Cmp q9 q68 q12 q11) => Tropic.Step.cmp_link _ _ _ _ q118 q71
                      (Tropic.Op.maxComp q9 q10 q4 q103) :); have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q14 9 q11 99 rfl rfl) q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ _
                      (Tropic.Lin.ofZero _ _ true q12 _ q117) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 9))) q121 :); have q128 := (fun (q109 : ¬Tropic.Cmp q9 q68 q12 q13) => have q123 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                      (Tropic.spot_intro q9 q14 28 q13 99 rfl rfl) q109 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 31)) q124 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 28))) q123 :);
                      have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 11)) q64 _ q125 :); (Tropic.Lin.finish q9 q14 true q12 true (Tropic.Pack.spot (Nat.pow 99 24)) (Tropic.spot_intro q9 q14 24 q12 99 rfl rfl)
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 7)) (Tropic.Pack.spot (Nat.pow 99 6)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 9)) (Tropic.Pack.spot (Nat.pow 99 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 99 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 11)) (Tropic.Pack.spot (Nat.pow 99 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 2))))))) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 10)) (Tropic.Pack.spot (Nat.pow 99 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 99 30)) (Tropic.Pack.spot (Nat.pow 99 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 31))
                      (Tropic.Pack.spot (Nat.pow 99 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 15)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 28))
                      (Tropic.Pack.spot (Nat.pow 99 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 15)) (Tropic.Pack.spot
                      (Nat.pow 99 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 21)) (Tropic.Pack.spot (Nat.pow 99 20))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 99 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 22)) (Tropic.Pack.spot (Nat.pow 99 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 8))))
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 22)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 24)) (Tropic.Pack.spot (Nat.pow 99 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 21))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 9))))
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 11)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 31)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 28)))))) (Tropic.Lin.plus _ _ _ _ _ q122 _ q126) 0
                      (@Tropic.checked q9 q14 _ 99 rfl rfl) q93 :) :); have q129 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) q71 :); have q130 := (Tropic.Step.of_zero _ (Tropic.Op.sub q9 (qi1 + q3) q6) true
                      (Tropic.Op.minComp _ _ _ q129) :); have q131 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 18))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q86 q130) 2 :); have q132 := (Tropic.Lin.plus _ _ _ _ _
                      (Tropic.Lin.plus _ _ _ _ _ q106 _ q107) _ (Tropic.Lin.plus _ _ _ _ _ q108 _ q131) :); have q133 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q45 _ q48) _ q132 :);
                      (Tropic.Lin.finish q9 q14 true q12 true (Tropic.Pack.spot (Nat.pow 99 24)) (@Tropic.spot_intro _ _ 24 _ 99 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 0)) (Tropic.Pack.spot (Nat.pow 99 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 2)))) (Tropic.Pack.swap
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 3)) (Tropic.Pack.spot (Nat.pow 99 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 5)) (Tropic.Pack.spot (Nat.pow 99 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 4))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                         (Nat.pow 99 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 4)) 1))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 99 7)) (Tropic.Pack.spot (Nat.pow 99 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 8))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 9))
                         (Tropic.Pack.spot (Nat.pow 99 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 10)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 99 11)) (Tropic.Pack.spot (Nat.pow 99 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 2))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 10))
                         (Tropic.Pack.spot (Nat.pow 99 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 13)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 14)) (Tropic.Pack.spot (Nat.pow 99 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 15))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 16)) (Tropic.Pack.spot (Nat.pow 99 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 17))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 18)) (Tropic.Pack.spot (Nat.pow 99 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 17)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 15)) (Tropic.Pack.spot (Nat.pow 99 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 20))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 21)) (Tropic.Pack.spot (Nat.pow 99 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 13))))) 2) (Tropic.Pack.times
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 22)) (Tropic.Pack.spot (Nat.pow 99 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 8)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 22)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 24)) (Tropic.Pack.spot (Nat.pow 99 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 21))))) 2))))) (Tropic.Pack.spot (Nat.pow 99 2))) (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 99 3)) (Tropic.Pack.spot (Nat.pow 99 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 9))) 2) (Tropic.Pack.times
                         (Tropic.Pack.spot (Nat.pow 99 11)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 14)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 18))) 2)))) q133 1
                         (@Tropic.checked q9 q14 _ 99 rfl rfl) q93 :)
                    exact Classical.byContradiction q135)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Step.one q3
     let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
     have q7 := fun (q1 : ¬Grow (Scale.R.val p) 1 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3 (Scale.R.val p) q4 q4 q1) _
       (Tropic.Mag.zero q3 q5 (Scale.R.val p)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
     exact Classical.byContradiction q7)
  · dsimp; (set_option backward.isDefEq.respectTransparency false in
            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            let q3 := |b| / 2
            let q4 := max 0 (0 - q3)
            let q5 := min 0 (0 + q3)
            let q6 := q4 + q5
            have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
            let q9 := Tropic.Step.zero q8
            let q10 := Tropic.Op.sub q8 q4 q9
            let q11 := Tropic.Op.sub q8 q9 q5
            let q12 : (Tropic.Basis q8) := { base := 63, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => 0 - q3) fun h => q3) (Tropic.fork q8 2 (fun h => q9) fun h => q10)) (Tropic.fork q8 5
                                               (Tropic.fork q8 4 (fun h => q4) fun h => Tropic.Op.sub q8 q4 (0 - q3)) (Tropic.fork q8 6 (fun h => 0 + q3) fun h => q11))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q5)
              fun h => Tropic.Op.sub q8 (0 + q3) q5) (Tropic.fork q8 10 (fun h => Tropic.Op.neg q8 b) fun h => b)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Tropic.Op.sub q8 |b| b) fun h => |b|) (Tropic.fork q8 14 (fun h =>
              Tropic.Op.sub q8 |b| (Tropic.Op.neg q8 b)) fun h => q6))) }
            have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 3 q10 63 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q9 63 rfl rfl) _ _ (Tropic.spot_intro q8 q12 4 q4 63 rfl rfl) (Tropic.Op.subRow q8 q4 q9)
            have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 5 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 0 _ 63 rfl rfl) q4 _ (Tropic.spot_intro q8 q12 4 q4 63 rfl rfl)
              (@Tropic.Op.subRow q8 q4 _))
            have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 0 (0 - q3) 63 rfl rfl) _ _ (Tropic.spot_intro q8 q12 1 q3 63 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q9 63 rfl rfl) (Tropic.Op.subRow q8 q9 q3)
            have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
            have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q11 _ (@Tropic.spot_intro q8 q12 7 q11 63 rfl rfl) q5 _ (@Tropic.spot_intro q8 q12 8 q5 63 rfl rfl) q9 _
              (Tropic.spot_intro q8 q12 2 q9 63 rfl rfl) (@Tropic.Op.subRow q8 q9 q5))) _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 9 _ 63 rfl rfl) q5 _ (@Tropic.spot_intro q8 q12 8 q5 63 rfl rfl) _ _
              (@Tropic.spot_intro q8 q12 6 _ 63 rfl rfl) (@Tropic.Op.subRow q8 _ q5))
            have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q9 _ (Tropic.spot_intro q8 q12 2 q9 63 rfl rfl) q3 _ (Tropic.spot_intro q8 q12 1 q3 63 rfl rfl) _ _
              (@Tropic.spot_intro q8 q12 6 _ 63 rfl rfl) rfl)) _ q17
            have q19 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
            have q21 := Tropic.spot_intro q8 q12 10 (Tropic.Op.neg q8 b) 63 rfl rfl
            have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q8 q12 11 b 63 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q9 63 rfl rfl) (Tropic.Op.negRow q8 b)
            have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 12 _ 63 rfl rfl) b _ (Tropic.spot_intro q8 q12 11 b 63 rfl rfl) _ _
              (@Tropic.spot_intro q8 q12 13 _ 63 rfl rfl) (@Tropic.Op.subRow q8 _ b))) _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 14 _ 63 rfl rfl) _ _ q21 _ _
              (@Tropic.spot_intro q8 q12 13 _ 63 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
            have q24 := Tropic.Op.flipMul _ _ _ _ (Tropic.Op.divRow q8 (|b|) 2)
            have q25 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
            have q26 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q12 1 q3 63 rfl rfl) _ _ (Tropic.spot_intro q8 q12 13 (|b|) 63 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q24 q25)
            have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q26 2) _ (@Tropic.Lin.rzTimes q8 q12 _ (@Tropic.Lin.rzNeg q8 q12 _ q15) 4)
            have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q12 _ (@Tropic.Lin.rzNeg q8 q12 _ q13) 4) _ (@Tropic.Lin.rzTimes q8 q12 _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 5 _ 63 rfl rfl) _ _
              (Tropic.spot_intro q8 q12 0 (0 - q3) 63 rfl rfl) q4 _ (Tropic.spot_intro q8 q12 4 q4 63 rfl rfl) (@Tropic.Op.subRow q8 q4 _)) 4)
            have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
            have q30 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9)
            have q31 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q12 2 q9 63 rfl rfl) q30
            have q32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q29) (Tropic.Pack.spot (Nat.pow 63 2)) q31
            have q33 := Tropic.spot_intro q8 q12 12 (Tropic.Op.sub q8 |b| b) 63 rfl rfl
            have q34 := Tropic.Lin.ofGood _ _ true q10 false _ _ q33 (Tropic.Op.maxX q8 b (Tropic.Op.neg q8 b))
            have q35 := Tropic.spot_intro q8 q12 5 (Tropic.Op.sub q8 q4 (0 - q3)) 63 rfl rfl
            have q38 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q8 q12 14 _ 63 rfl rfl) (Tropic.Op.maxY q8 b (Tropic.Op.neg q8 b))
            have q45 := fun (q20 : ¬Tropic.Good q8 false false q10) => have q36 := (Tropic.Step.of_zero _ (Tropic.Op.sub q8 q4 (0 - q3)) true (Tropic.Op.maxComp q8 q9 (0 - q3) q20) :); have q37 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 63 5))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q35 q36) 4 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 14)) q38 _ q37 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
              (Nat.pow 63 12)) q34 _ q39 :); have q43 := (fun (q41 : Tropic.Good q8 true true q10) => have q42 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxX q8 q9 (0 - q3)) q41 :); (q20 q42 :) :);
              (Tropic.Lin.finish q8 q12 true q10 true (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.spot_intro q8 q12 3 q10 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 63 12)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot
                 (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 1)) 2) (Tropic.Pack.swap
                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 13)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 63 2))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 2))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 63 4))))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4)))) 4))))
                 (Tropic.Pack.spot (Nat.pow 63 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))) 4))))
                 (Tropic.Lin.plus _ _ _ _ _ q32 _ q40) 3 (@Tropic.checked q8 q12 _ 63 rfl rfl) q43 :)
            have q46 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q45)
            have q47 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q12 3 q10 63 rfl rfl) q46
            have q48 := Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) q47
            let q50 := Tropic.Step.two q8
            have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 4 q4 63 rfl rfl) _ _ (Tropic.spot_intro q8 q12 8 q5 63 rfl rfl) _ _ (Tropic.spot_intro q8 q12 15 q6 63 rfl rfl) rfl
            have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q11 _ (@Tropic.spot_intro q8 q12 7 q11 63 rfl rfl) q5 _ (@Tropic.spot_intro q8 q12 8 q5 63 rfl rfl) q9 _
              (Tropic.spot_intro q8 q12 2 q9 63 rfl rfl) (@Tropic.Op.subRow q8 q9 q5))) _ q51
            have q53 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q52)
            have q54 := Tropic.Lin.ofGood _ _ false q6 true _ _ (Tropic.spot_intro q8 q12 2 q9 63 rfl rfl) rfl
            have q55 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))) q54 2
            have q69 := Tropic.Lin.ofGood _ _ true q11 false _ _ q35 (Tropic.Op.maxY q8 q9 (0 - q3))
            have q76 := fun (q1 : ¬Grow (Scale.R.val p) q6 1) => have q57 := (Tropic.Step.cmp_z q8 (Scale.R.val p) q6 (Tropic.Step.one q8) q1 :); have q59 := (fun (q56 : Tropic.Cmp q8 q50 q6 q10) => Tropic.Step.cmp_link _ _ _ _ q56 q57
              (Classical.byContradiction q45) :); have q60 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q12 3 q10 63 rfl rfl) q59 :); have q65 := (fun (q49 : ¬Tropic.Cmp q8 q50 q6 q11) =>
              have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q12 7 q11 63 rfl rfl) q49 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) q60 (Tropic.Pack.spot
              (Nat.pow 63 7)) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q53 _ q55) _ q62 :); (Tropic.Lin.finish q8 q12 false q6 true (Tropic.Pack.spot (Nat.pow 63 15))
              (Tropic.spot_intro q8 q12 15 q6 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 2))) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 63 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 63 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 4)) (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15)))))) (Tropic.Pack.times (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 63 2))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) (Tropic.Pack.spot (Nat.pow 63 7)))) q63 0 (@Tropic.checked q8 q12 _ 63 rfl rfl) q57 :) :);
              have q66 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q57 :); have q67 := (Tropic.Step.of_zero _ (Tropic.Op.sub q8 (0 + q3) q5) true (Tropic.Op.minComp _ _ _ q66) :);
              have q68 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q8 q12 9 _ 63 rfl rfl) q67 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 5)) q69 (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 63 9))) q68 :); have q74 := (fun (q71 : Tropic.Good q8 true true q11) => have q72 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.minX q8 q9 (0 + q3)) q71 :); (Tropic.Step.cmp_link _ _ _ _
              (Classical.byContradiction q65) q57 q72 :) :); (Tropic.Lin.finish q8 q12 true q11 true (Tropic.Pack.spot (Nat.pow 63 7)) (@Tropic.spot_intro _ _ 7 _ 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))))
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4))))
                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 63 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.spot (Nat.pow 63 1)))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 7))
                                                                (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 9))
                                                                (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q70) 0 (@Tropic.checked q8 q12 _ 63 rfl rfl) q74 :)
            exact Classical.byContradiction q76)

theorem peel_square {b x : ℝˢ} (n : 0 ≤ b) (h : b ≤ |x|) :
    x^2 ≤ 4 * peel b x ^ 2 := by unfold peel; (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := fixed ℝ
                                               let q3 := x ^ 2
                                               have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                               have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q6 := |b| / 2
                                               let q7 := x - q6
                                               let q8 := max 0 q7
                                               let q9 := x + q6
                                               let q10 := min 0 q9
                                               let q11 := q8 + q10
                                               let q12 := q11 ^ 2
                                               let q13 := 4 * q12
                                               have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q15 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
                                               have q16 := Tropic.Op.flipMul _ _ _ _ (Tropic.Op.divRow q15 (|b|) 2)
                                               have q17 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q15 2)
                                               let q18 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (|b|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                               have q19 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q18
                                               have q20 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q19 rfl
                                               let q21 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q18
                                               let q22 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q18
                                               have q23 := Tropic.X.NF.scale q15 (|b|) q6 q21 q22 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q16 q17) (Tropic.X.NF.atom q15 (|b|)) q20
                                               let q24 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                               let q25 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q24
                                               have q26 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q25 q22
                                               have q27 := Tropic.X.NF.add q15 x q6 q9 q25 q22 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q22 q25) rfl (Tropic.X.NF.atom q15 x) q23 q26
                                               have q28 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q22 q25
                                               have q29 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q25
                                               let q30 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                               have q31 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q32 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q31 q29
                                               have q33 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q32 q28
                                               have q34 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q9 q10) q27 (Tropic.X.NF.atom q15 q10) q33
                                               have q35 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) x _ _ _ 1 q19
                                               have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q35 rfl
                                               have q37 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                               have q38 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) x _ _ _ 1 1 q37
                                               have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                                               have q40 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q30
                                               have q41 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) x _ _ _ 1 q40
                                               have q42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q41 rfl
                                               let q43 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) x (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                               let q44 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q43
                                               let q45 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) x (nat_lit 1) q30
                                               let q46 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q45
                                               have q47 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q44 q46
                                               have q48 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q39 q42 q47
                                               let q49 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) x (nat_lit 1) q18
                                               let q50 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q49
                                               let q51 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q44 q46
                                               have q52 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q50 q51
                                               have q53 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q36 q48 q52
                                               let q54 := Tropic.Op.sub q15 q9 q10
                                               let q55 := Tropic.Op.mul q15 x q54
                                               have q56 := Tropic.X.NF.mul _ x _ q55 _ _ _ rfl (Tropic.X.NF.atom q15 x) q34 q53
                                               let q59 := Tropic.Op.sub q15 b |x|
                                               let q60 := Tropic.Op.mul q15 x q59
                                               let q62 := Tropic.Step.two q15
                                               let q63 := Tropic.Op.sub q15 q3 q13
                                               have q64 := Tropic.X.NF.mul _ x x q3 _ _ _ (Tropic.Op.powTwo q15 x) (Tropic.X.NF.atom q15 x) (Tropic.X.NF.atom q15 x) q39
                                               have q66 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q67 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q30
                                               have q68 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) q8 _ _ _ 1 q67
                                               have q69 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                                               have q70 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q10 _ _ _ 1 1 q37
                                               have q71 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                                               let q72 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q8 (nat_lit 1) q30
                                               let q73 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q72
                                               let q74 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q10 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                               let q75 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q74
                                               have q76 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q73 q75
                                               have q77 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q69 q71 q76
                                               have q78 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q8 _ _ _ 1 1 q37
                                               have q79 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
                                               have q80 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q8 _ _ _ 1 q40
                                               have q81 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 rfl
                                               let q82 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q8 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                               let q83 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q82
                                               have q84 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q83 q73
                                               have q85 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q79 q81 q84
                                               have q86 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q72 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                               have q87 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q83 q75
                                               let q88 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q72
                                               let q89 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q83 q75
                                               have q90 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q88 q89
                                               have q91 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q86 q87 q90
                                               have q92 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q85 q77 q91
                                               let q93 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q8 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                               let q94 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q93
                                               let q95 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q30
                                               have q96 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q94 q95
                                               let q97 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q94 q95
                                               have q98 := Tropic.X.NF.add q15 q8 q10 q11 q94 q95 q97 (@Eq.refl (NSA.Obj.El q2) q11) (Tropic.X.NF.atom q15 q8) (Tropic.X.NF.atom q15 q10) q96
                                               have q99 := Tropic.X.NF.mul _ q11 q11 q12 _ _ _ (Tropic.Op.powTwo q15 q11) q98 q98 q92
                                               have q100 := Tropic.Step.square q15 q11 q12 (Tropic.Op.powTwo q15 q11)
                                               let q101 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q88 q89
                                               have q102 := Tropic.X.D.good q15 true q63 false q12 q101 q99 q100
                                               have q103 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q72
                                               have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q103 rfl
                                               have q105 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q82
                                               have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q105 (@Eq.refl Bool true)
                                               have q107 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q74
                                               have q108 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q107 (@Eq.refl Bool true)
                                               let q109 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨4, 0, 0⟩) q82
                                               let q110 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨4, 0, 0⟩) q74
                                               have q111 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q109 q110
                                               have q112 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q106 q108 q111
                                               let q113 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨8, 0, 0⟩) q72
                                               let q114 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q109 q110
                                               have q115 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q113 q114
                                               have q116 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q104 q112 q115
                                               let q117 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q43
                                               let q118 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q113 q114
                                               have q119 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q118
                                               have q121 := Tropic.Op.scaleMul q15 4 q12 q13 1 4 rfl (Tropic.Op.castRow q15 4)
                                               have q122 := Tropic.X.NF.scale q15 q12 q13 q101 q118 0 4 3 0 rfl q121 q99 q116
                                               have q123 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q44
                                               have q124 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q72 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                               have q125 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                               have q126 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q82 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                               have q127 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q74 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                               have q128 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 4, 0⟩) q82) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) (⟨0, 4, 0⟩) q74) q109 q110 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z
                                                 (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q126 q127 q125
                                               have q129 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q124 q128 q125
                                               have q130 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q129 q123
                                               have q131 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q3 q13) q64 q122 q130
                                               have q132 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q133 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q72 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                               have q134 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q82 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                               have q135 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q74 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                               have q136 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q109 q110 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 4, 0⟩) q82) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) (⟨0, 4, 0⟩) q74) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) q134 q135 q125
                                               have q137 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q133 q136 q125
                                               have q138 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q132 q137 q125
                                               have q144 := Tropic.Step.square q15 x q3 (Tropic.Op.powTwo q15 x)
                                               have q145 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q18 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                               have q146 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q25
                                               have q147 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q145 q146
                                               have q148 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 x q6) (Tropic.X.NF.atom q15 x) q23 q147
                                               have q149 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q18 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                               have q150 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q151 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q94
                                               have q152 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q150 q151
                                               have q153 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q149 q152 q151
                                               have q154 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q8 q7) (Tropic.X.NF.atom q15 q8) q148 q153
                                               have q155 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q38 rfl
                                               have q156 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q93
                                               have q157 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) x _ _ _ 1 q156
                                               have q158 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q157 rfl
                                               let q159 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) x (nat_lit 1) q93
                                               let q160 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q159
                                               have q161 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q160
                                               have q162 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q155 q158 q161
                                               let q163 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q160
                                               have q164 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q50 q163
                                               have q165 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q36 q162 q164
                                               let q166 := Tropic.Op.sub q15 q8 q7
                                               let q167 := Tropic.Op.mul q15 x q166
                                               have q168 := Tropic.X.NF.mul _ x _ q167 _ _ _ rfl (Tropic.X.NF.atom q15 x) q154 q165
                                               let q175 := Tropic.Op.sub q15 |b| b
                                               let q177 := Tropic.Step.zero q15
                                               have q181 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q49
                                               have q182 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q181 rfl
                                               have q183 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q43
                                               have q184 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q183 rfl
                                               have q185 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q45
                                               have q186 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q185 (@Eq.refl Bool true)
                                               let q187 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q43
                                               let q188 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q45
                                               have q189 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q187 q188
                                               have q190 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q184 q186 q189
                                               let q191 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q49
                                               have q192 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q187 q188) q191
                                               have q193 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q190 q182 q192
                                               let q195 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (|x|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                               have q196 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q195
                                               have q197 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) x _ _ _ 1 q196
                                               have q198 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q197 rfl
                                               let q199 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) x (nat_lit 1) q195
                                               let q200 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q199
                                               have q201 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q200 q44
                                               have q202 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q198 q39 q201
                                               let q203 := Tropic.Op.neg q15 x
                                               let q204 := Tropic.Op.sub q15 |x| q203
                                               let q205 := Tropic.Op.mul q15 x q204
                                               have q206 := Tropic.X.NF.sub _ q177 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) _ _ (Tropic.Op.negRow q15 x) rfl (Tropic.X.NF.atom q15 x) q150
                                               have q207 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q208 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q195)
                                               have q209 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q207 q208
                                               have q210 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 (|x|) q203) (Tropic.X.NF.atom q15 (|x|)) q206 q209
                                               have q211 := Tropic.X.NF.mul _ x _ q205 _ _ _ (@Eq.refl (NSA.Obj.El q2) q205) (Tropic.X.NF.atom q15 x) q210 q202
                                               let q213 := Tropic.Op.sub q15 |x| x
                                               have q214 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q150 q208
                                               have q215 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 (|x|) x) (Tropic.X.NF.atom q15 (|x|)) (Tropic.X.NF.atom q15 x) q214
                                               have q216 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q196 rfl
                                               have q217 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q24
                                               have q218 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q217 rfl
                                               have q219 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q195) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q24)
                                               have q220 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q216 q218 q219
                                               have q222 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q195 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                               have q223 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q24 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                               have q224 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q222 q223 q146
                                               have q225 := Tropic.X.D.good _ true x false _ _ q210 (Tropic.Op.maxY q15 x q203)
                                               have q226 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q196 rfl
                                               have q227 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q217 rfl
                                               have q228 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q195) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q24)
                                               have q229 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q226 q227 q228
                                               have q237 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) q183 rfl
                                               have q238 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q199
                                               have q239 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) q238 rfl
                                               let q240 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨5, 0, 0⟩) q199
                                               have q241 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨5, 0, 0⟩) q43) q240
                                               have q242 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q237 q239 q241
                                               have q243 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q191 q240
                                               have q244 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q43 (⟨0, 2, 0⟩) (⟨5, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                               have q245 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨3, 0, 0⟩) q43) q188
                                               have q246 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q187 q188 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨5, 0, 0⟩) q43) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) (⟨3, 0, 0⟩) q43) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨3, 0, 0⟩) q43) q188) q244 q245
                                               have q247 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15)
                                                 (⟨3, 0, 0⟩) q43) q188) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q240 q191)
                                               have q248 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q246 q243 q247
                                               have q250 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) (|b|) _ _ _ 1 q196
                                               have q251 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q250 rfl
                                               have q252 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q18
                                               have q253 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) x _ _ _ 1 q252
                                               have q254 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q253 rfl
                                               let q255 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (|b|) (nat_lit 1) q195
                                               let q256 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q255
                                               have q257 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q256 q50
                                               have q258 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q251 q254 q257
                                               have q259 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 rfl
                                               have q260 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q93
                                               have q261 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) x _ _ _ 1 q260
                                               have q262 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q261 rfl
                                               let q263 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q24
                                               have q264 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q263 q94 q25 q117 q160 q163 q259 q262 q161
                                               have q265 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q197 rfl
                                               have q266 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q8 _ _ _ 1 q196
                                               have q267 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q266 rfl
                                               let q268 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q199
                                               let q269 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q8 (nat_lit 1) q195
                                               let q270 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q269
                                               have q271 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q268 q270
                                               have q272 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q265 q267 q271
                                               let q273 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q270 q268
                                               have q274 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q273 q163
                                               have q275 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q272 q264 q274
                                               have q276 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q50 q273
                                               have q277 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q256 q117
                                               let q278 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q256
                                               have q279 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q278 q160
                                               have q280 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q277 q279
                                               have q281 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q278 q160) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q273 q50)
                                               have q282 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q280 q276 q281
                                               have q283 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q258 q275 q282
                                               have q284 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q15 q166 q204)
                                               have q285 := Tropic.Step.prod_sign _ _ _ _ q284 false false (Tropic.Op.maxY q15 q177 q7) (Tropic.Op.maxY q15 x q203)
                                               have q286 := Tropic.X.D.good _ _ q63 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q154 q210 q283) q285
                                               have q287 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q159
                                               have q288 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q287 (@Eq.refl Bool true)
                                               have q289 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q183 rfl
                                               have q290 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q255
                                               have q291 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q290 rfl
                                               let q292 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q255
                                               have q293 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q187 q292
                                               have q294 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q289 q291 q293
                                               let q295 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q187 q292
                                               let q296 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q159
                                               have q297 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q295 q296
                                               have q298 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q294 q288 q297
                                               have q299 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q181 rfl
                                               have q300 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q269
                                               have q301 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q300 (@Eq.refl Bool true)
                                               have q302 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q238 rfl
                                               let q303 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q269
                                               let q304 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q199
                                               have q305 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q303 q304
                                               have q306 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q301 q302 q305
                                               let q307 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q303 q304
                                               let q308 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q49
                                               have q309 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q307 q308
                                               have q310 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q306 q299 q309
                                               have q311 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q295 q296) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q307 q308)
                                               have q312 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q298 q310 q311
                                               have q313 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q10 _ _ _ 1 q196
                                               have q314 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q313 rfl
                                               let q315 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q10 (nat_lit 1) q195
                                               let q316 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q315
                                               have q317 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q200 q316
                                               have q318 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q198 q314 q317
                                               have q319 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) x _ _ _ 1 q67
                                               have q320 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q319 rfl
                                               have q321 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q25 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q30) q25 q44 q46 q51 q39 q320 q47
                                               let q322 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q316 q200
                                               have q323 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q322 q51
                                               have q324 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q318 q321 q323
                                               have q325 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q50 q322
                                               have q326 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q256 q44
                                               let q327 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q44 q256
                                               have q328 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q327 q46
                                               have q329 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q326 q328
                                               have q330 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q327 q46) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q322 q50)
                                               have q331 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q329 q325 q330
                                               have q332 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q258 q324 q331
                                               have q335 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q315
                                               have q336 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q335 (@Eq.refl Bool true)
                                               have q337 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q238 rfl
                                               let q338 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q315
                                               have q339 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q338 q304
                                               have q340 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q336 q337 q339
                                               let q341 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q338 q304
                                               have q342 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q341 q191
                                               have q343 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q340 q182 q342
                                               have q344 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q290 rfl
                                               let q345 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q255
                                               have q346 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q187 q345
                                               have q347 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q184 q344 q346
                                               let q348 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q187 q345
                                               have q349 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q348 q188
                                               have q350 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q347 q186 q349
                                               have q351 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q348 q188) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q341 q191)
                                               have q352 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q350 q343 q351
                                               have q353 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q43 (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
                                               have q354 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q255 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               let q355 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 4, 0⟩) q43
                                               have q356 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q355
                                               have q357 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q353 q354 q356
                                               have q358 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q296 q188
                                               let q359 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q296 q188
                                               have q360 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q355 q359
                                               have q361 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q357 q358 q360
                                               have q362 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q363 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q303 q338
                                               have q364 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q199 (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
                                               let q365 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q303 q338
                                               have q366 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q365 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 4, 0⟩) q199)
                                               have q367 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q363 q364 q366
                                               let q368 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q365 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 4, 0⟩) q199)
                                               have q369 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q368
                                               have q370 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q367 q362 q369
                                               have q371 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q355 q359) q368
                                               have q372 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q361 q370 q371
                                               have q374 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q43 (⟨3, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q375 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q45 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                               let q376 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨4, 0, 0⟩) q45
                                               have q377 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q296 q376
                                               have q378 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q375 q377
                                               let q379 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q296 q376
                                               have q380 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q379
                                               have q381 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q374 q378 q380
                                               have q382 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q199 (⟨5, 0, 0⟩) (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q383 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q365 q200
                                               let q384 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q365 q200
                                               have q385 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q365 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 4, 0⟩) q199) q240 q200 q384 q382 q383
                                               have q386 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q384 q191
                                               have q387 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q385 q386
                                               have q388 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q379) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q384 q191)
                                               have q389 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q381 q387 q388
                                               let q391 := Tropic.Op.sub q15 q8 q177
                                               have q397 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q94
                                               have q398 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) _ (Tropic.Op.subRow q15 q8 q177) (Tropic.X.NF.atom q15 q8) rfl q397
                                               have q399 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q401 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q403 := Tropic.X.D.good _ true q10 false _ _ (@Tropic.X.NF.sub q15 q177 q10 _ _ q95 _ (@Tropic.Op.subRow q15 q177 q10) rfl (Tropic.X.NF.atom q15 q10) q31) (Tropic.Op.minX q15 q177 q9)
                                               have q404 := Tropic.X.D.doneNeg _ _ _ _ _ q403 (Tropic.X.NF.atom q15 q10) q31
                                               let q405 := Tropic.Op.mul q15 q8 q10
                                               have q408 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q103 rfl
                                               let q409 := Tropic.Op.mul q15 q8 q54
                                               have q410 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) (|b|) _ _ _ 1 q260
                                               have q411 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q410 rfl
                                               have q412 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q80 rfl
                                               let q413 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q72
                                               have q414 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q160 q413
                                               have q415 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q262 q412 q414
                                               let q416 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (|b|) (nat_lit 1) q93
                                               let q417 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q416
                                               have q418 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q417 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q413 q160)
                                               have q419 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q411 q415 q418
                                               have q420 := Tropic.X.NF.mul _ q8 _ q409 _ _ _ (@Eq.refl (NSA.Obj.El q2) q409) (Tropic.X.NF.atom q15 q8) q34 q419
                                               have q423 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q416
                                               have q424 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) q423 (@Eq.refl Bool true)
                                               have q425 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) q103 rfl
                                               have q426 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q287 rfl
                                               let q427 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨4, 0, 0⟩) q72
                                               let q428 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 4, 0⟩) q159
                                               have q429 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q427 q428
                                               have q430 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q425 q426 q429
                                               let q431 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q416
                                               have q432 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q427 q428) q431
                                               have q433 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q430 q424 q432
                                               have q434 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q72 (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
                                               have q435 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q113 q428
                                               have q436 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q427 q428 q427 q113 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q113 q428) q434 q435
                                               have q437 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q113 q428) q431
                                               have q438 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q436 q437
                                               have q440 := Tropic.X.D.good _ true q63 false _ _ (@Tropic.X.NF.mul q15 q8 q8 _ q94 q94 q83 rfl (Tropic.X.NF.atom q15 q8) (Tropic.X.NF.atom q15 q8) q79) (@Tropic.Step.square q15 q8 _ rfl)
                                               let q441 := Tropic.Op.mul q15 q10 q54
                                               have q442 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) (|b|) _ _ _ 1 q67
                                               have q443 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q442 rfl
                                               have q444 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q319 rfl
                                               have q445 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q70 rfl
                                               let q446 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q45
                                               let q447 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q74
                                               have q448 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q446 q447
                                               have q449 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q444 q445 q448
                                               let q450 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (|b|) (nat_lit 1) q30
                                               have q451 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q450) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q447 q446)
                                               have q452 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q443 q449 q451
                                               have q453 := Tropic.X.NF.mul _ q10 _ q441 _ _ _ (@Eq.refl (NSA.Obj.El q2) q441) (Tropic.X.NF.atom q15 q10) q34 q452
                                               have q454 := Tropic.Step.prod_sign _ _ q54 q441 rfl _ false q404 (Tropic.Op.minY q15 q177 q9)
                                               have q455 := Tropic.X.D.good q15 true q63 true q441 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q447 q446)
                                                 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q450)) q453 q454
                                               have q456 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q450
                                               have q457 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) q456 (@Eq.refl Bool true)
                                               have q458 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) q107 rfl
                                               have q459 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q185 rfl
                                               let q460 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 4, 0⟩) q45
                                               have q461 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q110 q460
                                               have q462 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q458 q459 q461
                                               let q463 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q450
                                               have q464 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q110 q460) q463
                                               have q465 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q462 q457 q464
                                               have q466 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q114 q460
                                               have q467 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q110 q460 q109 q114 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q114 q460) q111 q466
                                               have q468 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q114 q460) q463
                                               have q469 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q467 q468
                                               have q470 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q440 q106) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q455 q465) q469
                                               have q471 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q431 q463
                                               have q472 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q428 q460
                                               let q473 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q428 q460
                                               have q474 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q118 q473
                                               have q475 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q115 q472 q474
                                               let q476 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q431 q463
                                               have q477 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q118 q473) q476
                                               have q478 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q475 q471 q477
                                               have q479 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q159 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q480 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q45 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                               let q481 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q159
                                               have q482 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q481
                                               have q483 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q479 q480 q482
                                               let q484 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q118
                                               have q485 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q484 q481
                                               have q486 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q119 q483 q485
                                               have q487 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q191 q476
                                               let q488 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q476 q191
                                               have q489 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q384 q488
                                               have q490 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q487 q489
                                               have q491 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q484 q481) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q384 q488)
                                               have q492 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q486 q490 q491
                                               have q498 := Tropic.X.D.good _ true q8 false _ _ q398 (Tropic.Op.maxX q15 q177 q7)
                                               have q499 := Tropic.X.D.donePos _ _ _ _ q498 (Tropic.X.NF.atom q15 q8)
                                               let q500 := Tropic.Op.mul q15 q8 q166
                                               have q501 := Tropic.Step.prod_sign _ _ q166 q500 rfl _ false q499 (Tropic.Op.maxY q15 q177 q7)
                                               let q505 := Tropic.Op.mul q15 q8 q213
                                               have q507 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q261 rfl
                                               let q508 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q159
                                               have q509 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q270 q508
                                               have q510 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q267 q507 q509
                                               have q511 := Tropic.X.NF.mul _ q8 _ q505 _ _ _ (@Eq.refl (NSA.Obj.El q2) q505) (Tropic.X.NF.atom q15 q8) q215 q510
                                               have q513 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q287 rfl
                                               have q514 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q300 rfl
                                               let q515 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q269
                                               have q516 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q296 q515
                                               have q517 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q513 q514 q516
                                               let q518 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                               have q519 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q518
                                               have q520 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) x _ _ _ 1 q519
                                               have q521 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q520 rfl
                                               have q522 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) b _ _ _ 1 q156
                                               have q523 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q522 rfl
                                               let q524 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) x (nat_lit 1) q518
                                               let q525 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q524
                                               let q526 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b (nat_lit 1) q93
                                               let q527 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q526
                                               have q528 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q525 q527
                                               have q529 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q521 q523 q528
                                               have q530 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q253 rfl
                                               have q531 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) (|b|) _ _ _ 1 q156
                                               have q532 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q531 rfl
                                               let q533 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q416
                                               have q534 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q191 q533
                                               have q535 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q530 q532 q534
                                               let q536 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q533 q191
                                               let q537 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q527 q525
                                               have q538 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q536 q537
                                               have q539 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q535 q529 q538
                                               have q540 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) (|b|) _ _ _ 1 1 q37
                                               have q541 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q540 rfl
                                               have q542 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) b _ _ _ 1 q19
                                               have q543 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q542 rfl
                                               let q544 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (|b|) (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                               let q545 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b (nat_lit 1) q18
                                               have q546 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q544) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q545)
                                               have q547 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q541 q543 q546
                                               let q548 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q544) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q545)
                                               have q549 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q548 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q537 q536)
                                               have q550 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q547 q539 q549
                                               have q551 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q15 q175 q166)
                                               have q552 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q518 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q553 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q21
                                               have q554 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q552 q553
                                               have q555 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 (|b|) b) (Tropic.X.NF.atom q15 (|b|)) (Tropic.X.NF.atom q15 b) q554
                                               have q556 := Tropic.X.NF.mul _ _ _ _ _ _ _ q551 q555 q154 q550
                                               let q557 := Tropic.Op.neg q15 b
                                               have q558 := Tropic.Step.prod_sign _ _ _ _ q551 false false (Tropic.Op.maxX q15 b q557) (Tropic.Op.maxY q15 q177 q7)
                                               have q559 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q526
                                               have q560 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q559 (@Eq.refl Bool true)
                                               have q561 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q524
                                               have q562 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q561 rfl
                                               let q563 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q526
                                               let q564 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q524
                                               have q565 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q563 q564
                                               have q566 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q560 q562 q565
                                               have q567 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q423 rfl
                                               have q568 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q181 rfl
                                               let q569 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q416
                                               let q570 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q49
                                               have q571 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q569 q570
                                               have q572 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q567 q568 q571
                                               let q573 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q563 q564
                                               let q574 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q569 q570
                                               have q575 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q573 q574
                                               have q576 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q566 q572 q575
                                               have q577 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q544
                                               have q578 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q577 rfl
                                               have q579 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q545
                                               have q580 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) q579 rfl
                                               let q581 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q544
                                               let q582 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q545
                                               have q583 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q581 q582
                                               have q584 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q578 q580 q583
                                               have q585 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q581 q582) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q573 q574)
                                               have q586 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q584 q576 q585
                                               have q587 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q63 false _ _ q556 q558) q586
                                               have q588 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q296 q582
                                               let q589 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q582 q296
                                               have q590 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q581 q589
                                               have q591 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q588 q590
                                               have q592 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q515 q573
                                               let q593 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q515 q573
                                               have q594 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q593 q574
                                               have q595 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q592 q594
                                               have q596 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q581 q589) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q593 q574)
                                               have q597 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q591 q595 q596
                                               have q599 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q253 rfl
                                               have q600 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) (|b|) _ _ _ 1 q40
                                               have q601 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q600 rfl
                                               let q602 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q450
                                               have q603 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q308 q602
                                               have q604 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q599 q601 q603
                                               have q605 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q520 rfl
                                               have q606 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) b _ _ _ 1 q40
                                               have q607 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q606 rfl
                                               let q608 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q524
                                               let q609 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b (nat_lit 1) q30
                                               let q610 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q609
                                               have q611 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q608 q610
                                               have q612 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q605 q607 q611
                                               let q613 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q602 q308
                                               let q614 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q610 q608
                                               have q615 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q613 q614
                                               have q616 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q604 q612 q615
                                               have q617 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q548 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q614 q613)
                                               have q618 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q547 q616 q617
                                               have q621 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q609
                                               have q622 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q621 (@Eq.refl Bool true)
                                               have q623 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q561 rfl
                                               let q624 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q609
                                               have q625 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q624 q564
                                               have q626 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q622 q623 q625
                                               have q627 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q456 rfl
                                               have q628 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q181 rfl
                                               let q629 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q450
                                               have q630 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q629 q570
                                               have q631 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q627 q628 q630
                                               let q632 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q624 q564
                                               let q633 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q629 q570
                                               have q634 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q632 q633
                                               have q635 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q626 q631 q634
                                               have q636 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q577 rfl
                                               have q637 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) q579 rfl
                                               let q638 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q544
                                               let q639 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q545
                                               have q640 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q638 q639
                                               have q641 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q636 q637 q640
                                               let q642 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q638 q639
                                               have q643 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q642 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q632 q633)
                                               have q644 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q641 q635 q643
                                               have q645 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q250 rfl
                                               have q646 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) b _ _ _ 1 q196
                                               have q647 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q646 rfl
                                               let q648 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b (nat_lit 1) q195
                                               let q649 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q648
                                               have q650 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q292 q649
                                               have q651 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q645 q647 q650
                                               have q652 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q191 q525
                                               let q653 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q518
                                               have q654 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q21 q653 q263 q191 q525 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q525 q191) q530 q521 q652
                                               let q655 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q649 q292
                                               have q656 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q655 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q525 q191)
                                               have q657 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q651 q654 q656
                                               have q660 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q648
                                               have q661 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 5, 1⟩) (⟨0, 1, 0⟩) (⟨5, 0, 1⟩) q660 rfl
                                               have q662 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 5, 1⟩) (⟨1, 0, 0⟩) (⟨0, 5, 1⟩) q290 rfl
                                               let q663 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨5, 0, 1⟩) q648
                                               let q664 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 5, 1⟩) q255
                                               have q665 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q663 q664
                                               have q666 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q661 q662 q665
                                               have q667 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 5, 1⟩) (⟨1, 0, 0⟩) (⟨0, 5, 1⟩) q561 rfl
                                               have q668 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 5, 1⟩) (⟨0, 1, 0⟩) (⟨5, 0, 1⟩) q181 rfl
                                               let q669 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨5, 0, 1⟩) q49
                                               have q670 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 5, 1⟩) q524) q669
                                               have q671 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q667 q668 q670
                                               let q672 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 5, 1⟩) q524) q669
                                               have q673 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q663 q664) q672
                                               have q674 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q666 q671 q673
                                               have q675 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q638 q663
                                               have q676 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q639 q664
                                               let q677 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q663 q638
                                               let q678 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q639 q664
                                               have q679 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q677 q678
                                               have q680 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q675 q676 q679
                                               have q681 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q524 (⟨2, 0, 0⟩) (⟨0, 5, 1⟩) (⟨0, 1, 1⟩) rfl
                                               let q682 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q524
                                               have q683 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q624 q682
                                               have q684 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q681 q683
                                               have q685 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q49 (⟨0, 2, 0⟩) (⟨5, 0, 1⟩) (⟨1, 0, 1⟩) rfl
                                               have q686 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q629 q50
                                               let q687 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q629 q50
                                               have q688 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q629 q570 q669 q50 q687 q685 q686
                                               let q689 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q624 q682
                                               have q690 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q689 q687
                                               have q691 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q684 q688 q690
                                               have q692 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q677 q678) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q689 q687)
                                               have q693 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q680 q691 q692
                                               have q695 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q563 q624
                                               have q696 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q524 (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨3, 0, 1⟩) rfl
                                               let q697 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q624 q563
                                               have q698 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q697 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨3, 0, 1⟩) q524)
                                               have q699 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q695 q696 q698
                                               let q700 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q697 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨3, 0, 1⟩) q524)
                                               have q701 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q515 q700
                                               have q702 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q699 q701
                                               have q703 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q569 q629
                                               have q704 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q49 (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                               let q705 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q569 q629
                                               have q706 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q705 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 3, 1⟩) q49)
                                               have q707 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q703 q704 q706
                                               let q708 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q515 q700
                                               let q709 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q705 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 3, 1⟩) q49)
                                               have q710 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q708 q709
                                               have q711 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q702 q707 q710
                                               have q712 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q544 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q713 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q663
                                               have q714 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q663 q638 q581 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q663 q712 q713
                                               have q715 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q545 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q716 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q296 q664
                                               let q717 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q664 q296
                                               have q718 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q717
                                               have q719 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q715 q716 q718
                                               have q720 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q663 q717
                                               have q721 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q714 q719 q720
                                               have q722 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q663 q717) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q708 q709)
                                               have q723 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q721 q711 q722
                                               let q724 := Tropic.Op.mul q15 q175 q204
                                               have q725 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q308 q608
                                               have q726 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q21 q653 q25 q308 q608 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q608 q308) q599 q605 q725
                                               have q727 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q655 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q608 q308)
                                               have q728 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q651 q726 q727
                                               have q729 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q724) q555 q210 q728
                                               have q730 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q724) false false (Tropic.Op.maxX q15 b q557) (Tropic.Op.maxY q15 x q203)
                                               have q731 := Tropic.X.D.good q15 true q63 false q724 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q655 (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q608 q308)) q729 q730
                                               have q732 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨5, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 5, 1⟩) q660 rfl
                                               have q733 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨5, 0, 1⟩) (⟨1, 0, 0⟩) (⟨5, 0, 1⟩) q290 rfl
                                               let q734 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨5, 0, 1⟩) q255
                                               have q735 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 5, 1⟩) q648) q734
                                               have q736 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q732 q733 q735
                                               have q737 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨5, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 5, 1⟩) q561 rfl
                                               have q738 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨5, 0, 1⟩) (⟨1, 0, 0⟩) (⟨5, 0, 1⟩) q181 rfl
                                               have q739 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q737 q738 q670
                                               let q740 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 5, 1⟩) q648) q734
                                               have q741 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q740 q672
                                               have q742 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q736 q739 q741
                                               have q743 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q197 rfl
                                               have q744 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q518
                                               have q745 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) x _ _ _ 1 q744
                                               have q746 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q745 rfl
                                               have q747 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q268 q525
                                               let q748 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q518
                                               have q749 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q195) q748 q25 q268 q525 (@Cash.Proof.node
                                                 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q268 q525) q743 q746 q747
                                               have q750 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q751 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q748
                                               have q752 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q750 q751
                                               have q753 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 b (|x|)) (Tropic.X.NF.atom q15 b) (Tropic.X.NF.atom q15 (|x|)) q752
                                               have q754 := Tropic.X.NF.mul _ x _ q60 _ _ _ (@Eq.refl (NSA.Obj.El q2) q60) (Tropic.X.NF.atom q15 x) q753 q749
                                               have q755 := @Iff.mp _ (Tropic.Good q15 true true q59) (Tropic.Op.leSub q15 b (|x|)) h
                                               have q757 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q524 (⟨0, 5, 1⟩) (⟨1, 0, 0⟩) (⟨0, 3, 1⟩) rfl
                                               let q758 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 3, 1⟩) q524
                                               have q759 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q268 q758
                                               have q760 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q757 q759
                                               let q761 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q268 q758
                                               have q762 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q761 q669
                                               have q763 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q760 q762
                                               have q764 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q740 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q761 q669)
                                               have q765 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q763 q764
                                               let q767 := Tropic.Op.mul q15 q10 q59
                                               have q768 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q313 rfl
                                               have q769 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) b _ _ _ 1 q67
                                               have q770 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q769 rfl
                                               have q771 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q316 q610
                                               have q772 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q195) q748 q95 q316 q610 (@Cash.Proof.node
                                                 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q316 q610) q768 q770 q771
                                               have q773 := Tropic.X.NF.mul _ q10 _ q767 _ _ _ (@Eq.refl (NSA.Obj.El q2) q767) (Tropic.X.NF.atom q15 q10) q753 q772
                                               have q774 := Tropic.Step.prod_sign _ _ _ q767 rfl _ _ q404 q755
                                               have q775 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q335 rfl
                                               have q776 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q621 rfl
                                               let q777 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q315
                                               let q778 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q609
                                               have q779 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q777 q778
                                               have q780 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q775 q776 q779
                                               have q781 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q63 false _ _ q773 q774) q780
                                               have q782 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q559 rfl
                                               have q783 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q522 rfl
                                               let q784 := Tropic.Op.mul q15 b q8
                                               let q785 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q526
                                               have q786 := Tropic.X.NF.mul q15 b q8 q784 q748 q94 q785 (@Eq.refl (NSA.Obj.El q2) q784) (Tropic.X.NF.atom q15 b) (Tropic.X.NF.atom q15 q8) q783
                                               have q787 := Tropic.Step.prod_sign q15 b q8 q784 (@Eq.refl (NSA.Obj.El q2) q784) false false n q499
                                               have q788 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q63 false _ _ q786 q787) q782
                                               let q789 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q526
                                               have q790 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q778 q789
                                               let q791 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q778 q789
                                               have q792 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q777 q791
                                               have q793 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q790 q792
                                               have q794 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q268 q777
                                               have q795 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q758 q791
                                               let q796 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q777 q268
                                               let q797 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q791 q758
                                               have q798 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q796 q797
                                               have q799 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q794 q795 q798
                                               let q800 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q796 q797
                                               have q801 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q800 q669
                                               have q802 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q799 q801
                                               have q803 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q740 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q800 q669)
                                               have q804 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q802 q803
                                               have q806 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q515 q777
                                               let q807 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q515 q777
                                               have q808 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q807 q268
                                               have q809 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q806 q808
                                               have q810 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q609 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                               have q811 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q526 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                               have q812 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q624 q563 q778 q789 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q810 q811 q125
                                               have q813 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q524 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                               have q814 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q697 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨3, 0, 1⟩) q524) q791 q758 (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q812 q813 q125
                                               let q815 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q807 q268
                                               have q816 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q815
                                               have q817 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q809 q814 q816
                                               have q818 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q49 (⟨0, 3, 1⟩) (⟨5, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                               have q819 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q705 q308
                                               let q820 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q705 q308
                                               have q821 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q705 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 3, 1⟩) q49) q669 q308 q820 q818 q819
                                               have q822 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q815 q820
                                               have q823 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q817 q821 q822
                                               have q824 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q648 (⟨5, 0, 1⟩) (⟨0, 5, 1⟩) rfl
                                               have q825 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q255 (⟨0, 5, 1⟩) (⟨5, 0, 1⟩) rfl
                                               have q826 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q296
                                               have q827 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q664 q296 q734 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q296 q825 q826
                                               have q828 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q663 q717 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 5, 1⟩) q648) q734 (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) q296 q296 q824 q827 q826
                                               have q829 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q296 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q815 q820)
                                               have q830 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q828 q823 q829
                                               have q832 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q159 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                               have q833 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q484
                                               have q834 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q484 q481 q296 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q484 q832 q833
                                               have q835 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q269 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q836 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q315 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q837 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q303 q338 q515 q777 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q835 q836 q125
                                               have q838 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q199 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q839 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q365 q200 q807 q268 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q837 q838 q125
                                               have q840 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q416 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                               have q841 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q450 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                               have q842 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q431 q463 q569 q629 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q840 q841 q125
                                               have q843 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q844 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q476 q191 q705 q308 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q842 q843 q125
                                               have q845 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q384 q488 q815 q820 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q839 q844 q125
                                               have q846 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q484 q481) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q384 q488) q296 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q815 q820) q484 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q484 q834 q845 q833
                                               have q850 := Tropic.X.D.good q15 true q175 false b q748 (Tropic.X.NF.atom q15 b) n
                                               have q851 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q744 rfl
                                               have q852 := Tropic.X.NF.sub _ q177 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) _ _ (Tropic.Op.negRow q15 b) rfl (Tropic.X.NF.atom q15 b) q552
                                               have q853 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q518 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q854 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q853 q553
                                               have q855 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 (|b|) q557) (Tropic.X.NF.atom q15 (|b|)) q852 q854
                                               let q856 := Tropic.Op.sub q15 |b| q557
                                               have q858 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q859 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q858 q853 q125
                                               have q861 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q518 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               let q862 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q18
                                               have q863 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q862 q748
                                               have q864 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q861 q863
                                               have q866 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q867 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q866 q853 q125
                                               let q868 := Tropic.Op.mul q15 x q175
                                               have q873 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 2⟩) (⟨1, 0, 1⟩) (⟨1, 0, 2⟩) q181 rfl
                                               have q874 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 2⟩) (⟨0, 1, 0⟩) (⟨0, 2, 2⟩) q183 rfl
                                               have q875 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 2⟩) (⟨1, 0, 0⟩) (⟨2, 0, 2⟩) q287 rfl
                                               let q876 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 2⟩) q159
                                               have q877 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 2⟩) q43) q876
                                               have q878 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q874 q875 q877
                                               let q879 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 2⟩) q49
                                               have q880 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15)
                                                 (⟨0, 2, 2⟩) q43) q876) q879
                                               have q881 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q878 q873 q880
                                               have q895 := Tropic.X.D.good q15 true x false b q748 (Tropic.X.NF.atom q15 b) n
                                               have q896 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q744 rfl
                                               have q897 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q518 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                               have q898 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q22
                                               have q899 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q897 q898
                                               have q900 := Tropic.X.D.good _ true x false _ _ q555 (Tropic.Op.maxX q15 b q557)
                                               have q901 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q744 rfl
                                               have q902 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q22 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q518)
                                               have q903 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q20 q901 q902
                                               have q904 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q895 q896) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q900 q903) q899
                                               let q906 := Tropic.Op.sub q15 q177 q10
                                               have q908 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q187 q296
                                               have q909 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q160 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15))) q187 q296 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q187 q296) q289 q288 q908
                                               have q910 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q187 q296) q308
                                               have q911 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q909 q299 q910
                                               let q913 := Tropic.Op.mul q15 x q213
                                               have q914 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q200 q117
                                               have q915 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q195) q263 q25 q200 q117 (@Cash.Proof.node
                                                 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q200) q198 q155 q914
                                               have q916 := Tropic.X.NF.mul _ x _ q913 _ _ _ (@Eq.refl (NSA.Obj.El q2) q913) (Tropic.X.NF.atom q15 x) q215 q915
                                               have q919 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q132 q838 q125
                                               have q921 := Tropic.X.NF.mul _ q8 q10 q405 _ _ _ rfl (Tropic.X.NF.atom q15 q8) (Tropic.X.NF.atom q15 q10) q81
                                               have q925 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q103 rfl
                                               have q927 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q44 q113
                                               have q928 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q44 q113) q268
                                               have q929 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q927 q928
                                               have q930 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q308 q268
                                               have q931 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q43 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q932 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q113
                                               let q933 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q113
                                               have q934 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q44 q113 q187 q117 q933 q931 q932
                                               have q935 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q933 q296
                                               have q936 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q934 q935
                                               have q937 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q933 q296) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q268 q308)
                                               have q938 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q936 q930 q937
                                               have q940 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q508 q83
                                               have q941 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q263 q94 q94 q508 q83 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q83 q508) q507 q79 q940
                                               have q942 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q417 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q83 q508)
                                               have q943 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q411 q941 q942
                                               have q944 := Tropic.X.NF.mul _ q8 _ q500 _ _ _ (@Eq.refl (NSA.Obj.El q2) q500) (Tropic.X.NF.atom q15 q8) q154 q943
                                               have q945 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) q423 rfl
                                               have q946 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) q287 rfl
                                               have q947 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q109 q428
                                               have q948 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q83 q508 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨4, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15))) q109 q428 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q109 q428) q106 q946 q947
                                               have q949 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q109 q428) q569
                                               have q950 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q948 q945 q949
                                               have q951 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q63 false _ _ q944 q501) q950
                                               have q952 := Tropic.X.D.good _ true q63 false _ _ (@Tropic.X.NF.mul q15 q10 q10 _ q95 q95 q75 rfl (Tropic.X.NF.atom q15 q10) (Tropic.X.NF.atom q15 q10) q71) (@Tropic.Step.square q15 q10 _ rfl)
                                               have q955 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q110 q296
                                               have q956 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q110 q296) q515
                                               have q957 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q955 q956
                                               have q959 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q569 q515
                                               have q960 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q159 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q961 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q114 q481
                                               have q962 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q109 q428 q110 q296 q114 q481 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q114 q481) q111 q960 q961
                                               have q963 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q114 q481) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q515 q569)
                                               have q964 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q962 q959 q963
                                               have q965 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q115 q119
                                               have q966 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q159 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q967 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q933 q296 q114 q481 q484 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q484 q965 q966 q833
                                               have q968 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q268 q515
                                               have q969 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q308 q569
                                               let q970 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q515 q268
                                               let q971 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q569 q308
                                               have q972 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q970 q971
                                               have q973 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q968 q969 q972
                                               have q974 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q484 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q970 q971)
                                               have q975 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q967 q973 q974
                                               have q985 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                                               have q986 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q745 rfl
                                               have q987 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q985 q986 q725
                                               have q988 := Tropic.X.NF.mul _ x _ q868 _ _ _ (@Eq.refl (NSA.Obj.El q2) q868) (Tropic.X.NF.atom q15 x) q555 q987
                                               have q990 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q564 q570
                                               have q991 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q608 q308 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15))) q564 q570 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q564 q570) q623 q628 q990
                                               have q992 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q559 rfl
                                               have q993 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q561 rfl
                                               have q994 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q789 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q524)
                                               have q995 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q992 q993 q994
                                               have q996 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q423 rfl
                                               have q997 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q181 rfl
                                               have q998 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q431 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q49)
                                               have q999 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q996 q997 q998
                                               let q1000 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q789 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q524)
                                               let q1001 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q431 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q49)
                                               have q1002 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1000 q1001
                                               have q1003 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q995 q999 q1002
                                               have q1004 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q642 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1000 q1001)
                                               have q1005 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q641 q1003 q1004
                                               have q1008 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q638 q649
                                               have q1009 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q639 q292
                                               let q1010 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q649 q638
                                               let q1011 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q639 q292
                                               have q1012 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1010 q1011
                                               have q1013 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1008 q1009 q1012
                                               have q1014 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q524 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q1015 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q789 q608
                                               let q1016 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q789 q608
                                               have q1017 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q789 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q524) q525 q608 q1016 q1014 q1015
                                               have q1018 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q49 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q1019 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q431 q308
                                               let q1020 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q431 q308
                                               have q1021 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q431 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q49) q191 q308 q1020 q1018 q1019
                                               have q1022 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1016 q1020
                                               have q1023 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1017 q1021 q1022
                                               let q1024 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1010 q1011
                                               have q1025 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1024 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1016 q1020)
                                               have q1026 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1013 q1023 q1025
                                               have q1027 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q15 q175 q213)
                                               have q1028 := Tropic.Step.prod_sign _ _ _ _ q1027 false false (Tropic.Op.maxX q15 b q557) (Tropic.Op.maxX q15 x q203)
                                               have q1029 := Tropic.X.D.good _ _ q63 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q555 q215 q657) q1028
                                               have q1030 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q524 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q1031 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q789 q525
                                               let q1032 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q789 q525
                                               have q1033 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q789 q608 q564 q525 q1032 q1030 q1031
                                               have q1034 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q49 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q1035 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q431 q191
                                               let q1036 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q431 q191
                                               have q1037 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q431 q308 q570 q191 q1036 q1034 q1035
                                               have q1038 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1032 q1036
                                               have q1039 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1033 q1037 q1038
                                               have q1040 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1024 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1032 q1036)
                                               have q1041 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1039 q1040
                                               have q1043 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q250 rfl
                                               have q1044 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) b _ _ _ 1 q252
                                               have q1045 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1044 rfl
                                               have q1046 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q345 q639
                                               let q1047 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q639 q345
                                               have q1048 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q195) q748 q21 q345 q639 q1047 q1043 q1045 q1046
                                               have q1049 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q646 rfl
                                               have q1050 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) b _ _ _ 1 1 q37
                                               have q1051 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q1050 rfl
                                               let q1052 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q648
                                               have q1053 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1052 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) b (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))))
                                               have q1054 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1049 q1051 q1053
                                               let q1055 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1052 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) b (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))))
                                               have q1056 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1047 q1055
                                               have q1057 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1048 q1054 q1056
                                               have q1058 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q555 q753 q1057
                                               have q1060 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q199 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q1061 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q524 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q1062 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1060 q1061 q125
                                               have q1065 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q200 q608) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q1055 q1047)
                                               let q1067 := Tropic.Op.mul q15 q8 q59
                                               have q1068 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q266 rfl
                                               have q1069 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) b _ _ _ 1 q260
                                               have q1070 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1069 rfl
                                               let q1071 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q269
                                               have q1072 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1071 q785
                                               have q1073 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1068 q1070 q1072
                                               have q1074 := Tropic.X.NF.mul _ q8 _ q1067 _ _ _ (@Eq.refl (NSA.Obj.El q2) q1067) (Tropic.X.NF.atom q15 q8) q753 q1073
                                               have q1075 := Tropic.Step.prod_sign _ _ _ q1067 rfl _ _ q499 q755
                                               have q1076 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q300 rfl
                                               have q1077 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q559 rfl
                                               have q1078 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q303 q563
                                               have q1079 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1071 q785 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15))) q303 q563 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q303 q563) q1076 q1077 q1078
                                               have q1080 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q63 true _ _ q1074 q1075) q1079
                                               have q1081 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q15 q175 q175)
                                               have q1082 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q540 rfl
                                               have q1083 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1044 rfl
                                               have q1084 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1082 q1083 q583
                                               have q1085 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q542 rfl
                                               have q1086 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q1050 rfl
                                               let q1087 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)))
                                               have q1088 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q582 q1087
                                               have q1089 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q21 q653 q653 q582 q1087 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1087 q582) q1085 q1086 q1088
                                               have q1090 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q581 q1087
                                               have q1091 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q545 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                               let q1092 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q581 q1087
                                               have q1093 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1092 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q545)
                                               have q1094 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1090 q1091 q1093
                                               have q1095 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1084 q1089 q1094
                                               have q1096 := Tropic.X.NF.mul _ _ _ _ _ _ _ q1081 q555 q555 q1095
                                               have q1097 := Tropic.X.D.good _ true q63 false _ _ q1096 (@Tropic.Step.square q15 q175 _ q1081)
                                               have q1098 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q303 q563) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q1092 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q545))
                                               have q1099 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1052 q581
                                               have q1100 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) b (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               let q1101 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1052 q581
                                               have q1102 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1101
                                               have q1103 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1099 q1100 q1102
                                               have q1104 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q545 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q1105 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q582 q345
                                               let q1106 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q582 q345
                                               have q1107 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q639 q345 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q545) q582 q1106 q1104 q1105
                                               have q1108 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1101 q1106
                                               have q1109 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1103 q1107 q1108
                                               have q1110 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q200 q303
                                               have q1111 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q608 q563
                                               let q1112 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q303 q200
                                               let q1113 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q563 q608
                                               have q1114 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1112 q1113
                                               have q1115 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1110 q1111 q1114
                                               have q1116 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1101 q1106) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q1112 q1113)
                                               have q1117 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1109 q1115 q1116
                                               have q1119 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q648 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q1120 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q544 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q1121 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1119 q1120 q125
                                               have q1122 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q545 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q1123 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1122 q354 q125
                                               have q1124 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1010 q1011 q1101 q1106 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1121 q1123 q125
                                               have q1125 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q526 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q1126 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q789 q525 q563 q608 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1125 q1061 q125
                                               have q1127 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1112
                                               have q1128 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1112 q1113 q1032 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1112 q1126 q1127
                                               have q1129 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1112 q1036
                                               have q1130 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1032 q1036 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1112 q1113) q1112 (@Cash.Proof.node
                                                 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1112 q1036) q1128 q1129
                                               have q1131 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1112 q1036)
                                               have q1132 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1124 q1130 q1131
                                               have q1133 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q269 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                               have q1134 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q515 q268 q303 q200 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1133 q1060 q125
                                               have q1135 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q416 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q1136 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q569 q308 q431 q191 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1135 q362 q125
                                               have q1137 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q970 q971 q1112 q1036 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1134 q1136 q125
                                               have q1138 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q484 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q970 q971) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q1112 q1036) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q484 q1137 q833
                                               have q1152 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q207 q31 q125
                                               have q1153 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q149 q1152 q125
                                               have q1155 := Tropic.X.D.good q15 true x true q10 q95 (Tropic.X.NF.atom q15 q10) q404
                                               have q1156 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q1157 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q18) q263
                                               have q1158 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q263
                                               have q1159 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q31 q1158
                                               have q1160 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1159 q1157
                                               have q1162 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q263
                                               have q1163 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q149 q1162
                                               have q1169 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 2⟩) (⟨1, 0, 0⟩) (⟨0, 1, 2⟩) q183 rfl
                                               have q1170 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 2⟩) (⟨1, 0, 0⟩) (⟨0, 1, 2⟩) q238 rfl
                                               let q1171 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 2⟩) q43
                                               let q1172 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 2⟩) q199
                                               have q1173 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1171 q1172
                                               have q1174 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1169 q1170 q1173
                                               let q1177 := Tropic.Op.mul q15 x q8
                                               let q1181 := Tropic.Op.mul q15 b q213
                                               have q1182 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) q181 rfl
                                               have q1183 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q183 rfl
                                               have q1184 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q287 rfl
                                               let q1185 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q43
                                               let q1186 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q159
                                               have q1187 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1185 q1186
                                               have q1188 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1183 q1184 q1187
                                               let q1189 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 3⟩) q49
                                               have q1190 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1185 q1186) q1189
                                               have q1191 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1188 q1182 q1190
                                               have q1193 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) q290 rfl
                                               let q1194 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 3⟩) q255
                                               have q1195 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1185 q1194
                                               have q1196 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1183 q1193 q1195
                                               let q1197 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1185 q1194
                                               have q1198 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1197 q1186
                                               have q1199 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1196 q1184 q1198
                                               have q1200 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q300 rfl
                                               have q1201 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q238 rfl
                                               let q1202 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q269
                                               let q1203 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q199
                                               have q1204 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1202 q1203
                                               have q1205 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1200 q1201 q1204
                                               let q1206 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1202 q1203
                                               have q1207 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1206 q1189
                                               have q1208 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1205 q1182 q1207
                                               have q1209 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1197 q1186) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q1206 q1189)
                                               have q1210 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1199 q1208 q1209
                                               have q1211 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (@Tropic.X.D.good q15 _ q3 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q154 q210 q283) q285) q1210
                                               have q1212 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q159 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                               have q1213 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q43 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                                               have q1214 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q1194
                                               let q1215 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q1194
                                               have q1216 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1185 q1194 q1185 q117 q1215 q1213 q1214
                                               have q1217 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1215 q160
                                               have q1218 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1216 q1212 q1217
                                               have q1219 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q49 (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) rfl
                                               have q1220 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1206 q50
                                               have q1221 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1206 q1189 q1189 q50 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1206 q50) q1219 q1220
                                               have q1222 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1215 q160) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q1206 q50)
                                               have q1223 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1218 q1221 q1222
                                               let q1227 := Tropic.Op.mul q15 q8 q204
                                               have q1229 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q270 q160
                                               have q1230 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q195) q25 q94 q270 q160 (@Cash.Proof.node
                                                 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q160 q270) q267 q262 q1229
                                               have q1231 := Tropic.X.NF.mul _ q8 _ q1227 _ _ _ (@Eq.refl (NSA.Obj.El q2) q1227) (Tropic.X.NF.atom q15 q8) q210 q1230
                                               have q1233 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q1234 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q269 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q1235 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q160 q270 q508 q1071 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1233 q1234 q125
                                               have q1239 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q660 rfl
                                               have q1240 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q290 rfl
                                               let q1241 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q648
                                               let q1242 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q255
                                               have q1243 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1241 q1242
                                               have q1244 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1239 q1240 q1243
                                               have q1245 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q561 rfl
                                               have q1246 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q181 rfl
                                               let q1247 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q524
                                               let q1248 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q49
                                               have q1249 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1247 q1248
                                               have q1250 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1245 q1246 q1249
                                               have q1251 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1241 q1242) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q1247 q1248)
                                               have q1252 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1244 q1250 q1251
                                               have q1253 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q508 q1242
                                               let q1254 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1242 q508
                                               have q1255 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1241 q1254
                                               have q1256 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1253 q1255
                                               have q1257 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1071 q1247
                                               let q1258 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1071 q1247
                                               have q1259 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1258 q1248
                                               have q1260 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1257 q1259
                                               have q1261 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1241 q1254) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q1258 q1248)
                                               have q1262 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1256 q1260 q1261
                                               have q1264 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q255 (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (⟨0, 1, 3⟩) rfl
                                               let q1265 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 3⟩) q255
                                               have q1266 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q1265
                                               have q1267 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1264 q1266
                                               let q1268 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q1265
                                               have q1269 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1268
                                               have q1270 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1267 q1233 q1269
                                               have q1271 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1241 q1268
                                               have q1272 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1270 q1271
                                               have q1273 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q49 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                               have q1274 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q269 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                               let q1275 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q269
                                               have q1276 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1275 q1203
                                               have q1277 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1274 q1276
                                               let q1278 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1275 q1203
                                               have q1279 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1278 q1247
                                               have q1280 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1277 q1279
                                               let q1281 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1278 q1247
                                               have q1282 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1281
                                               have q1283 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1280 q1273 q1282
                                               have q1284 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1241 q1268) q1281
                                               have q1285 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1272 q1283 q1284
                                               have q1287 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q250 rfl
                                               have q1288 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q1044 rfl
                                               let q1289 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q545
                                               have q1290 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1242 q1289
                                               have q1291 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1287 q1288 q1290
                                               have q1292 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q313 rfl
                                               let q1293 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q315
                                               have q1294 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q268 q1293
                                               have q1295 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q743 q1292 q1294
                                               have q1296 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q769 rfl
                                               let q1297 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q609
                                               have q1298 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q525 q1297
                                               have q1299 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q746 q1296 q1298
                                               let q1300 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1293 q268
                                               let q1301 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1297 q525
                                               have q1302 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1300 q1301
                                               have q1303 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1295 q1299 q1302
                                               have q1304 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1289 q1242) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q1300 q1301)
                                               have q1305 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1291 q1303 q1304
                                               have q1306 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q15 q54 q59)
                                               have q1307 := Tropic.Step.prod_sign _ _ _ _ q1306 false _ (Tropic.Op.minY q15 q177 q9) q755
                                               have q1308 := Tropic.X.D.good _ _ q3 true _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q34 q753 q1305) q1307
                                               have q1309 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 3⟩) q579 rfl
                                               have q1310 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨1, 0, 3⟩) q290 rfl
                                               have q1311 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 3⟩) q545) q1194
                                               have q1312 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1309 q1310 q1311
                                               have q1313 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q335 rfl
                                               have q1314 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q238 rfl
                                               let q1315 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q315
                                               let q1316 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q199
                                               have q1317 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1315 q1316
                                               have q1318 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1313 q1314 q1317
                                               have q1319 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q621 rfl
                                               have q1320 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q561 rfl
                                               let q1321 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q609
                                               have q1322 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1321 q682
                                               have q1323 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1319 q1320 q1322
                                               let q1324 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1315 q1316
                                               let q1325 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1321 q682
                                               have q1326 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1324 q1325
                                               have q1327 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1318 q1323 q1326
                                               let q1328 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 3⟩) q545) q1194
                                               have q1329 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1328 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1324 q1325)
                                               have q1330 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1312 q1327 q1329
                                               have q1331 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1315 q1202
                                               let q1332 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1202 q1315
                                               have q1333 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1332 q1316
                                               have q1334 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1331 q1333
                                               let q1335 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q526
                                               have q1336 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1321 q1335
                                               let q1337 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1321 q1335
                                               have q1338 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1337 q682
                                               have q1339 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1336 q1338
                                               let q1340 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1332 q1316
                                               let q1341 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1337 q682
                                               have q1342 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1340 q1341
                                               have q1343 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1334 q1339 q1342
                                               have q1344 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1328 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1340 q1341)
                                               have q1345 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1343 q1344
                                               have q1346 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q300 rfl
                                               have q1347 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q559 rfl
                                               have q1348 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1202 q1335
                                               have q1349 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1071 q785 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15))) q1202 q1335 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1202 q1335) q1346 q1347 q1348
                                               have q1350 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q3 true _ _ q1074 q1075) q1349
                                               have q1351 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1308 q1330) q1350 q1345
                                               have q1355 := Tropic.X.D.good q15 true x false q8 q94 (Tropic.X.NF.atom q15 q8) q499
                                               have q1362 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q150 q399 q125
                                               have q1363 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q149 q1362 q125
                                               have q1365 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q18) q25
                                               have q1366 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q399 q29
                                               have q1367 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1366 q1365
                                               have q1368 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q149 q146
                                               have q1382 := Tropic.Step.prod_sign _ _ _ q405 rfl _ _ q499 q404
                                               have q1387 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q335 rfl
                                               have q1388 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q621 rfl
                                               let q1389 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q315
                                               let q1390 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q609
                                               have q1391 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1389 q1390
                                               have q1392 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1387 q1388 q1391
                                               let q1394 := Tropic.Op.mul q15 b q166
                                               have q1395 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q542 rfl
                                               have q1396 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q520 rfl
                                               have q1397 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q608 q785
                                               have q1398 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q263 q94 q748 q608 q785 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q785 q608) q1396 q783 q1397
                                               have q1399 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1289 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q785 q608)
                                               have q1400 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1395 q1398 q1399
                                               have q1401 := Tropic.X.NF.mul _ b _ q1394 _ _ _ (@Eq.refl (NSA.Obj.El q2) q1394) (Tropic.X.NF.atom q15 b) q154 q1400
                                               have q1402 := Tropic.Step.prod_sign q15 b q166 q1394 rfl false false n (Tropic.Op.maxY q15 q177 q7)
                                               have q1403 := Tropic.X.D.good q15 true q3 false q1394 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1289 (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q785 q608)) q1401 q1402
                                               have q1404 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) q579 rfl
                                               have q1405 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q559 rfl
                                               have q1406 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q561 rfl
                                               let q1407 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q526
                                               have q1408 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1407 q682
                                               have q1409 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1405 q1406 q1408
                                               let q1410 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 3⟩) q545
                                               have q1411 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1410 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1407 q682)
                                               have q1412 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1404 q1409 q1411
                                               have q1413 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q646 rfl
                                               have q1414 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1052 q608
                                               have q1415 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q195) q263 q748 q1052 q608 (@Cash.Proof.node
                                                 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1052 q608) q1413 q1396 q1414
                                               have q1416 := Tropic.X.NF.mul _ b _ q1181 _ _ _ (@Eq.refl (NSA.Obj.El q2) q1181) (Tropic.X.NF.atom q15 b) q215 q1415
                                               have q1417 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q660 rfl
                                               let q1418 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 1⟩) q648
                                               have q1419 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1418 q1247
                                               have q1420 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1417 q1245 q1419
                                               have q1422 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1410 q1418
                                               have q1423 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q524 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                               have q1424 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1407
                                               have q1425 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1407 q682 q1247 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1407 q1423 q1424
                                               let q1426 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1418 q1410
                                               have q1427 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1426 q1407
                                               have q1428 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1422 q1425 q1427
                                               have q1430 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1390 q1407
                                               let q1431 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1390 q1407
                                               have q1432 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1389 q1431
                                               have q1433 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1430 q1432
                                               have q1434 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1426 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1389 q1431)
                                               have q1435 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1433 q1434
                                               have q1436 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q609 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                               have q1437 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q526 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                               have q1438 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1321 q1335 q1390 q1407 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1436 q1437 q125
                                               have q1439 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q682
                                               have q1440 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1337 q682 q1431 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q682 q1438 q1439
                                               have q1441 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q315 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                               have q1442 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1202
                                               have q1443 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1202 q1315 q1389 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1202 q1441 q1442
                                               have q1444 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1202 q1316
                                               let q1445 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1202 q1316
                                               have q1446 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1332 q1316 q1389 q1202 q1445 q1443 q1444
                                               have q1447 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1445 q682
                                               have q1448 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1446 q1440 q1447
                                               have q1449 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1418 q1194
                                               have q1450 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q545 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                               have q1451 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1194
                                               have q1452 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 3⟩) q545) q1194 q1410 (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) q1194 q1450 q1451
                                               have q1453 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1452 q1449
                                               have q1454 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1418 q1194) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q1445 q682)
                                               have q1455 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1453 q1448 q1454
                                               have q1457 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q648 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                               have q1458 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q255 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                               have q1459 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117
                                               have q1460 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1458 q1459
                                               have q1461 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117
                                               have q1462 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1241 q1268 q1418 q1194 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q117 q117 q1457 q1460 q1461
                                               have q1463 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q269 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                               have q1464 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q199 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                               have q1465 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1275 q1203 q1202 q1316 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1463 q1464 q125
                                               have q1466 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q524 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                               have q1467 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1278 q1247 q1445 q682 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1465 q1466 q125
                                               have q1468 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1241 q1268) q1281 (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q1418 q1194) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1445 q682) q117 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q117 q1462 q1467 q1459
                                               have q1481 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q19 rfl
                                               have q1482 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q217 rfl
                                               have q1483 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q156 rfl
                                               let q1484 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q93
                                               have q1485 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q24) q1484
                                               have q1486 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1482 q1483 q1485
                                               have q1487 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q862 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15)
                                                 (⟨2, 0, 0⟩) q24) q1484)
                                               have q1488 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1481 q1486 q1487
                                               have q1490 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q195 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q1491 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q24 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q1492 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q24)
                                               have q1493 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1490 q1491 q1492
                                               have q1494 := Tropic.X.D.good _ true b false _ _ q215 (Tropic.Op.maxX q15 x q203)
                                               have q1495 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1490 q207 q125
                                               have q1497 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q24 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q1498 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1484
                                               have q1499 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q24) q1484 (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q24) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1484 q1497 q1498
                                               have q1500 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q862 q1484
                                               have q1501 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q862 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15)
                                                 (⟨2, 0, 0⟩) q24) q1484) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q24) q1484 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q862 q1484) q1499 q1500
                                               have q1503 := Tropic.X.D.good _ true b false _ _ q555 (Tropic.Op.maxX q15 b q557)
                                               have q1504 := Tropic.X.D.good q15 true b false q8 q94 (Tropic.X.NF.atom q15 q8) q499
                                               have q1505 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q156 rfl
                                               have q1506 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q21 q653) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q93)
                                               have q1507 := Tropic.X.D.plus _ _ _ _ _ _ q1503 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1504 q1505) q1506
                                               have q1508 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q653
                                               have q1509 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q858 q1508
                                               have q1510 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q93 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q1511 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q653
                                               have q1512 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1509 q1510 q1511
                                               let q1514 := Tropic.Op.mul q15 b q54
                                               have q1516 := Tropic.Step.prod_sign q15 b q54 q1514 rfl false false n (Tropic.Op.minY q15 q177 q9)
                                               have q1523 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 2⟩) (⟨1, 0, 0⟩) (⟨0, 2, 2⟩) q287 rfl
                                               let q1524 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 2⟩) q159
                                               have q1526 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1171 q1524
                                               have q1527 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1171 q1524) q1172
                                               have q1528 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1526 q1527
                                               have q1529 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q43 (⟨0, 2, 2⟩) (⟨0, 1, 2⟩) (⟨0, 1, 0⟩) rfl
                                               have q1530 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q159 (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) rfl
                                               have q1531 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 2⟩) q43) q876 q1171 q1524 q117 (@Cash.Proof.z
                                                 (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q117 q1529 q1530 q1459
                                               have q1532 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q879 q1172
                                               have q1533 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1172 q879)
                                               have q1534 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1531 q1532 q1533
                                               have q1536 := Tropic.X.D.good _ _ q3 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q555 q215 q657) q1028
                                               have q1537 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 5⟩) (⟨0, 1, 0⟩) (⟨0, 1, 5⟩) q660 rfl
                                               have q1538 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 5⟩) (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) q290 rfl
                                               let q1539 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 5⟩) q255
                                               have q1540 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 5⟩) q648) q1539
                                               have q1541 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1537 q1538 q1540
                                               have q1542 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 5⟩) (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) q561 rfl
                                               have q1543 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 5⟩) (⟨0, 1, 0⟩) (⟨0, 1, 5⟩) q181 rfl
                                               let q1544 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 5⟩) q49
                                               have q1545 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 5⟩) q524) q1544
                                               have q1546 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1542 q1543 q1545
                                               let q1547 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 5⟩) q524) q1544
                                               have q1548 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15)
                                                 (⟨0, 1, 5⟩) q648) q1539) q1547
                                               have q1549 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1541 q1546 q1548
                                               have q1552 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 5⟩) (⟨0, 1, 0⟩) (⟨1, 0, 5⟩) q660 rfl
                                               have q1553 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 5⟩) (⟨1, 0, 0⟩) (⟨0, 1, 5⟩) q290 rfl
                                               let q1554 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 5⟩) q255
                                               have q1555 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 5⟩) q648) q1554
                                               have q1556 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1552 q1553 q1555
                                               have q1557 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 5⟩) (⟨0, 1, 0⟩) (⟨1, 0, 5⟩) q561 rfl
                                               have q1558 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 5⟩) (⟨1, 0, 0⟩) (⟨0, 1, 5⟩) q181 rfl
                                               have q1559 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1557 q1558 q1545
                                               let q1560 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 5⟩) q648) q1554
                                               have q1561 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1560 q1547
                                               have q1562 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1556 q1559 q1561
                                               have q1564 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q524 (⟨1, 0, 5⟩) (⟨0, 1, 2⟩) (⟨0, 1, 5⟩) rfl
                                               let q1565 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 2⟩) q199
                                               have q1566 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1565 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 5⟩) q524)
                                               have q1567 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1564 q1566
                                               let q1568 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1565 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 5⟩) q524)
                                               have q1569 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1568 q1544
                                               have q1570 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1567 q1569
                                               have q1571 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1560 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1568 q1544)
                                               have q1572 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1570 q1571
                                               have q1573 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 2⟩) (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) q238 rfl
                                               have q1574 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 2⟩) (⟨1, 0, 0⟩) (⟨0, 1, 2⟩) q561 rfl
                                               have q1575 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1565 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 2⟩) q524)
                                               have q1576 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q1573 q1574 q1575
                                               have q1578 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q648 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
                                               have q1579 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q255 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                               have q1580 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1578 q1579 q125
                                               have q1581 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q49 (⟨0, 1, 5⟩) (⟨0, 1, 5⟩) (⟨0, 1, 2⟩) rfl
                                               have q1582 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q524 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                               have q1583 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1565
                                               have q1584 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1565 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 5⟩) q524) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) (⟨1, 0, 5⟩) q524) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q1565 q1582 q1583
                                               have q1585 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1565 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 2⟩) q49)
                                               have q1586 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1584 q1581 q1585
                                               have q1587 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q1565 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15)
                                                 (⟨0, 1, 2⟩) q49))
                                               have q1588 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1580 q1586 q1587
                                               have q1590 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q199 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                               have q1591 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q49 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
                                               have q1592 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q1590 q1591 q125
                                               have q1593 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q1592 q1459
                                               have q1624 := fun (q1617 : ¬Tropic.Good q15 true true q175) => have q1619 := (fun (q1618 : Tropic.Good q15 false false q175) => q1617 (Tropic.Step.of_zero _ _ true q1618) :);
                                                 have q1620 := (Tropic.Step.of_zero _ q856 true (Tropic.Op.maxComp q15 b q557 q1619) :); have q1621 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q175 _ _ _ q855 q1620) q859 :);
                                                 have q1622 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q850 q851) q1621 q864 :); (q1617 (Tropic.X.D.doneNeg _ _ _ _ _ q1622 q555 q867) :)
                                               have q1625 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q15 q175 q54)
                                               have q1626 := Tropic.Step.prod_sign _ _ _ _ q1625 _ false (Classical.byContradiction q1624) (Tropic.Op.minY q15 q177 q9)
                                               have q1627 := Tropic.X.D.good _ _ q63 true _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q555 q34 q618) q1626
                                               have q1628 := Tropic.Step.prod_sign _ _ _ _ q1027 _ false (Classical.byContradiction q1624) (Tropic.Op.maxX q15 x q203)
                                               have q1629 := Tropic.X.D.good _ _ q63 true _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q555 q215 q657) q1628
                                               have q1630 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1627 q644) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1629 q674) q693
                                               have q1637 := fun (q1 : ¬q3 ≤ q13) => have q140 := (fun (q61 : ¬Tropic.Cmp q15 q62 q63 q3) => have q65 := (Tropic.X.D.small q15 true q63 true q3 q44 q64 q61 :);
                                                 have q120 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q65 q66) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q102 q116) q119 :); have q139 := (@Iff.mpr _ (Tropic.Good q15 true true q63)
                                                 (Tropic.Op.leSub q15 q3 q13) (Tropic.X.D.doneNeg _ _ _ _ _ q120 q131 q138) :); (q1 q139 :) :); have q143 := (fun (q141 : Tropic.Good q15 false false q63) => have q142 := (@Iff.mpr _
                                                 (Tropic.Good q15 true true q63) (Tropic.Op.leSub q15 q3 q13) (Tropic.Step.of_zero _ _ true q141) :); (q1 q142 :) :); have q173 := (fun (q170 : Tropic.Good q15 false false x) =>
                                                 have q171 := (Tropic.Step.prod_left q15 x x q3 (Tropic.Op.powTwo q15 x) q170 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q140) q143 q171 :) :);
                                                 have q392 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q140) q143 :); have q872 := (fun (q169 : Tropic.Promo q15 false q3 q167) => have q179 := (fun
                                                 (q176 : Tropic.Good q15 true false x) => have q178 := (Tropic.Step.prod_sign _ _ q166 q167 rfl _ false q176 (Tropic.Op.maxY q15 q177 q7) :); (Tropic.Step.promo_sign _ _ _ _ q169 q178 :) :);
                                                 have q180 := (Tropic.Step.prod_sign q15 x q54 q55 rfl true false (Tropic.Step.sign_cover _ _ q179) (Tropic.Op.minY q15 q177 q9) :); have q194 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                                                 (Tropic.X.D.good _ _ q63 true _ _ q56 q180) q193 :); have q233 := (fun (q212 : ¬Tropic.Cmp q15 q62 x q213) => have q221 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                                                 (Tropic.X.D.small _ true _ true _ _ q215 q212) q220 :); have q230 := (Tropic.X.D.plus _ _ _ _ _ _ q221 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q225 q229) q224 :);
                                                 have q231 := (Tropic.X.D.donePos _ _ _ _ q230 (Tropic.X.NF.atom q15 x) :); have q232 := (Tropic.Step.prod_sign _ _ q166 q167 rfl _ false q231 (Tropic.Op.maxY q15 q177 q7) :);
                                                 (Tropic.Step.promo_sign _ _ _ _ q169 q232 :) :); have q234 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q233) q173 :); have q235 := (Tropic.Step.prod_right _ x q204 q205 rfl
                                                 (Tropic.Op.maxComp q15 x q203 q234) :); have q236 := (Tropic.X.D.good _ _ q63 _ _ _ q211 (Tropic.Step.of_zero _ _ false q235) :); have q249 := (Tropic.X.D.plus _ _ _ _ _ _ q194
                                                 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q236 q242) q248 :); have q333 := (Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q15 q54 q204 _ rfl (Tropic.Op.maxComp q15 x q203 q234)) :);
                                                 have q334 := (Tropic.X.D.good _ _ q63 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q34 q210 q332) q333 :); have q373 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q286 q312)
                                                 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q334 q352) q372 :); have q395 := (fun (q390 : ¬Tropic.Good q15 false false q391) => have q393 := (Tropic.Step.prod_right _ x q166 q167 rfl
                                                 (Tropic.Op.maxComp q15 q177 q7 q390) :); (Tropic.Step.cmp_link _ q62 _ _ (Tropic.Step.promo_cmp _ _ _ _ q169) q392 q393 :) :); have q396 := (Tropic.Step.of_zero _ _ true
                                                 (Classical.byContradiction q395) :); have q400 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q8 _ _ _ q398 q396) q399 :); have q402 := (Tropic.X.D.doneNeg _ _ _ _ _ q400
                                                 (Tropic.X.NF.atom q15 q8) q401 :); have q406 := (Tropic.Step.prod_sign _ _ _ q405 rfl _ _ q402 q404 :); have q407 := (Tropic.X.D.good _ _ q63 false _ _
                                                 (@Tropic.X.NF.mul q15 q8 q10 _ q94 q95 q73 rfl (Tropic.X.NF.atom q15 q8) (Tropic.X.NF.atom q15 q10) q81) q406 :); have q421 := (Tropic.Step.prod_sign _ _ q54 q409 rfl _ false q402
                                                 (Tropic.Op.minY q15 q177 q9) :); have q422 := (Tropic.X.D.good q15 true q63 true q409 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q413 q160) q417) q420 q421 :); have q439 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q407 q408)
                                                 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q422 q433) q438 :); have q493 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q249 q373 q389)
                                                 (Tropic.X.D.plus _ _ _ _ _ _ q439 q470 q478) q492 :); have q497 := (fun (q495 : Tropic.Good q15 false false q166) => Tropic.Step.cmp_link _ q62 _ _ (Tropic.Step.promo_cmp _ _ _ _ q169) q392
                                                 (Tropic.Step.prod_right _ x _ q167 rfl q495) :); have q502 := (Tropic.Step.prod_sign _ _ q166 q500 rfl _ false q402 (Tropic.Op.maxY q15 q177 q7) :); have q504 := (fun
                                                 (q494 : ¬Tropic.Good q15 false false q8) => Tropic.Step.prod_nz q15 q8 q166 q500 (@Eq.refl (NSA.Obj.El q2) q500) q494 q497 (Tropic.Step.sign_zero _ _ q501 q502) :);
                                                 have q506 := (Tropic.Step.prod_left q15 q8 q213 q505 rfl (Classical.byContradiction q504) :); have q512 := (Tropic.X.D.good _ _ q63 _ _ _ q511 (Tropic.Step.of_zero _ _ true q506) :);
                                                 have q598 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q512 q517) q587 q597 :); have q756 := (Tropic.Step.prod_sign _ x _ q60 (@Eq.refl (NSA.Obj.El q2) q60) true _
                                                 (Tropic.Step.sign_cover _ _ q179) q755 :); have q766 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q731 q742) (Tropic.X.D.good _ _ q63 false _ _ q754 q756) q765 :);
                                                 have q805 := (Tropic.X.D.plus _ _ _ _ _ _ q766 (Tropic.X.D.plus _ _ _ _ _ _ q781 q788 q793) q804 :); have q849 := (fun (q174 : Tropic.Good q15 false false q175) =>
                                                 have q619 := (Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_left q15 q175 q54 _ rfl q174) :); have q620 := (Tropic.X.D.good _ _ q63 _ _ _
                                                 (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q555 q34 q618) q619 :); have q658 := (Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_left q15 q175 q213 _ rfl q174) :);
                                                 have q659 := (Tropic.X.D.good _ _ q63 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q555 q215 q657) q658 :); have q694 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q620 q644)
                                                 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q659 q674) q693 :); have q831 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q598 q694 q723) q805 q830 :);
                                                 have q847 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q493 q831 q846) q131 q138 :); have q848 := (@Iff.mpr _ (Tropic.Good q15 true true q63)
                                                 (Tropic.Op.leSub q15 q3 q13) q847 :); (q1 q848 :) :); have q857 := (Tropic.Step.of_zero _ q856 true (Tropic.Op.maxComp q15 b q557 q849) :); have q860 := (Tropic.X.D.negate _ _ _ _ _
                                                 (Tropic.X.D.good _ _ q175 _ _ _ q855 q857) q859 :); have q865 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q850 q851) q860 q864 :);
                                                 have q869 := (Tropic.Step.prod_sign _ x _ q868 rfl true _ (Tropic.Step.sign_cover _ _ q179) (Tropic.X.D.doneNeg _ _ _ _ _ q865 q555 q867) :);
                                                 have q870 := (Tropic.Step.prod_sign q15 x q175 q868 rfl true false (Tropic.Step.sign_cover _ _ q179) (Tropic.Op.maxX q15 b q557) :); (Tropic.Step.prod_nz q15 x q175 q868 (@Eq.refl
                                                 (NSA.Obj.El q2) q868) q173 q849 (Tropic.Step.sign_zero _ _ q869 q870) :) :); have q882 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q168 q872) q881 :); have q1166 := (fun
                                                 (q884 : ¬Tropic.Good q15 false false q205) => have q888 := (fun (q886 : ¬Tropic.Good q15 false false q213) => have q887 := (Tropic.Step.prod_right _ x q204 q205 rfl
                                                 (Tropic.Op.maxComp q15 x q203 q886) :); (q884 q887 :) :); have q890 := (fun (q885 : Tropic.Cmp q15 q62 x q213) => Tropic.Step.cmp_link _ _ _ _ q885 q173 (Classical.byContradiction q888) :);
                                                 have q891 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q215 q890) q220 :); have q892 := (Tropic.X.D.plus _ _ _ _ _ _ q891
                                                 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q225 q229) q224 :); have q893 := (Tropic.X.D.donePos _ _ _ _ q892 (Tropic.X.NF.atom q15 x) :);
                                                 have q894 := (Tropic.Step.prod_sign _ _ q204 q205 rfl _ false q893 (Tropic.Op.maxY q15 x q203) :); have q907 := (Tropic.Step.prod_sign _ _ q166 q167 rfl _ false q893
                                                 (Tropic.Op.maxY q15 q177 q7) :); have q912 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q63 false _ _ q168 q907) q911 :); have q917 := (Tropic.Step.prod_right _ x _ q913 rfl
                                                 (Classical.byContradiction q888) :); have q918 := (Tropic.X.D.good _ _ q63 _ _ _ q916 (Tropic.Step.of_zero _ _ true q917) :); have q920 := (Tropic.X.D.negate q15 true q63 (@Cash.Proof.node
                                                 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q200) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q44 q268) q918 q919 :); have q953 := (Tropic.Step.prod_right _ q8 _ q505 rfl
                                                 (Classical.byContradiction q888) :); have q954 := (Tropic.X.D.good _ _ q63 _ _ _ q511 (Tropic.Step.of_zero _ _ true q953) :); have q958 := (Tropic.X.D.plus _ _ _ _ _ _
                                                 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q952 q108) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q954 q517) q957 :); have q978 := (Tropic.Step.prod_sign _ _ q175 q868 rfl _ false q893
                                                 (Tropic.Op.maxX q15 b q557) :); have q983 := (fun (q977 : ¬Tropic.Good q15 false false q175) => have q979 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q15 _ q175 _ q856 _ q855
                                                 (@Tropic.Step.of_zero q15 q856 _ (@Tropic.Op.maxComp q15 b q557 q977))) q859 :); have q980 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q850 q851) q979 q864 :);
                                                 have q981 := (Tropic.Step.prod_sign _ _ _ q868 rfl _ _ q893 (Tropic.X.D.doneNeg _ _ _ _ _ q980 q555 q867) :); (Tropic.Step.prod_nz q15 x q175 q868 (@Eq.refl (NSA.Obj.El q2) q868) q173 q977
                                                 (Tropic.Step.sign_zero _ _ q978 q981) :) :); have q984 := (Tropic.Step.prod_right _ x _ q868 rfl (Classical.byContradiction q983) :); have q989 := (Tropic.X.D.good _ _ q63 _ _ _ q988
                                                 (Tropic.Step.of_zero _ _ true q984) :); have q1006 := (Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_left q15 q175 q166 _ q551 (Classical.byContradiction q983)) :);
                                                 have q1007 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q63 _ _ _ q556 q1006) q1005 :); have q1042 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q989 q991)
                                                 (Tropic.X.D.plus _ _ _ _ _ _ q1007 q1029 q1026) q1041 :); have q1059 := (Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_left q15 q175 q59 _ rfl (Classical.byContradiction q983)) :);
                                                 have q1063 := (Tropic.Step.prod_sign _ _ _ q60 rfl _ _ q893 q755 :); have q1064 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q63 true _ _ q754 q1063) q1062 :);
                                                 have q1066 := (Tropic.X.D.plus _ _ _ _ _ _ q1064 (Tropic.X.D.good _ _ q63 _ _ _ q1058 q1059) q1065 :); have q1118 := (Tropic.X.D.plus _ _ _ _ _ _ q1066
                                                 (Tropic.X.D.plus _ _ _ _ _ _ q1080 q1097 q1098) q1117 :); have q1141 := (fun (q905 : ¬Tropic.Cmp q15 q62 q10 q906) => have q922 := (Tropic.X.D.small _ false _ true _ _
                                                 (@Tropic.X.NF.sub q15 q177 q10 q906 _ q95 _ (@Tropic.Op.subRow q15 q177 q10) rfl (Tropic.X.NF.atom q15 q10) q31) q905 :); have q923 := (Tropic.X.D.donePos _ _ _ _
                                                 (Tropic.X.D.negate _ _ _ _ _ q922 q31) (Tropic.X.NF.atom q15 q10) :); have q924 := (Tropic.Step.prod_sign _ _ _ q405 rfl _ _ q499 (Tropic.Step.of_zero q15 q10 false q923) :);
                                                 have q926 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q63 false _ _ q921 q924) q925 :); have q939 := (Tropic.X.D.plus _ _ _ _ _ _ q912
                                                 (Tropic.X.D.plus _ _ _ _ _ _ q920 q926 q929) q938 :); have q976 := (Tropic.X.D.plus _ _ _ _ _ _ q939 (Tropic.X.D.plus _ _ _ _ _ _ q951 q958 q964) q975 :);
                                                 have q1139 := (Tropic.X.D.plus _ _ _ _ _ _ q976 (Tropic.X.D.plus _ _ _ _ _ _ q1042 q1118 q1132) q1138 :); have q1140 := (@Iff.mpr _ (Tropic.Good q15 true true q63)
                                                 (Tropic.Op.leSub q15 q3 q13) (Tropic.X.D.doneNeg _ _ _ _ _ q1139 q131 q138) :); (q1 q1140 :) :); have q1149 := (fun (q1142 : Tropic.Good q15 false false q10) =>
                                                 have q1143 := (Tropic.Step.prod_sign _ _ _ q405 rfl _ _ q499 (Tropic.Step.of_zero q15 q10 false q1142) :); have q1144 := (Tropic.X.D.scale q15 true q63 false 8 0 q73 q113
                                                 (Tropic.X.D.good _ _ q63 false _ _ q921 q1143) q925 :); have q1145 := (Tropic.X.D.plus _ _ _ _ _ _ q912 (Tropic.X.D.plus _ _ _ _ _ _ q920 q1144 q929) q938 :);
                                                 have q1146 := (Tropic.X.D.plus _ _ _ _ _ _ q1145 (Tropic.X.D.plus _ _ _ _ _ _ q951 q958 q964) q975 :); have q1147 := (Tropic.X.D.plus _ _ _ _ _ _ q1146
                                                 (Tropic.X.D.plus _ _ _ _ _ _ q1042 q1118 q1132) q1138 :); have q1148 := (@Iff.mpr _ (Tropic.Good q15 true true q63) (Tropic.Op.leSub q15 q3 q13)
                                                 (Tropic.X.D.doneNeg _ _ _ _ _ q1147 q131 q138) :); (q1 q1148 :) :); have q1150 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1141) q1149 :);
                                                 have q1151 := (Tropic.Step.of_zero _ q54 true (Tropic.Op.minComp _ _ _ q1150) :); have q1154 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ x _ _ _ q34 q1151) q1153 :);
                                                 have q1161 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1155 q1156) q1154 q1160 :); have q1164 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q904 q1161 q1163)
                                                 (Tropic.X.NF.atom q15 x) q150 :); have q1165 := (Tropic.Step.prod_sign _ _ q204 q205 rfl _ false q1164 (Tropic.Op.maxY q15 x q203) :); (q884 (Tropic.Step.sign_zero _ _ q894 q1165) :) :);
                                                 have q1167 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q1166) :); have q1168 := (fun (q883 : Tropic.Promo q15 true q3 q205) => Tropic.Step.promo_sign _ _ _ _ q883 q1167 :);
                                                 have q1175 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q211 q1168) q1174 :); have q1192 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                                                 (Tropic.X.D.lack _ _ _ _ _ q168 q872) q1191 :); have q1226 := (fun (q1224 : ¬Tropic.Good q15 false false q204) => Tropic.Step.prod_nz q15 x q204 q205 (@Eq.refl
                                                 (NSA.Obj.El q2) q205) q173 q1224 (Classical.byContradiction q1166) :); have q1228 := (Tropic.Step.prod_right _ q8 _ q1227 rfl (Classical.byContradiction q1226) :);
                                                 have q1232 := (Tropic.X.D.good _ _ q3 _ _ _ q1231 (Tropic.Step.of_zero _ _ true q1228) :); have q1236 := (Tropic.X.D.negate q15 true q3 (@Cash.Proof.node (NSA.Obj.El q2)
                                                 (Tropic.X.NF.setup q15) q160 q270) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q508 q1071) q1232 q1235 :); have q1237 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl
                                                 (NSA.Obj.El q2) q724) (Classical.byContradiction q1226) :); have q1238 := (Tropic.X.D.good q15 true q3 true q724 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q655
                                                 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q608 q308)) q729 (Tropic.Step.of_zero _ _ true q1237) :); have q1263 := (Tropic.X.D.plus _ _ _ _ _ _ q1236
                                                 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1238 q1252) q1262 :); have q1286 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1192 q1211 q1223) q1263 q1285 :);
                                                 have q1496 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q15 _ b _ q204 _ q210 (@Tropic.Step.of_zero q15 q204 _ (Classical.byContradiction q1226))) q1495 :); have q1518 := (fun
                                                 (q1178 : ¬Tropic.Good q15 false false q8) => have q1359 := (fun (q1357 : Tropic.Good q15 false false q391) => have q1358 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.negate q15 _ q8 q94 _
                                                 (@Tropic.X.D.good q15 _ q8 _ q391 q94 q398 (@Tropic.Step.of_zero q15 q391 _ q1357)) q399) (Tropic.X.NF.atom q15 q8) q401 :); (q1178 (Tropic.Step.sign_zero _ _ q499 q1358) :) :);
                                                 have q1361 := (fun (q1356 : Tropic.Cmp q15 q62 x q166) => Tropic.Step.cmp_link _ _ _ _ q1356 q173 (Tropic.Op.maxComp q15 q177 q7 q1359) :); have q1364 := (Tropic.X.D.negate _ _ _ _ _
                                                 (Tropic.X.D.small _ true _ true _ _ q154 q1361) q1363 :); have q1369 := (Tropic.X.D.plus _ _ _ _ _ _ q904 (Tropic.X.D.plus _ _ _ _ _ _ q1355 q1364 q1367) q1368 :);
                                                 have q1370 := (Tropic.X.D.donePos _ _ _ _ q1369 (Tropic.X.NF.atom q15 x) :); have q1371 := (Tropic.Step.prod_sign _ _ _ q1177 rfl _ _ q1370 q499 :); have q1377 := (fun
                                                 (q1354 : ¬Tropic.Good q15 false false q906) => have q1372 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q15 _ x _ q54 _ q34 (@Tropic.Step.of_zero q15 q54 _
                                                 (@Tropic.Op.minComp q15 q177 q9 q1354))) q1153 :); have q1373 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1155 q1156) q1372 q1160 :);
                                                 have q1374 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q904 q1373 q1163) (Tropic.X.NF.atom q15 x) q150 :);
                                                 have q1375 := (Tropic.Step.prod_sign _ _ _ q1177 rfl _ _ q1374 q499 :); (Tropic.Step.prod_nz q15 x q8 q1177 (@Eq.refl (NSA.Obj.El q2) q1177) q173 q1178
                                                 (Tropic.Step.sign_zero _ _ q1371 q1375) :) :); have q1378 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q1377) :); have q1379 := (Tropic.X.D.good _ _ q10 _ _ _
                                                 (@Tropic.X.NF.sub q15 q177 q10 q906 _ q95 _ (@Tropic.Op.subRow q15 q177 q10) rfl (Tropic.X.NF.atom q15 q10) q31) q1378 :); have q1380 := (Tropic.X.D.donePos _ _ _ _
                                                 (Tropic.X.D.negate _ _ _ _ _ q1379 q31) (Tropic.X.NF.atom q15 q10) :); have q1381 := (Tropic.Step.prod_sign _ _ _ q405 rfl _ _ q499 q1380 :); have q1384 := (fun
                                                 (q1353 : ¬Tropic.Good q15 false false q10) => Tropic.Step.prod_nz q15 q8 q10 q405 (@Eq.refl (NSA.Obj.El q2) q405) q1178 q1353 (Tropic.Step.sign_zero _ _ q1381 q1382) :);
                                                 have q1385 := (Tropic.Step.prod_left q15 q10 q59 q767 rfl (Classical.byContradiction q1384) :); have q1386 := (fun (q1352 : Tropic.Cmp q15 q62 q3 q767) =>
                                                 Tropic.Step.cmp_link _ _ _ _ q1352 q392 q1385 :); have q1393 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q773 q1386) q1392 :); have q1471 := (fun
                                                 (q1180 : ¬Tropic.Cmp q15 q62 q3 q1181) => have q1421 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q1416 q1180) q1420 :); have q1429 := (Tropic.X.D.plus _ _ _ _ _ _
                                                 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1403 q1412) q1421 q1428 :); have q1456 := (Tropic.X.D.plus _ _ _ _ _ _ q1351 (Tropic.X.D.plus _ _ _ _ _ _ q1393 q1429 q1435) q1455 :);
                                                 have q1469 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1286 q1456 q1468) q64 q132 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q140) q143
                                                 (Tropic.Step.sign_zero _ _ q144 q1469) :) :); have q1473 := (fun (q1179 : Tropic.Good q15 false false b) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1471) q392
                                                 (Tropic.Step.prod_left q15 b q213 q1181 rfl q1179) :); have q1479 := (fun (q1474 : Tropic.Good q15 false false q54) => have q1475 := (Tropic.X.D.plus _ _ _ _ _ _
                                                 (Tropic.X.D.negate _ _ _ _ _ q1155 q1156) (@Tropic.X.D.negate q15 _ x _ _ (@Tropic.X.D.good q15 _ x _ q54 _ q34 (@Tropic.Step.of_zero q15 q54 _ q1474)) q1153) q1160 :);
                                                 have q1476 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q904 q1475 q1163) (Tropic.X.NF.atom q15 x) q150 :);
                                                 have q1477 := (Tropic.Step.prod_sign _ _ _ q1177 rfl _ _ q1476 q499 :); (Tropic.Step.prod_nz q15 x q8 q1177 (@Eq.refl (NSA.Obj.El q2) q1177) q173 q1178
                                                 (Tropic.Step.sign_zero _ _ q1371 q1477) :) :); have q1480 := (Tropic.Step.of_zero _ q166 true (Tropic.Op.maxComp q15 q177 q7 q1359) :); have q1489 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                                                 (Tropic.X.D.good _ _ b _ _ _ q154 q1480) q1488 :); have q1502 := (Tropic.X.D.plus _ _ _ _ _ _ q1489 (Tropic.X.D.plus _ _ _ _ _ _ q1494 q1496 q1493) q1501 :);
                                                 have q1513 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1507 q1502 q1512) (Tropic.X.NF.atom q15 b) q552 :);
                                                 have q1515 := (Tropic.Step.prod_sign _ _ q54 q1514 rfl _ false q1513 (Tropic.Op.minY q15 q177 q9) :); (Tropic.Step.prod_nz q15 b q54 q1514 (@Eq.refl (NSA.Obj.El q2) q1514) q1473 q1479
                                                 (Tropic.Step.sign_zero _ _ q1516 q1515) :) :); have q1519 := (Tropic.Step.prod_right q15 x q8 q1177 rfl (Classical.byContradiction q1518) :); have q1521 := (fun
                                                 (q1176 : Tropic.Promo q15 true q3 q1177) => Tropic.Step.promo_sign _ _ _ _ q1176 (Tropic.Step.of_zero _ _ true q1519) :); have q1522 := (Tropic.X.D.lack _ _ _ _ _
                                                 (@Tropic.X.NF.mul q15 x q8 _ q25 q94 q160 rfl (Tropic.X.NF.atom q15 x) (Tropic.X.NF.atom q15 q8) q158) q1521 :);
                                                 have q1525 := (Tropic.X.D.scale q15 true q3 true 2 2 q160 q1524 q1522 q1523 :); have q1535 := (Tropic.X.D.plus _ _ _ _ _ _ q882 (Tropic.X.D.plus _ _ _ _ _ _ q1175 q1525 q1528) q1534 :);
                                                 have q1551 := (fun (q1550 : Tropic.Cmp q15 q62 q3 q724) => Tropic.Step.cmp_link _ _ _ _ q1550 q392 q1237 :); have q1563 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                                                 (Tropic.X.D.small _ true _ true _ _ q729 q1551) q1562 :); have q1596 := (fun (q58 : ¬Tropic.Promo q15 true q3 q60) => have q1577 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                                                 (Tropic.X.D.lack _ _ _ _ _ q754 q58) q1576 :); have q1589 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1536 q1549)
                                                 (Tropic.X.D.plus _ _ _ _ _ _ q1563 q1577 q1572) q1588 :); have q1594 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1535 q1589 q1593) q64 q132 :);
                                                 (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q140) q143 (Tropic.Step.sign_zero _ _ q144 q1594) :) :); have q1598 := (fun (q57 : Tropic.Good q15 true false x) =>
                                                 Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q1596) (Tropic.Step.prod_sign _ _ _ q60 rfl _ _ q57 q755) :); have q1599 := (Tropic.Step.prod_sign q15 x q54 q55 rfl true false
                                                 (Tropic.Step.sign_cover _ _ q1598) (Tropic.Op.minY q15 q177 q9) :); have q1600 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q63 true _ _ q56 q1599) q193 :);
                                                 have q1601 := (Tropic.Step.of_zero _ _ false (Classical.byContradiction q1166) :); have q1602 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q63 _ _ _ q211 q1601) q242 :);
                                                 have q1603 := (Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q15 q54 q204 _ rfl (Classical.byContradiction q1226)) :); have q1604 := (Tropic.X.D.good _ _ q63 _ _ _
                                                 (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q34 q210 q332) q1603 :); have q1605 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q286 q312)
                                                 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1604 q352) q372 :); have q1606 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1600 q1602 q248) q1605 q389 :);
                                                 have q1607 := (Tropic.Step.prod_left q15 q8 q10 q405 rfl (Classical.byContradiction q1518) :); have q1608 := (Tropic.X.D.good _ _ q63 _ _ _ q921 (Tropic.Step.of_zero _ _ false q1607) :);
                                                 have q1609 := (Tropic.X.D.scale q15 true q63 false 4 0 q73 q427 q1608 q408 :); have q1610 := (Tropic.Step.prod_left q15 q8 q54 q409 rfl (Classical.byContradiction q1518) :);
                                                 have q1611 := (Tropic.X.D.good q15 true q63 true q409 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q413 q160) q417) q420
                                                 (Tropic.Step.of_zero _ _ true q1610) :); have q1612 := (Tropic.X.D.plus _ _ _ _ _ _ q1609 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1611 q433) q438 :);
                                                 have q1613 := (Tropic.X.D.plus _ _ _ _ _ _ q1606 (Tropic.X.D.plus _ _ _ _ _ _ q1612 q470 q478) q492 :); have q1614 := (Tropic.Step.of_zero q15 q8 true (Classical.byContradiction q1518) :);
                                                 have q1615 := (Tropic.Step.prod_sign _ _ q213 q505 rfl _ false q1614 (Tropic.Op.maxX q15 x q203) :); have q1616 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                                                 (Tropic.X.D.good _ _ q63 true _ _ q511 q1615) q517 :); have q1631 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1616 q587 q597) q1630 q723 :);
                                                 have q1632 := (Tropic.Step.prod_sign _ x _ q60 rfl true _ (Tropic.Step.sign_cover _ _ q1598) q755 :); have q1633 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q731 q742)
                                                 (Tropic.X.D.good _ _ q63 false _ _ q754 q1632) q765 :); have q1634 := (Tropic.X.D.plus _ _ _ _ _ _ q1633 (Tropic.X.D.plus _ _ _ _ _ _ q781 q788 q793) q804 :);
                                                 have q1635 := (Tropic.X.D.plus _ _ _ _ _ _ q1613 (Tropic.X.D.plus _ _ _ _ _ _ q1631 q1634 q830) q846 :); have q1636 := (@Iff.mpr _ (Tropic.Good q15 true true q63) (Tropic.Op.leSub q15 q3 q13)
                                                 (Tropic.X.D.doneNeg _ _ _ _ _ q1635 q131 q138) :); (q1 q1636 :)
                                               exact Classical.byContradiction q1637)

/-- Integrated squared excess outside |b|/2; controls full second moment
past b (b positive). -/
def burn (X : E.Ray) (b : ℝˢ) := (X.bend (peeling G b)).energy

omit [Deep G] in
theorem burn_nn (X : E.Ray) (b) : 0 ≤ burn X b :=
  Ray.energy_nonneg _

omit [Deep G] in
theorem burn_beam {p : G.R} {F : Bay E p} {X Y} (e : F.Beam X Y) (b) :
    burn X b =ₐ[p] burn Y b := by
  have h := (e.bend (peel_soft b)).opp.energy
  have : (peeling G b).flip = peeling G b := by
    unfold peeling Curve.flip
    congr 1
    funext; dsimp [peel]; (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q3 := |b| / 2
                           let q4 := max 0 (-qi1 - q3)
                           let q5 := min 0 (-qi1 + q3)
                           let q6 := -(q4 + q5)
                           let q7 := qi1 - q3
                           let q8 := max 0 q7
                           let q9 := min 0 (qi1 + q3)
                           let q10 := q8 + q9
                           have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                           let q13 := Tropic.Step.zero q12
                           let q14 := Tropic.Op.sub q12 q4 q13
                           let q15 := Tropic.Op.sub q12 q13 q9
                           let q16 := Tropic.Op.sub q12 q13 q5
                           let q17 := Tropic.Op.sub q12 (-qi1 + q3) q5
                           let q18 := Tropic.Op.sub q12 q8 q13
                           let q19 := Tropic.Op.sub q12 q8 q7
                           let q20 := Tropic.Op.sub q12 q6 q10
                           let q21 : (Tropic.Basis q12) := { base := 71, env := Tropic.fork q12 13 (Tropic.fork q12 6 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => -qi1) (Tropic.fork q12 1 (fun h => qi1) fun h => q13)) (Tropic.fork q12 4
                                                               (Tropic.fork q12 3 (fun h => -qi1 - q3) fun h => q3) (Tropic.fork q12 5 (fun h => q14) fun h => q4))) (Tropic.fork q12 9 (Tropic.fork q12 7 (fun h => Tropic.Op.sub q12 q4
                                                               (-qi1 - q3)) (Tropic.fork q12 8 (fun h => qi1 + q3) fun h => q15)) (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q9) fun h => Tropic.Op.sub q12 (qi1 + q3) q9)
                                                               (Tropic.fork q12 12 (fun h => Tropic.Op.neg q12 b) fun h => b)))) (Tropic.fork q12 20 (Tropic.fork q12 16 (Tropic.fork q12 14 (fun h => Tropic.Op.sub q12 |b| b)
                             (Tropic.fork q12 15 (fun h => |b|) fun h => Tropic.Op.sub q12 |b| (Tropic.Op.neg q12 b))) (Tropic.fork q12 18 (Tropic.fork q12 17 (fun h => -qi1 + q3) fun h => q16) (Tropic.fork q12 19 (fun h => q5) fun h =>
                             q17))) (Tropic.fork q12 24 (Tropic.fork q12 22 (Tropic.fork q12 21 (fun h => q7) fun h => q18) (Tropic.fork q12 23 (fun h => q8) fun h => q19)) (Tropic.fork q12 26 (Tropic.fork q12 25 (fun h => q4 + q5) fun h =>
                             q6) (Tropic.fork q12 27 (fun h => q10) fun h => q20)))) }
                           have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q21 0 (-qi1) 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 1 qi1 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) (Tropic.Op.negRow q12 qi1)
                           have q23 := Tropic.spot_intro q12 q21 3 (-qi1 - q3) 71 rfl rfl
                           have q24 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro q12 q21 4 q3 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 0 (-qi1) 71 rfl rfl) (Tropic.Op.subRow q12 (-qi1) q3)
                           have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q21 5 q14 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 6 q4 71 rfl rfl) (Tropic.Op.subRow q12 q4 q13)
                           have q26 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
                           have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 7 _ 71 rfl rfl) _ _ q23 q4 _ (Tropic.spot_intro q12 q21 6 q4 71 rfl rfl)
                             (@Tropic.Op.subRow q12 q4 _))) _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 qi1 _ (Tropic.spot_intro q12 q21 1 qi1 71 rfl rfl) q3 _ (Tropic.spot_intro q12 q21 4 q3 71 rfl rfl) _ _
                             (@Tropic.spot_intro q12 q21 8 _ 71 rfl rfl) rfl))
                           have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q15 _ (@Tropic.spot_intro q12 q21 9 q15 71 rfl rfl) q9 _ (@Tropic.spot_intro q12 q21 10 q9 71 rfl rfl) q13 _
                             (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) (@Tropic.Op.subRow q12 q13 q9))) _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 11 _ 71 rfl rfl) q9 _ (@Tropic.spot_intro q12 q21 10 q9 71 rfl rfl) _ _
                             (@Tropic.spot_intro q12 q21 8 _ 71 rfl rfl) (@Tropic.Op.subRow q12 _ q9))
                           have q29 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
                           have q30 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                           have q31 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) q30
                           have q32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))) q31
                           have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q21 18 q16 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 19 q5 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) (Tropic.Op.subRow q12 q13 q5)
                           have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q4 _ (Tropic.spot_intro q12 q21 6 q4 71 rfl rfl) q5 _ (Tropic.spot_intro q12 q21 19 q5 71 rfl rfl) _ _
                             (@Tropic.spot_intro q12 q21 25 _ 71 rfl rfl) rfl))
                           have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 7 _ 71 rfl rfl) _ _ q23 q4 _ (Tropic.spot_intro q12 q21 6 q4 71 rfl rfl)
                             (@Tropic.Op.subRow q12 q4 _))) _ q35
                           have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q21 _ q22 _ q24) _ q36
                           have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q18 _ (@Tropic.spot_intro q12 q21 22 q18 71 rfl rfl) q13 _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) q8 _
                             (@Tropic.spot_intro q12 q21 23 q8 71 rfl rfl) (@Tropic.Op.subRow q12 q8 q13))) _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 qi1 _ (Tropic.spot_intro q12 q21 1 qi1 71 rfl rfl) q3 _
                             (Tropic.spot_intro q12 q21 4 q3 71 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 8 _ 71 rfl rfl) rfl))
                           have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q6 _ (@Tropic.spot_intro q12 q21 26 q6 71 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 25 _ 71 rfl rfl) q13 _
                             (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) (@Tropic.Op.negRow q12 _))) _ q38
                           have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q8 _ (@Tropic.spot_intro q12 q21 23 q8 71 rfl rfl) q9 _ (@Tropic.spot_intro q12 q21 10 q9 71 rfl rfl) q10 _
                             (@Tropic.spot_intro q12 q21 27 q10 71 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q20 _ (Tropic.spot_intro q12 q21 28 q20 71 rfl rfl) q10 _
                             (@Tropic.spot_intro q12 q21 27 q10 71 rfl rfl) q6 _ (@Tropic.spot_intro q12 q21 26 q6 71 rfl rfl) (@Tropic.Op.subRow q12 q6 q10)))
                           have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 11 _ 71 rfl rfl) q9 _ (@Tropic.spot_intro q12 q21 10 q9 71 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 8 _ 71 rfl rfl)
                             (@Tropic.Op.subRow q12 _ q9)) _ q40
                           have q42 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q41)
                           have q43 := Tropic.Lin.ofGood _ _ false q20 false _ _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) rfl
                           have q44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 2)) q43 2
                           let q50 := Tropic.Step.two q12
                           have q51 := Tropic.spot_intro q12 q21 12 (Tropic.Op.neg q12 b) 71 rfl rfl
                           have q52 := Tropic.Lin.radd _ _ _ _ q51 _ _ (Tropic.spot_intro q12 q21 13 b 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) (Tropic.Op.negRow q12 b)
                           have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 14 _ 71 rfl rfl) b _ (Tropic.spot_intro q12 q21 13 b 71 rfl rfl) _ _
                             (@Tropic.spot_intro q12 q21 15 _ 71 rfl rfl) (@Tropic.Op.subRow q12 _ b)))
                           have q54 := Tropic.Op.flipMul _ _ _ _ (Tropic.Op.divRow q12 (|b|) 2)
                           have q55 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
                           have q56 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q21 4 q3 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 15 (|b|) 71 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q54 q55)
                           have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q56 2) _ (@Tropic.Lin.rzTimes q12 q21 _ (@Tropic.Lin.rzNeg q12 q21 _ q24) 2)
                           have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 16 _ 71 rfl rfl) _ _ q51 _ _ (@Tropic.spot_intro q12 q21 15 _ 71 rfl rfl)
                             (@Tropic.Op.subRow q12 _ _))) _ q57
                           have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q21 _ (@Tropic.Lin.rzNeg q12 q21 _ q25) 2) _ (@Tropic.Lin.rzTimes q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _
                             (@Tropic.spot_intro q12 q21 7 _ 71 rfl rfl) _ _ q23 q4 _ (Tropic.spot_intro q12 q21 6 q4 71 rfl rfl) (@Tropic.Op.subRow q12 q4 _)) 2)
                           have q60 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ (Tropic.spot_intro q12 q21 0 (-qi1) 71 rfl rfl) q3 _ (Tropic.spot_intro q12 q21 4 q3 71 rfl rfl) _ _
                             (@Tropic.spot_intro q12 q21 17 _ 71 rfl rfl) rfl)) 2
                           have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q21 _ (@Tropic.Lin.rzNeg q12 q21 _ q34) 2) _ (@Tropic.Lin.rzTimes q12 q21 _ (@Tropic.Lin.radd q12 q21 q17 _
                             (@Tropic.spot_intro q12 q21 20 q17 71 rfl rfl) q5 _ (Tropic.spot_intro q12 q21 19 q5 71 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 17 _ 71 rfl rfl) (@Tropic.Op.subRow q12 _ q5)) 2)
                           have q62 := Tropic.Lin.rzPlus _ _ _ q59 _ (Tropic.Lin.rzPlus _ _ _ q60 _ q61)
                           have q63 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q53 _ q58) _ q62
                           have q64 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                           have q65 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) q64
                           have q66 := Tropic.spot_intro q12 q21 14 (Tropic.Op.sub q12 |b| b) 71 rfl rfl
                           have q67 := Tropic.Lin.ofGood _ _ true q14 false _ _ q66 (Tropic.Op.maxX q12 b (Tropic.Op.neg q12 b))
                           have q68 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 2)) q65 (Tropic.Pack.spot (Nat.pow 71 14)) q67
                           have q69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q63) _ q68
                           have q70 := Tropic.spot_intro q12 q21 7 (Tropic.Op.sub q12 q4 (-qi1 - q3)) 71 rfl rfl
                           have q73 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q12 q21 16 _ 71 rfl rfl) (Tropic.Op.maxY q12 b (Tropic.Op.neg q12 b))
                           have q75 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q12 q21 18 q16 71 rfl rfl) (Tropic.Op.minX q12 q13 (-qi1 + q3))
                           have q76 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 18)) q75 2
                           have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 16 _ 71 rfl rfl) _ _ q51 _ _ (Tropic.spot_intro q12 q21 15 (|b|) 71 rfl rfl)
                             (@Tropic.Op.subRow q12 _ _))) _ (Tropic.Lin.rzTimes _ _ _ q56 2)
                           have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ q66 b _ (Tropic.spot_intro q12 q21 13 b 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 15 (|b|) 71 rfl rfl)
                             (@Tropic.Op.subRow q12 _ b))) _ q90
                           have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q21 _ (@Tropic.Lin.rzTimes q12 q21 _ (@Tropic.Lin.rzNeg q12 q21 _ q22) 2) _ q52) _ q91
                           have q93 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q7 _ (@Tropic.spot_intro q12 q21 21 q7 71 rfl rfl) q3 _ (Tropic.spot_intro q12 q21 4 q3 71 rfl rfl) qi1 _
                             (Tropic.spot_intro q12 q21 1 qi1 71 rfl rfl) (@Tropic.Op.subRow q12 qi1 q3))) 2
                           have q94 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q18 _ (Tropic.spot_intro q12 q21 22 q18 71 rfl rfl) q13 _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) q8 _
                             (@Tropic.spot_intro q12 q21 23 q8 71 rfl rfl) (@Tropic.Op.subRow q12 q8 q13))) 2
                           have q95 := Tropic.Lin.rzPlus _ _ _ q94 _ (@Tropic.Lin.rzTimes q12 q21 _ (@Tropic.Lin.radd q12 q21 q19 _ (@Tropic.spot_intro q12 q21 24 q19 71 rfl rfl) q7 _ (@Tropic.spot_intro q12 q21 21 q7 71 rfl rfl) q8 _
                             (@Tropic.spot_intro q12 q21 23 q8 71 rfl rfl) (@Tropic.Op.subRow q12 q8 q7)) 2)
                           have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q21 _ (@Tropic.Lin.rzTimes q12 q21 _ (@Tropic.Lin.rzNeg q12 q21 _ q24) 2) _ q59) _ (Tropic.Lin.rzPlus _ _ _ q93 _ q95)
                           have q97 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q92 _ q96)
                           have q98 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 2)) q65 3
                           have q99 := Tropic.Lin.plus _ _ _ _ _ q98 (Tropic.Pack.spot (Nat.pow 71 14)) q67
                           have q100 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q12 q21 22 q18 71 rfl rfl) (Tropic.Op.maxX q12 q13 q7)
                           have q101 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 22)) q100 2
                           have q112 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q21 9 q15 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 10 q9 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) (Tropic.Op.subRow q12 q13 q9)
                           have q113 := Tropic.Lin.rzPlus _ _ _ q112 _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 11 _ 71 rfl rfl) q9 _ (Tropic.spot_intro q12 q21 10 q9 71 rfl rfl) _ _
                             (@Tropic.spot_intro q12 q21 8 _ 71 rfl rfl) (@Tropic.Op.subRow q12 _ q9)))
                           have q114 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ q70 _ _ q23 q4 _ (Tropic.spot_intro q12 q21 6 q4 71 rfl rfl) (@Tropic.Op.subRow q12 q4 _)) _
                             (@Tropic.Lin.radd q12 q21 qi1 _ (Tropic.spot_intro q12 q21 1 qi1 71 rfl rfl) q3 _ (Tropic.spot_intro q12 q21 4 q3 71 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 8 _ 71 rfl rfl) rfl)) _ q113
                           have q115 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q21 _ (@Tropic.Lin.rzNeg q12 q21 _ q22) _ (@Tropic.Lin.rzPlus q12 q21 _ (@Tropic.Lin.rzNeg q12 q21 _ q24) _ (@Tropic.Lin.rzNeg q12 q21 _ q25))) _ q114
                           have q116 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q115) (Tropic.Pack.spot (Nat.pow 71 2)) q65
                           have q118 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q12 q21 11 _ 71 rfl rfl) (Tropic.Op.minY q12 q13 (qi1 + q3))
                           have q135 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ q22) _ (@Tropic.Lin.rzPlus q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ (Tropic.spot_intro q12 q21 0 (-qi1) 71 rfl rfl) q3 _
                             (Tropic.spot_intro q12 q21 4 q3 71 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 17 _ 71 rfl rfl) rfl) _ q34)
                           have q136 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q17 _ (Tropic.spot_intro q12 q21 20 q17 71 rfl rfl) q5 _ (Tropic.spot_intro q12 q21 19 q5 71 rfl rfl) _ _
                             (@Tropic.spot_intro q12 q21 17 _ 71 rfl rfl) (@Tropic.Op.subRow q12 _ q5))) _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q7 _ (@Tropic.spot_intro q12 q21 21 q7 71 rfl rfl) q3 _
                             (Tropic.spot_intro q12 q21 4 q3 71 rfl rfl) qi1 _ (Tropic.spot_intro q12 q21 1 qi1 71 rfl rfl) (@Tropic.Op.subRow q12 qi1 q3)))
                           have q137 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q21 24 q19 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 21 q7 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 23 q8 71 rfl rfl) (Tropic.Op.subRow q12 q8 q7)
                           have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q18 _ (Tropic.spot_intro q12 q21 22 q18 71 rfl rfl) q13 _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) q8 _
                             (@Tropic.spot_intro q12 q21 23 q8 71 rfl rfl) (@Tropic.Op.subRow q12 q8 q13))) _ q137
                           have q139 := Tropic.Lin.rzPlus _ _ _ q135 _ (Tropic.Lin.rzPlus _ _ _ q136 _ q138)
                           have q140 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) q64
                           have q141 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q139) (Tropic.Pack.spot (Nat.pow 71 2)) q140
                           have q143 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ (Tropic.spot_intro q12 q21 0 (-qi1) 71 rfl rfl) q3 _ (Tropic.spot_intro q12 q21 4 q3 71 rfl rfl) _ _
                             (@Tropic.spot_intro q12 q21 17 _ 71 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q12 q21 _ q34)
                           have q144 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q21 _ (@Tropic.Lin.radd q12 q21 q17 _ (Tropic.spot_intro q12 q21 20 q17 71 rfl rfl) q5 _ (Tropic.spot_intro q12 q21 19 q5 71 rfl rfl) _ _
                             (@Tropic.spot_intro q12 q21 17 _ 71 rfl rfl) (@Tropic.Op.subRow q12 _ q5)) _ (@Tropic.Lin.radd q12 q21 q7 _ (Tropic.spot_intro q12 q21 21 q7 71 rfl rfl) q3 _ (Tropic.spot_intro q12 q21 4 q3 71 rfl rfl) qi1 _
                             (Tropic.spot_intro q12 q21 1 qi1 71 rfl rfl) (@Tropic.Op.subRow q12 qi1 q3))) _ (@Tropic.Lin.rzPlus q12 q21 _ (@Tropic.Lin.radd q12 q21 q18 _ (Tropic.spot_intro q12 q21 22 q18 71 rfl rfl) q13 _
                             (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) q8 _ (Tropic.spot_intro q12 q21 23 q8 71 rfl rfl) (@Tropic.Op.subRow q12 q8 q13)) _ (@Tropic.Lin.rzNeg q12 q21 _ q137))
                           have q145 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q143) _ q144
                           have q146 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) q30
                           have q147 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q145) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))) q146
                           have q152 := Tropic.spot_intro q12 q21 17 (-qi1 + q3) 71 rfl rfl
                           have q153 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q21 20 q17 71 rfl rfl) _ _ (Tropic.spot_intro q12 q21 19 q5 71 rfl rfl) _ _ q152 (Tropic.Op.subRow q12 (-qi1 + q3) q5)
                           have q154 := Tropic.Lin.rzPlus _ _ _ q153 _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q4 _ (Tropic.spot_intro q12 q21 6 q4 71 rfl rfl) q5 _ (Tropic.spot_intro q12 q21 19 q5 71 rfl rfl) _ _
                             (@Tropic.spot_intro q12 q21 25 _ 71 rfl rfl) rfl))
                           have q155 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ (Tropic.spot_intro q12 q21 0 (-qi1) 71 rfl rfl) q3 _ (Tropic.spot_intro q12 q21 4 q3 71 rfl rfl) _ _
                             (@Tropic.spot_intro q12 q21 17 _ 71 rfl rfl) rfl)) _ q154
                           have q156 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q21 _ q22 _ (@Tropic.Lin.rzNeg q12 q21 _ q25)) _ q155
                           have q157 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q6 _ (@Tropic.spot_intro q12 q21 26 q6 71 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 25 _ 71 rfl rfl) q13 _
                             (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) (@Tropic.Op.negRow q12 _))) _ (@Tropic.Lin.rzPlus q12 q21 _ (@Tropic.Lin.radd q12 q21 q7 _ (Tropic.spot_intro q12 q21 21 q7 71 rfl rfl) q3 _
                             (Tropic.spot_intro q12 q21 4 q3 71 rfl rfl) qi1 _ (Tropic.spot_intro q12 q21 1 qi1 71 rfl rfl) (@Tropic.Op.subRow q12 qi1 q3)) _ (@Tropic.Lin.rzNeg q12 q21 _ q137))
                           have q158 := Tropic.Lin.rzPlus _ _ _ q157 _ (@Tropic.Lin.rzPlus q12 q21 _ q112 _ q40)
                           have q159 := Tropic.Lin.ofZero _ _ false q20 _ (Tropic.Lin.rzPlus _ _ _ q156 _ q158)
                           have q182 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q12 q21 24 q19 71 rfl rfl) (Tropic.Op.maxY q12 q13 q7)
                           have q192 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q12 q21 22 q18 71 rfl rfl) (Tropic.Op.maxX q12 q13 q7)
                           have q194 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q4 _ (Tropic.spot_intro q12 q21 6 q4 71 rfl rfl) q5 _ (Tropic.spot_intro q12 q21 19 q5 71 rfl rfl) _ _
                             (@Tropic.spot_intro q12 q21 25 _ 71 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q6 _ (@Tropic.spot_intro q12 q21 26 q6 71 rfl rfl) _ _
                             (@Tropic.spot_intro q12 q21 25 _ 71 rfl rfl) q13 _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) (@Tropic.Op.negRow q12 _)))
                           have q195 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q21 _ (@Tropic.Lin.rzNeg q12 q21 _ q25) _ q34) _ q194
                           have q196 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q18 _ (Tropic.spot_intro q12 q21 22 q18 71 rfl rfl) q13 _ (Tropic.spot_intro q12 q21 2 q13 71 rfl rfl) q8 _
                             (Tropic.spot_intro q12 q21 23 q8 71 rfl rfl) (@Tropic.Op.subRow q12 q8 q13))) _ q112
                           have q197 := Tropic.Lin.rzPlus _ _ _ q195 _ (Tropic.Lin.rzPlus _ _ _ q196 _ q40)
                           have q198 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 2)) q43 3
                           have q236 := Tropic.Lin.ofGood _ _ true q15 false _ _ q70 (Tropic.Op.maxY q12 q13 (-qi1 - q3))
                           have q306 := fun (q1 : ¬q6 = q10) => have q129 := (fun (q127 : Tropic.Good q12 false false q20) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q12 q6 q10) q127) :); have q131 := (fun
                             (q33 : ¬Tropic.Good q12 false false q14) => have q45 := (Tropic.Lin.ofGood _ _ false q20 false _ _ (@Tropic.spot_intro q12 q21 7 _ 71 rfl rfl) (Tropic.Op.maxComp q12 q13 (-qi1 - q3) q33) :);
                             have q46 := (Tropic.Lin.plus _ _ _ _ _ q44 (Tropic.Pack.spot (Nat.pow 71 7)) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q20 _ q42) _ q46 :); have q71 := (Tropic.Step.of_zero _
                             (Tropic.Op.sub q12 q4 (-qi1 - q3)) true (Tropic.Op.maxComp q12 q13 (-qi1 - q3) q33) :); have q72 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 7)))
                             (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q70 q71) 2 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 16)) q73 _ q72 :); have q82 := (fun (q80 : Tropic.Good q12 true true q14) =>
                             have q81 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxX q12 q13 (-qi1 - q3)) q80 :); (q33 q81 :) :); have q84 := (fun (q49 : ¬Tropic.Cmp q12 q50 q14 q17) => have q77 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                             (Tropic.spot_intro q12 q21 20 q17 71 rfl rfl) q49 :); have q78 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) q77 2 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ q74 _
                             (Tropic.Lin.plus _ _ _ _ _ q76 _ q78) :); (Tropic.Lin.finish q12 q21 true q14 true (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.spot_intro q12 q21 5 q14 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 12)) (Tropic.Pack.spot (Nat.pow 71 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.Pack.spot (Nat.pow 71 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 15))))))
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 16)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 15)))))
                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 15)) 1))) 2) (Tropic.Pack.times
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 0))))) 2)))) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 6))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 7)) (Tropic.Pack.spot (Nat.pow 71 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6)))) 2))
                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 17))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 2))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 20)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 17)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 2)) (Tropic.Pack.spot (Nat.pow 71 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 16)) (Tropic.Pack.times
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 18)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) 2))))
                             (Tropic.Lin.plus _ _ _ _ _ q69 _ q79) 1 (@Tropic.checked q12 q21 _ 71 rfl rfl) q82 :) :); have q86 := (fun (q48 : ¬Tropic.Good q12 false false q16) => Tropic.Step.cmp_link _ _ _ _
                             (Classical.byContradiction q84) q33 (Tropic.Op.minComp _ _ _ q48) :); have q87 := (Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q12 q21 18 q16 71 rfl rfl) (Classical.byContradiction q86) :);
                             have q107 := (fun (q89 : ¬Tropic.Cmp q12 q50 q14 q19) => have q102 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q21 24 q19 71 rfl rfl) q89 :); have q103 := (Tropic.Lin.times _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 24))) q102 2 :); have q104 := (Tropic.Lin.plus _ _ _ _ _ q74 _ (Tropic.Lin.plus _ _ _ _ _ q101 _ q103) :); have q105 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.plus _ _ _ _ _ q97 _ q99) _ q104 :); (Tropic.Lin.finish q12 q21 true q14 true (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.spot_intro q12 q21 5 q14 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 1)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 12)) (Tropic.Pack.spot (Nat.pow 71 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.Pack.spot (Nat.pow 71 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 16)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 15))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 15)) 1))) 2))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.Pack.spot (Nat.pow 71 2)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 7)) (Tropic.Pack.spot (Nat.pow 71 3))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 6)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 21)) (Tropic.Pack.spot (Nat.pow 71 4)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22)) (Tropic.Pack.spot
                             (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.Pack.spot (Nat.pow 71 21)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 2)) 3) (Tropic.Pack.spot (Nat.pow 71 14)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 71 16)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 22)) 2) (Tropic.Pack.times
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 24))) 2)))) q105 1 (@Tropic.checked q12 q21 _ 71 rfl rfl) q82 :) :); have q109 := (fun (q88 : ¬Tropic.Good q12 false false q18) => Tropic.Step.cmp_link _ _ _ _
                             (Classical.byContradiction q107) q33 (Tropic.Op.maxComp q12 q13 q7 q88) :); have q110 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q12 q21 22 q18 71 rfl rfl) (Classical.byContradiction q109) :);
                             have q122 := (fun (q111 : ¬Tropic.Cmp q12 q50 q14 q15) => have q117 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q21 9 q15 71 rfl rfl) q111 :); have q119 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9))) q117 (Tropic.Pack.spot (Nat.pow 71 11)) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 7)))
                             (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q70 q71) _ q119 :); (Tropic.Lin.finish q12 q21 true q14 true (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.spot_intro q12 q21 5 q14 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6)))))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 7)) (Tropic.Pack.spot (Nat.pow 71 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 1)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 71 11)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8)))))))) (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.plus (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9))) (Tropic.Pack.spot (Nat.pow 71 11))))) (Tropic.Lin.plus _ _ _ _ _ q116 _ q120) 0
                             (@Tropic.checked q12 q21 _ 71 rfl rfl) q82 :) :); have q123 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q122) q33 :); have q124 := (Tropic.Lin.ofGood _ _ false q20 true _ _
                             (@Tropic.spot_intro q12 q21 11 _ 71 rfl rfl) (Tropic.Op.minComp _ _ _ q123) :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 22)) q110 (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 11))) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 18))) q87 _ q125 :); (Tropic.Lin.finish q12 q21 false q20 true (Tropic.Pack.spot (Nat.pow 71 28))
                             (Tropic.spot_intro q12 q21 28 q20 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0))
                             (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 7)) (Tropic.Pack.spot (Nat.pow 71 3))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 6)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 25))))))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 26)) (Tropic.Pack.spot (Nat.pow 71 25))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22)) (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 23))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 1)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8)))))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 11)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8)))) (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 23)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 27))))) (Tropic.Pack.swap
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 28)) (Tropic.Pack.spot (Nat.pow 71 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 26))))))))) (Tropic.Pack.plus (Tropic.Pack.times
                             (Tropic.Pack.spot (Nat.pow 71 2)) 2) (Tropic.Pack.spot (Nat.pow 71 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 11)))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q126) 0 (@Tropic.checked q12 q21 _ 71 rfl rfl) q129 :) :); have q132 := (Tropic.Step.of_zero _ _ true
                             (Classical.byContradiction q131) :); have q133 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q12 q21 5 q14 71 rfl rfl) q132 :); have q162 := (fun (q160 : Tropic.Cmp q12 q50 q20 q14) =>
                             Tropic.Step.cmp_link _ _ _ _ q160 q129 (Classical.byContradiction q131) :); have q163 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q21 5 q14 71 rfl rfl) q162 :);
                             have q164 := (Tropic.Lin.plus _ _ _ _ _ q44 (Tropic.Pack.spot (Nat.pow 71 5)) q163 :); have q199 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q12 q21 5 q14 71 rfl rfl)
                             (Classical.byContradiction q131) :); have q200 := (Tropic.Lin.plus _ _ _ _ _ q198 (Tropic.Pack.spot (Nat.pow 71 5)) q199 :); have q201 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.ofZero _ _ false q20 _ q197) _ q200 :); have q233 := (fun (q134 : Tropic.Good q12 false false q15) => have q171 := (fun (q170 : Tropic.Cmp q12 q50 q20 q15) =>
                             Tropic.Step.cmp_link _ _ _ _ q170 q129 q134 :); have q172 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q21 9 q15 71 rfl rfl) q171 :); have q189 := (fun
                             (q142 : ¬Tropic.Good q12 false false q16) => have q148 := (Tropic.Step.of_zero _ q17 true (Tropic.Op.minComp _ _ _ q142) :); have q149 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _
                             (Tropic.spot_intro q12 q21 20 q17 71 rfl rfl) q148 :); have q167 := (fun (q165 : Tropic.Cmp q12 q50 q20 q17) => Tropic.Step.cmp_link _ _ _ _ q165 q129 (Tropic.Op.minComp _ _ _ q142) :);
                             have q168 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q21 20 q17 71 rfl rfl) q167 :); have q177 := (fun (q151 : ¬Tropic.Cmp q12 q50 q20 q19) =>
                             have q169 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q21 24 q19 71 rfl rfl) q151 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 24)) q169 (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 9))) q172 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) q168 _ q173 :); have q175 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.plus _ _ _ _ _ q159 _ q164) _ q174 :); (Tropic.Lin.finish q12 q21 false q20 true (Tropic.Pack.spot (Nat.pow 71 28)) (Tropic.spot_intro q12 q21 28 q20 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6))))))
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17)))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 20)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17)))) (Tropic.Pack.swap
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 6)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 25)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 26)) (Tropic.Pack.spot (Nat.pow 71 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 21)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 71 23)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 27))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 71 28)) (Tropic.Pack.spot (Nat.pow 71 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 26))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 2)) 2) (Tropic.Pack.spot
                             (Nat.pow 71 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9)))))) q175 0
                             (@Tropic.checked q12 q21 _ 71 rfl rfl) q129 :) :); have q179 := (fun (q150 : ¬Tropic.Good q12 false false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q177) q129
                             (Tropic.Op.maxComp q12 q13 q7 q150) :); have q180 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q179) :); have q181 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _
                             (Tropic.spot_intro q12 q21 22 q18 71 rfl rfl) q180 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 22))) q181 (Tropic.Pack.spot (Nat.pow 71 24)) q182 :);
                             have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) q149 _ q183 :); have q187 := (fun (q185 : Tropic.Good q12 true true q16) => have q186 := (Tropic.Step.sign_zero _ q16
                             (Tropic.Op.minX q12 q13 (-qi1 + q3)) q185 :); (q142 q186 :) :); (Tropic.Lin.finish q12 q21 true q16 true (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.spot_intro q12 q21 18 q16 71 rfl rfl) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 20)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 21)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22)) (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))) (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 22))) (Tropic.Pack.spot (Nat.pow 71 24))))) (Tropic.Lin.plus _ _ _ _ _ q147 _ q184) 0
                             (@Tropic.checked q12 q21 _ 71 rfl rfl) q187 :) :); have q190 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q189) :); have q191 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _
                             (Tropic.spot_intro q12 q21 18 q16 71 rfl rfl) q190 :); have q204 := (fun (q202 : Tropic.Cmp q12 q50 q20 q16) => Tropic.Step.cmp_link _ _ _ _ q202 q129 (Classical.byContradiction q189) :);
                             have q205 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q21 18 q16 71 rfl rfl) q204 :); have q207 := (Tropic.Lin.ofGood _ _ false q20 true _ _
                             (Tropic.spot_intro q12 q21 9 q15 71 rfl rfl) q134 :); have q211 := (fun (q193 : ¬Tropic.Cmp q12 q50 q20 q18) => have q206 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                             (Tropic.spot_intro q12 q21 22 q18 71 rfl rfl) q193 :); have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 22)) q206 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9))) q207 :);
                             have q209 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 18))) q205 _ q208 :); (Tropic.Lin.finish q12 q21 false q20 true (Tropic.Pack.spot (Nat.pow 71 28))
                             (Tropic.spot_intro q12 q21 28 q20 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 71 5)) (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot
                             (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 6)) (Tropic.Pack.spot
                             (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 25))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 26)) (Tropic.Pack.spot (Nat.pow 71 25)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22)) (Tropic.Pack.spot
                             (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 23)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 27))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 28)) (Tropic.Pack.spot (Nat.pow 71 27))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 26)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 2)) 3) (Tropic.Pack.spot (Nat.pow 71 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 18)))
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9)))))) (Tropic.Lin.plus _ _ _ _ _ q201 _ q209) 0 (@Tropic.checked q12 q21 _ 71 rfl rfl) q129 :) :);
                             have q212 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q211) q129 :); have q213 := (Tropic.Step.of_zero _ q19 true (Tropic.Op.maxComp q12 q13 q7 q212) :);
                             have q214 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q12 q21 24 q19 71 rfl rfl) q213 :); have q215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 22)) q192 (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 24))) q214 :); have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 18))) q191 _ q215 :); have q222 := (fun (q220 : Tropic.Cmp q12 q50 q20 q19) =>
                             Tropic.Step.cmp_link _ _ _ _ q220 q129 (Tropic.Op.maxComp q12 q13 q7 q212) :); have q223 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q21 24 q19 71 rfl rfl) q222 :);
                             have q224 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 24)) q223 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9))) q172 :); have q228 := (fun (q218 : ¬Tropic.Cmp q12 q50 q20 q17) =>
                             have q219 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q21 20 q17 71 rfl rfl) q218 :); have q225 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 20))) q219 _ q224 :); have q226 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q159 _ q164) _ q225 :); (Tropic.Lin.finish q12 q21 false q20 true (Tropic.Pack.spot (Nat.pow 71 28))
                             (Tropic.spot_intro q12 q21 28 q20 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0))
                             (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.Pack.spot (Nat.pow 71 2)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 4)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 20)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 6)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 25)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 26)) (Tropic.Pack.spot (Nat.pow 71 25))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 21)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23)))))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))) (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 23)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 27))))) (Tropic.Pack.swap
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 28)) (Tropic.Pack.spot (Nat.pow 71 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 26))))))))) (Tropic.Pack.plus (Tropic.Pack.times
                             (Tropic.Pack.spot (Nat.pow 71 2)) 2) (Tropic.Pack.spot (Nat.pow 71 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 24))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9)))))) q226 0 (@Tropic.checked q12 q21 _ 71 rfl rfl) q129 :) :); have q231 := (fun (q217 : Tropic.Good q12 true true q17) =>
                             have q229 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.minY q12 q13 (-qi1 + q3)) q217 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q228) q129 q229 :) :); (Tropic.Lin.finish q12 q21 true q17 true
                             (Tropic.Pack.spot (Nat.pow 71 20)) (Tropic.spot_intro q12 q21 20 q17 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0))
                             (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot (Nat.pow 71 19)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 20)) (Tropic.Pack.spot
                             (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 21)) (Tropic.Pack.spot (Nat.pow 71 4)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22)) (Tropic.Pack.spot (Nat.pow 71 2)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 23))))))) (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22)) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 24)))))) (Tropic.Lin.plus _ _ _ _ _ q141 _ q216) 0 (@Tropic.checked q12 q21 _ 71 rfl rfl) q231 :) :); have q234 := (Tropic.Step.of_zero _ (Tropic.Op.sub q12 (qi1 + q3) q9) true
                             (Tropic.Op.minComp _ _ _ q233) :); have q235 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q12 q21 11 _ 71 rfl rfl) q234 :); have q237 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                             (Nat.pow 71 7)) q236 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 11))) q235 :); have q238 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 5))) q133 _ q237 :); have q304 := (fun
                             (q239 : Tropic.Good q12 true true q15) => have q251 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.minX q12 q13 (qi1 + q3)) q239 :); have q252 := (fun (q250 : Tropic.Cmp q12 q50 q20 q15) =>
                             Tropic.Step.cmp_link _ _ _ _ q250 q129 q251 :); have q253 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q21 9 q15 71 rfl rfl) q252 :); have q269 := (fun
                             (q240 : ¬Tropic.Good q12 false false q16) => have q241 := (Tropic.Step.of_zero _ q17 true (Tropic.Op.minComp _ _ _ q240) :); have q242 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _
                             (Tropic.spot_intro q12 q21 20 q17 71 rfl rfl) q241 :); have q247 := (fun (q245 : Tropic.Cmp q12 q50 q20 q17) => Tropic.Step.cmp_link _ _ _ _ q245 q129 (Tropic.Op.minComp _ _ _ q240) :);
                             have q248 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q21 20 q17 71 rfl rfl) q247 :); have q258 := (fun (q244 : ¬Tropic.Cmp q12 q50 q20 q19) =>
                             have q249 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q21 24 q19 71 rfl rfl) q244 :); have q254 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 24)) q249 (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 9))) q253 :); have q255 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) q248 _ q254 :); have q256 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.plus _ _ _ _ _ q159 _ q164) _ q255 :); (Tropic.Lin.finish q12 q21 false q20 true (Tropic.Pack.spot (Nat.pow 71 28)) (Tropic.spot_intro q12 q21 28 q20 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6))))))
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17)))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 20)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17)))) (Tropic.Pack.swap
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 6)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 25)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 26)) (Tropic.Pack.spot (Nat.pow 71 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 21)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 71 23)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 27))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 71 28)) (Tropic.Pack.spot (Nat.pow 71 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 26))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 2)) 2) (Tropic.Pack.spot
                             (Nat.pow 71 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9)))))) q256 0
                             (@Tropic.checked q12 q21 _ 71 rfl rfl) q129 :) :); have q260 := (fun (q243 : ¬Tropic.Good q12 false false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q258) q129
                             (Tropic.Op.maxComp q12 q13 q7 q243) :); have q261 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q260) :); have q262 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _
                             (Tropic.spot_intro q12 q21 22 q18 71 rfl rfl) q261 :); have q263 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 22))) q262 (Tropic.Pack.spot (Nat.pow 71 24)) q182 :);
                             have q264 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) q242 _ q263 :); have q267 := (fun (q265 : Tropic.Good q12 true true q16) => have q266 := (Tropic.Step.sign_zero _ q16
                             (Tropic.Op.minX q12 q13 (-qi1 + q3)) q265 :); (q240 q266 :) :); (Tropic.Lin.finish q12 q21 true q16 true (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.spot_intro q12 q21 18 q16 71 rfl rfl) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 20)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 21)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22)) (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))) (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 22))) (Tropic.Pack.spot (Nat.pow 71 24))))) (Tropic.Lin.plus _ _ _ _ _ q147 _ q264) 0
                             (@Tropic.checked q12 q21 _ 71 rfl rfl) q267 :) :); have q270 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q269) :); have q271 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _
                             (Tropic.spot_intro q12 q21 18 q16 71 rfl rfl) q270 :); have q275 := (fun (q273 : Tropic.Cmp q12 q50 q20 q16) => Tropic.Step.cmp_link _ _ _ _ q273 q129 (Classical.byContradiction q269) :);
                             have q276 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q21 18 q16 71 rfl rfl) q275 :); have q278 := (Tropic.Lin.ofGood _ _ false q20 true _ _
                             (Tropic.spot_intro q12 q21 9 q15 71 rfl rfl) q251 :); have q282 := (fun (q272 : ¬Tropic.Cmp q12 q50 q20 q18) => have q277 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                             (Tropic.spot_intro q12 q21 22 q18 71 rfl rfl) q272 :); have q279 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 22)) q277 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9))) q278 :);
                             have q280 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 18))) q276 _ q279 :); (Tropic.Lin.finish q12 q21 false q20 true (Tropic.Pack.spot (Nat.pow 71 28))
                             (Tropic.spot_intro q12 q21 28 q20 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 71 5)) (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot
                             (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 6)) (Tropic.Pack.spot
                             (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 25))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 26)) (Tropic.Pack.spot (Nat.pow 71 25)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22)) (Tropic.Pack.spot
                             (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 23)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 27))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 28)) (Tropic.Pack.spot (Nat.pow 71 27))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 26)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 2)) 3) (Tropic.Pack.spot (Nat.pow 71 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 18)))
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9)))))) (Tropic.Lin.plus _ _ _ _ _ q201 _ q280) 0 (@Tropic.checked q12 q21 _ 71 rfl rfl) q129 :) :);
                             have q283 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q282) q129 :); have q284 := (Tropic.Step.of_zero _ q19 true (Tropic.Op.maxComp q12 q13 q7 q283) :);
                             have q285 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q12 q21 24 q19 71 rfl rfl) q284 :); have q286 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 22)) q192 (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 24))) q285 :); have q287 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 18))) q271 _ q286 :); have q293 := (fun (q291 : Tropic.Cmp q12 q50 q20 q19) =>
                             Tropic.Step.cmp_link _ _ _ _ q291 q129 (Tropic.Op.maxComp q12 q13 q7 q283) :); have q294 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q21 24 q19 71 rfl rfl) q293 :);
                             have q295 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 24)) q294 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9))) q253 :); have q299 := (fun (q289 : ¬Tropic.Cmp q12 q50 q20 q17) =>
                             have q290 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q21 20 q17 71 rfl rfl) q289 :); have q296 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 20))) q290 _ q295 :); have q297 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q159 _ q164) _ q296 :); (Tropic.Lin.finish q12 q21 false q20 true (Tropic.Pack.spot (Nat.pow 71 28))
                             (Tropic.spot_intro q12 q21 28 q20 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0))
                             (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.Pack.spot (Nat.pow 71 2)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 4)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 20)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 6)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 25)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 26)) (Tropic.Pack.spot (Nat.pow 71 25))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 21)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23)))))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))) (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 23)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 27))))) (Tropic.Pack.swap
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 28)) (Tropic.Pack.spot (Nat.pow 71 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 26))))))))) (Tropic.Pack.plus (Tropic.Pack.times
                             (Tropic.Pack.spot (Nat.pow 71 2)) 2) (Tropic.Pack.spot (Nat.pow 71 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 24))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9)))))) q297 0 (@Tropic.checked q12 q21 _ 71 rfl rfl) q129 :) :); have q302 := (fun (q288 : Tropic.Good q12 true true q17) =>
                             have q300 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.minY q12 q13 (-qi1 + q3)) q288 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q299) q129 q300 :) :); (Tropic.Lin.finish q12 q21 true q17 true
                             (Tropic.Pack.spot (Nat.pow 71 20)) (Tropic.spot_intro q12 q21 20 q17 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0))
                             (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot (Nat.pow 71 19)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 20)) (Tropic.Pack.spot
                             (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 21)) (Tropic.Pack.spot (Nat.pow 71 4)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22)) (Tropic.Pack.spot (Nat.pow 71 2)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 71 23))))))) (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22)) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 71 24)))))) (Tropic.Lin.plus _ _ _ _ _ q141 _ q287) 0 (@Tropic.checked q12 q21 _ 71 rfl rfl) q302 :) :);
                             (Tropic.Lin.finish q12 q21 true q15 true (Tropic.Pack.spot (Nat.pow 71 9)) (@Tropic.spot_intro _ _ 9 _ 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 5))
                                (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 71 7)) (Tropic.Pack.spot (Nat.pow 71 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 1))
                                (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9))
                                (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 11)) (Tropic.Pack.spot (Nat.pow 71 10)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 5))) (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 71 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 11)))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q238) 0 (@Tropic.checked q12 q21 _ 71 rfl rfl) q304 :)
                           exact Classical.byContradiction q306)
  rwa [this] at h

abbrev warm := Q 501000000
abbrev wGoal (G : Scale) := G.res (Q 500000000)

open Classical in
def markMore (r : Reads) (u : Pairing) : Reads := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Bool × Fin (delta% ρ.2)) × Finset (Bool × Fin (delta% (delta% ρ.1).2))) (fun ρ => Finset (Bool × Fin (delta% (delta% (delta% ρ.1).1).2)))
  (fun ρ => insert (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × ℕ) × Bool × Fin (delta% ρ.2)) (fun ρ => Finset (Bool × Fin (delta% (delta% ρ.1).2))) Reads (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
  (fun ρ => Bool × Fin (delta% ρ.2)) Pairing (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) u) r) Reads (by
                                                      (set_option backward.isDefEq.respectTransparency false in
                                                       have q33 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                                         (@Transfer.tr_std q1 Type Bool) :); have q31 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                         (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :); have q30 := (fun (q9 : Reidx q1)
                                                         (q10 : (i : ShelfModel.Sample) → Bool × Fin (q2 (q9.run i))) (q11 : Rep q9.stage u q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _
                                                         (fun i => Bool) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type Bool) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                         (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 (q9.run i))) q12 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                         (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q2 q3 q9))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :);
                                                         have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q14 :);
                                                         have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q15 :); have q29 := (fun (q17 : Reidx q9.stage) (q18 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q2 (q9.run
                                                         (q17.run i))))) (q19 : Rep q17.stage r q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q2 (q9.run (q17.run i)))
                                                         (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q9) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Bool × Fin ρ.2) Pairing _ u _ (fun i => q10
                                                         (q17.run i)) q20 (Rep.reidx q11 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset (Bool × Fin ρ.1.2)) Reads _ r _ q18 q21 q19 :);
                                                         have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q17.stage)
                                                         (@Transfer.tr_std q17.stage Type Bool) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 (q9.run (q17.run i)))) q23
                                                         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q9) q17))) :);
                                                         have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i =>
                                                         Bool × Fin (q2 (q9.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q26 :);
                                                         have q28 := (@Transfer.Prog.fits q17.stage ((ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Bool × Fin ρ.2) × Finset (Bool × Fin ρ.1.2)) (fun ρ => Finset (Bool × Fin ρ.1.1.2)) (fun ρ =>
                                                         insert ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × ℕ) × Bool × Fin ρ.2) (fun ρ => Finset (Bool × Fin ρ.1.2)) Reads (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
                                                         Bool × Fin ρ.2) Pairing (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) u) r) Reads (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q17.run i))⟩, q10
                                                         (q17.run i)⟩, q18 i⟩) q22 q27 :); (Transfer.doneBase q17.stage _ q28 :) :); (Transfer.discharge _ _ Reads _ _ q16 q29 :) :); (Transfer.discharge _ _ Pairing _ _ q8 q30 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
                                                       exact Transfer.doneClose _ _ q33))

namespace Deck

/-- Statistics before slicing: through N can build positive reads
by appending singletons; through J, reads scaled by 1/N vanish;
singleton energy nondegenerate at price, and tails controlled at two scales. -/
structure First (d : Deck E) : Prop where
  add (r u) (h : u ∉ r) :
    d.Y (markMore r u) plus ≈ᵣ[nGoal G] d.Y r plus + d.X u plus
  zero : d.Y ∅ plus ≈ᵣ[nGoal G] 0
  low (u) : ¬ (d.X u plus).energy ≺ₐ[price G] 1
  high (u) : (d.X u plus).Mild (price G)
  short (r) : pool.on (d.Y r plus) ≈ᵣ[jGoal G] 0
  tail (u) : burn (d.X u plus) clip ≺ₐ[dGoal G] 1
  warm_tail (u) : burn (d.X u plus) warm ≺ₐ[wGoal G] 1

variable {d : Deck E}

theorem First.copy (h : d.First) {e : Deck E} (k : e.base = d.base) : e.First := by
  have x : e.X = d.X := by unfold X Deck.x; rw [k]
  have y : e.Y = d.Y := by unfold Y; rw [k]
  constructor
  · rw [x,y]; exact h.add
  · rw [y]; exact h.zero
  · rw [x]; exact h.low
  · rw [x]; exact h.high
  · rw [y]; exact h.short
  · rw [x]; exact h.tail
  · rw [x]; exact h.warm_tail

theorem First.mild (h : d.First) (u s) : (d.X u s).Mild (price G) := by
  have e := (d.X_beam u plus).opp.energy
  rw [rev_plus] at e
  rcases signs s with rfl|rfl
  · exact h.high u
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Scale.R.val (Scale.res G (Scale.v locPrice))
     let q6 := Scale.R.val (Ray.energy (X d u minus))
     let q7 := Tropic.Step.one q4
     have q9 := @Nat.le_of_ble_eq_true (Nat.succ 100) 509000000 rfl
     have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 100) (Q 509000000) q7) (@Iff.refl _) (Q_gap q9)
     have q11 := Tropic.Step.cmp_link q4 (Scale.v polish) (Q 509000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
     let q13 := Scale.R.val (Ray.energy (X d u plus))
     let q14 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q13
     let q15 := q13 - q6
     let q16 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q6) fun h => q13)) (Tropic.fork q4 3 (fun h => q14) (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4)
       fun h => q15)) }
     have q17 := Tropic.spot_intro q4 q16 4 (Tropic.Step.zero q4) 11 rfl rfl
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q13 11 rfl rfl) _ _ q17 (Tropic.Op.subRow q4 (Tropic.Step.zero q4) q13)
     have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q15 _ (@Tropic.spot_intro q4 q16 5 q15 11 rfl rfl) q6 _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) q13 _
       (Tropic.spot_intro q4 q16 2 q13 11 rfl rfl) (@Tropic.Op.subRow q4 q13 q6))) _ (@Tropic.Lin.rzNeg q4 q16 _ q18)
     have q25 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
     have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q17 q25)
     have q30 := fun (q28 : Tropic.Cmp q4 (Scale.R.val (Scale.res G (Scale.v polish))) q7 q15) => Iff.mp (@Iff.refl _) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q28)
     have q40 := @Iff.mp _ (Tropic.Good q4 true false q6) (@RTrop.le G 0 (Ray.energy (X d u minus))) (@Ray.energy_nonneg G κ C E (X d u minus))
     have q51 := @RTrop.grow G (price G) (Ray.energy (X d u plus)) 1
     have q52 := @Iff.mp _ (Tropic.Cmp q4 q5 q13 q7) q51 (@high _ qi1 _ _ _ _ h u)
     have q56 := fun (q1 : ¬Ray.Mild (price G) (X d u minus)) => have q8 := (fun (q2 : Tropic.Cmp q4 q5 q6 q7) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q2) :); have q35 := (fun (q27 : Tropic.Promo q4 false q6 q15) =>
       have q31 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ (Tropic.Step.promo_cmp _ _ _ _ q27) (Tropic.Step.cmp_z _ _ _ _ q8) :); have q32 := (Tropic.Mag.strong _ _ q5 _ _ _ (Tropic.spot_intro q4 q16 5 q15 11 rfl rfl) _ _
       (Tropic.spot_intro q4 q16 0 q7 11 rfl rfl) q30 q31 :); have q33 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q15 11 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q27) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q4 q5) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q7 11 rfl rfl) _ _
       (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q32 _ q33) (@Tropic.checked q4 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q4 q16 5 q15 11 rfl rfl) q35 :); have q42 := (fun (q39 : Tropic.Good q4 true true q6) => Tropic.Step.cmp_z _ _ _ _ q8 (Tropic.Step.sign_zero _ _ q40 q39) :); have q44 := (fun
       (q23 : ¬Tropic.Promo q4 false q6 q14) => have q37 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) q23 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q36 (Tropic.Pack.spot
       (Nat.pow 11 3)) q37 :); (Tropic.Lin.finish q4 q16 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
       (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3))))
       (Tropic.Lin.plus _ _ _ _ _ q26 _ q38) 0 (@Tropic.checked q4 q16 _ 11 rfl rfl) q42 :) :); have q45 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q44) :); have q47 := (fun (q12 : ¬Tropic.Cmp q4
       (Tropic.Step.two q4) q14 q13) => have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q16 2 q13 11 rfl rfl) q12 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4))
       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q17 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q18) _ q21 :); (Tropic.Lin.finish q4 q16 true q14 false
       (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q4 _ 3 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) q22 0 (@Tropic.checked q4 q16 _ 11 rfl rfl) q45 :) :);
       have q48 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q44) :); have q49 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q48 (Tropic.Step.cmp_z _ _ _ _ q8) :); have q50 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q47) q49 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q13 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 0 q7 11 rfl rfl) q52 q50 (Tropic.Mag.rootMark q4 q5) :);
       have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q4 q16 q5 _ (@Tropic.Mag.weak q4 q16 q5 _ q6 _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) q14 _ (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) q48
       (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q4 q5)) _ (@Tropic.Mag.weak q4 q16 q5 _ q14 _ (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) q13 _ (Tropic.spot_intro q4 q16 2 q13 11 rfl rfl) (Classical.byContradiction q47) q49
       (Tropic.Mag.twoMark q4 q5))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q8 q11 _ q54 (@Tropic.checked q4 q16 _ 11 rfl rfl) :);
       (Tropic.Mag.finish _ _ q55 :)
     exact Classical.byContradiction q56)

theorem First.burn_clip (h : d.First) (u s) : burn (d.X u s) clip ≺ₐ[dGoal G] 1 := by
  have e := burn_beam (d.X_beam u plus) clip
  rw [rev_plus] at e
  rcases signs s with rfl|rfl
  · exact h.tail u
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := burn (X d u minus) clip
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Q 503500000
     let q7 := Tropic.Step.one q5
     have q8 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 509000000 rfl
     have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 509000000) q7) (@Iff.refl _) (Q_gap q8)
     let q10 := Scale.v polish
     have q11 := Tropic.Step.cmp_link q5 q10 (Q 509000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
     have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have q13 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q7) (@Iff.refl _) (Q_gap q12)
     let q14 := Scale.R.val (Scale.res G δ)
     let q15 := δ - q14
     let q16 := Tropic.Step.cost q5 q14
     let q17 := Tropic.Step.cost q5 q10
     let q18 := Scale.R.val (Scale.res G q10)
     have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q20 := Tropic.Op.sub q5 2 q10
     let q21 := Scale.R.val (burn (X d u plus) clip)
     let q22 := Scale.R.val q2
     let q23 := q21 - q22
     let q24 := q10 - q18
     let q25 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q21
     let q26 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q15) fun h => q7) (Tropic.fork q5 2 (fun h => q16) (Tropic.fork q5 3 (fun h => q14) fun h =>
                                        Q 510000000))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q6) fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 7 (fun h => Q 509000000) (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5
                                        (Q 509000000)) fun h => q17)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q18) fun h => q18) (Tropic.fork q5 12 (fun h => q10) (Tropic.fork q5 13 (fun h =>
       q20) fun h => q23))) (Tropic.fork q5 17 (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q24) fun h => 2)) (Tropic.fork q5 18 (fun h => q21) (Tropic.fork q5 19 (fun h => q25) fun h => Tropic.Step.zero q5)))) }
     have q27 := Tropic.spot_intro q5 q26 4 (Q 510000000) 15 rfl rfl
     have q28 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G)) q6)
     have q29 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
     have q30 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) q29
     have q31 := Tropic.checked q5 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl
     have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) _ _ q27 q13 q11 _ q30 q31
     have q35 := fun (q33 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q33)
     let q36 := Tropic.Step.two q5
     have q37 := Tropic.spot_intro q5 q26 6 (Tropic.Step.cost q5 q6) 15 rfl rfl
     have q38 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G)) q6)
     have q39 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 5 q6 15 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q5 q6) q35 q38
     have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q26 _ q6 _ (@Tropic.spot_intro q5 q26 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q6 q28)) _ q39
     have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q26 _ _ (@Tropic.Mag.ofOne q5 q26 _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl))) _ q40
     have q43 := Tropic.spot_intro q5 q26 7 (Q 509000000) 15 rfl rfl
     have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q26 _ _ (@Tropic.Mag.ofOne q5 q26 _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl))) _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.marked q5 q26 _ _ _
       (@Tropic.spot_intro q5 q26 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28))) _ (@Tropic.Mag.weak q5 q26 _ q36 _ _ q43 _ _ (@Tropic.spot_intro q5 q26 8 _ 15 rfl rfl) (@Tropic.Step.cost_lb q5 _)
       (Tropic.Step.cmp_z _ _ _ _ q9) q38))
     have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) _ _ q43 q9 q11 _ q44 (@Tropic.checked q5 q26 _ 15 rfl rfl)
     have q47 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q6 q7) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 5 q6 15 rfl rfl) q3 q11 _ q41
       (@Tropic.checked q5 q26 _ 15 rfl rfl) :); have q46 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q42) q45 :); (Tropic.Mag.finish _ _ q46 :)
     have q48 := Tropic.Op.impApp _ _ (@Scale.res_approx G δ) (Classical.byContradiction q47)
     have q49 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q15) (@Iff.refl _) q48
     have q51 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.radd q5 q26 q15 _ (@Tropic.spot_intro q5 q26 0 q15 15 rfl rfl) q14 _ (Tropic.spot_intro q5 q26 3 q14 15 rfl rfl) q6 _
       (Tropic.spot_intro q5 q26 5 q6 15 rfl rfl) (@Tropic.Op.subRow q5 q6 q14)))
     have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q26 16 q24 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 11 q18 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl) (Tropic.Op.subRow q5 q10 q18)
     have q55 := Tropic.Lin.rzPlus _ _ _ q54 _ (@Tropic.Lin.rzPlus q5 q26 _ (@Tropic.Lin.rscale q5 q26 _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
       (@Tropic.Lin.radd q5 q26 q20 _ (Tropic.spot_intro q5 q26 13 q20 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q10)))
     have q58 := fun (q56 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q56)
     have q59 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) (Classical.byContradiction q58)
     have q60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q59 2
     have q61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q55) _ q60
     have q65 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
     have q66 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q65)
     have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) _ _ q27 q13 q11 _ q66 q31
     have q69 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl)
     have q70 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q69)
     have q73 := fun (q71 : Tropic.Good q5 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q71)
     have q78 := fun (q68 : Tropic.Cmp q5 q36 q17 q7) => have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 9 q17 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) q68 q73 (Tropic.Mag.twoMark q5 q6) :);
       have q75 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 9 q17 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q70 _ q74) (@Tropic.checked q5 q26 _ 15 rfl rfl) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _
       (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q75 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) _ _ q43 q9 q11 _ q76
       (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :)
     have q79 := Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.cost_ub _ _ q78) q73
     have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) q79 (@Tropic.Mag.leftMark q5 _ _ _ q65)
     have q83 := fun (q64 : ¬Tropic.Cmp q5 (Scale.v G) q10 q7) => have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl) q64 q11 _ q80
       (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q81) :)
     have q84 := Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q83)
     have q85 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q24) (@Iff.refl _) q84
     have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.rscale q5 q26 _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2))) _
       (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.radd q5 q26 q20 _ (Tropic.spot_intro q5 q26 13 q20 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q10)))
     have q92 := fun (q88 : Tropic.Cmp q5 q36 q10 q7) => have q89 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 9 q17 15 rfl rfl) _ (@Tropic.Mag.plus q5 q26 q6 _ q70 _ (@Tropic.Mag.plus q5 q26 q6 _
       (@Tropic.Mag.weak q5 q26 q6 q36 q17 _ (Tropic.spot_intro q5 q26 9 q17 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl) (Tropic.Step.cost_ub _ _ q78) q73 (Tropic.Mag.twoMark q5 q6)) _
       (@Tropic.Mag.weak q5 q26 q6 q36 q10 _ (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) q88 q79 (Tropic.Mag.twoMark q5 q6)))) (@Tropic.checked q5 q26 _ 15 rfl rfl) :);
       have q90 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q89 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) _ _ q43 q9 q11 _ q90 (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :)
     have q93 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) q92
     have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q93 2
     have q99 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q26 _ (@Tropic.Lin.rscale q5 q26 _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
       (@Tropic.Lin.radd q5 q26 q20 _ (Tropic.spot_intro q5 q26 13 q20 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q10)))
     have q101 := @Iff.mp _ (Tropic.Good q5 true true q20) (Tropic.Op.leSub q5 2 q10) (Scale.two_le (QS 509000000))
     have q102 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q26 13 q20 15 rfl rfl) q101
     have q105 := fun (q98 : ¬Tropic.Promo q5 true q7 q10) => have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl) q98 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 12))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q102 :); (Tropic.Lin.finish q5 q26 true q7 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot
                                                                                                (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q103) 1
                                                                                                (@Tropic.checked q5 q26 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
     have q106 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q105)
     have q108 := fun (q86 : ¬Tropic.Cmp q5 q36 q10 q20) => have q95 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q26 13 q20 15 rfl rfl) q86 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q94 (Tropic.Pack.spot
       (Nat.pow 15 13)) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q87) _ q96 :);
       (Tropic.Lin.finish q5 q26 true q10 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 13)))) q97 0
          (@Tropic.checked q5 q26 _ 15 rfl rfl) q106 :)
     have q109 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q79
     have q111 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q69)
     have q112 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q26 9 q17 15 rfl rfl)
     have q113 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 9 q17 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl) (Tropic.Step.cost_ub _ _ q78) q73 (Tropic.Mag.twoMark q5 (Scale.v G))
     have q117 := fun (q63 : Tropic.Promo q5 true q20 q24) => have q110 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q63) q109 :); have q114 := (Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.plus q5 q26 _ _
       (@Tropic.Mag.weak q5 q26 _ q36 q10 _ (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl) q20 _ (Tropic.spot_intro q5 q26 13 q20 15 rfl rfl) (Classical.byContradiction q108) q79 (Tropic.Mag.twoMark q5 (Scale.v G))) _
       (@Tropic.Mag.weak q5 q26 _ q36 q20 _ (Tropic.spot_intro q5 q26 13 q20 15 rfl rfl) q24 _ (Tropic.spot_intro q5 q26 16 q24 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q63) q109 (Tropic.Mag.twoMark q5 (Scale.v G)))) :);
       have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q111 _ q112) _ q114 :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 16 q24 15 rfl rfl) _ _
       (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) q85 q110 _ q115 (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :)
     have q118 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 16 q24 15 rfl rfl) q117
     have q122 := fun (q120 : Tropic.Good q5 true false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q79 (Tropic.Step.sign_zero _ _ q120 q101)
     have q124 := fun (q53 : ¬Tropic.Promo q5 true q20 q18) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 11 q18 15 rfl rfl) q53 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 11))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))) q118 :); (Tropic.Lin.finish q5 q26 true q20 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q5 q26 13 q20 15 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                               (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))))
                                                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q119) 0 (@Tropic.checked q5 q26 _ 15 rfl rfl) q122 :)
     have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
     have q126 := Tropic.spot_intro q5 q26 10 (Tropic.Step.cost q5 q18) 15 rfl rfl
     have q127 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q6 q18)
     have q128 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 11 q18 15 rfl rfl) _ _ q126 (Tropic.Step.cost_lb q5 q18) (Tropic.Step.cmp_link _ q36 _ _ q125 q109) q127
     have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q26 _ q18 _ (@Tropic.spot_intro q5 q26 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ q6 q18 (@Tropic.Mag.rootMark q5 _))) _ q128
     have q130 := Tropic.Mag.plus _ _ _ _ q129 _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.weak q5 q26 _ q36 q17 _ (Tropic.spot_intro q5 q26 9 q17 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl)
       (Tropic.Step.cost_ub _ _ q78) q73 q127) _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.weak q5 q26 _ q36 q10 _ (Tropic.spot_intro q5 q26 12 q10 15 rfl rfl) q20 _ (Tropic.spot_intro q5 q26 13 q20 15 rfl rfl)
       (Classical.byContradiction q108) q79 q127) _ (@Tropic.Mag.weak q5 q26 _ q36 q20 _ (Tropic.spot_intro q5 q26 13 q20 15 rfl rfl) q18 _ (Tropic.spot_intro q5 q26 11 q18 15 rfl rfl) q125 q109 q127)))
     have q131 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 9 q17 15 rfl rfl) _ q130 (@Tropic.checked q5 q26 _ 15 rfl rfl)
     have q132 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q131
     have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) _ _ q43 q9 q11 _ q132 (@Tropic.checked q5 q26 _ 15 rfl rfl)
     have q136 := fun (q134 : Tropic.Cmp q5 q18 q7 q23) => Iff.mp (@Iff.refl _) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q134)
     have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.radd q5 q26 q23 _ (Tropic.spot_intro q5 q26 14 q23 15 rfl rfl) q22 _ (Tropic.spot_intro q5 q26 15 q22 15 rfl rfl) q21 _
       (@Tropic.spot_intro q5 q26 18 q21 15 rfl rfl) (@Tropic.Op.subRow q5 q21 q22))) _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.radd q5 q26 q25 _ (@Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) q21 _
       (@Tropic.spot_intro q5 q26 18 q21 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 20 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q21)))
     have q139 := Tropic.spot_intro q5 q26 20 (Tropic.Step.zero q5) 15 rfl rfl
     have q140 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
     have q141 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q138) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q139 q140)
     have q146 := fun (q144 : Tropic.Cmp q5 q14 q7 q21) => Iff.mp (@Iff.refl _) (@tail _ qi1 _ _ _ _ h u) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q144)
     have q148 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
     have q166 := @Iff.mp _ (Tropic.Good q5 true false q22) (@RTrop.le G 0 q2) (@burn_nn G κ C E (X d u minus) clip)
     have q174 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q69)
     have q177 := fun (q175 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q175)
     have q186 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 5 q6 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
     have q189 := fun (q184 : Tropic.Promo q5 true q6 q15) => have q185 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q184) q35 :); have q187 := (Tropic.Mag.weak _ _ _ q36 _ _
       (Tropic.spot_intro q5 q26 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 0 q15 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q184) q35 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q26 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) q49 q185 _ (Tropic.Mag.plus _ _ _ _ q186 _ q187) (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q188 :)
     have q190 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q15 15 rfl rfl) q189
     have q194 := fun (q182 : ¬Tropic.Promo q5 true q6 q14) => have q183 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 3 q14 15 rfl rfl) q182 :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 3))) q183 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q190 :); have q192 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q26 _ q6 _ (@Tropic.Lin.radd q5 q26 q15 _
       (@Tropic.spot_intro q5 q26 0 q15 15 rfl rfl) q14 _ (Tropic.spot_intro q5 q26 3 q14 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q26 5 q6 15 rfl rfl) (@Tropic.Op.subRow q5 q6 q14))) _ q191 :);
       (Tropic.Lin.finish q5 q26 true q6 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q26 5 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
          (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q192 0
          (@Tropic.checked q5 q26 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))) :)
     have q195 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q194)
     have q196 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 3 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 2 q16 15 rfl rfl) (Tropic.Step.cost_lb q5 q14) (Tropic.Step.cmp_link _ q36 _ _ q195 q35) (Tropic.Mag.rootMark q5 q36)
     have q197 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 3 q14 15 rfl rfl) q195 q35 (Tropic.Mag.rootMark q5 q36)
     have q199 := @Iff.mp _ (¬Tropic.Cmp q5 q36 q6 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q200 := Tropic.checked q5 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
     have q202 := fun (q173 : Tropic.Cmp q5 q36 q16 q7) => have q178 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 2 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) q173 q177 (Tropic.Mag.rootMark q5 q36) :);
       have q179 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 2 q16 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q174 _ q178) (@Tropic.checked q5 q26 _ 15 rfl rfl) :); have q180 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q5 q26 2 q16 15 rfl rfl) q179 :); have q181 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q69) _ q180 :); have q198 := (Tropic.Mag.plus _ _ _ _ q181 _ (Tropic.Mag.plus _ _ _ _ q196 _ q197) :);
       have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 5 q6 15 rfl rfl) q199 q11 _ q198 q200 :); (Tropic.Mag.finish _ _ q201 :)
     have q203 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 2 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 3 q14 15 rfl rfl) (Tropic.Step.cost_ub _ _ q202) q177 q127
     have q204 := Tropic.Mag.plus _ _ _ _ q203 _ (@Tropic.Mag.marked q5 q26 _ q6 _ q37 (@Tropic.Mag.leftMark q5 _ q6 q18 (@Tropic.Mag.rootMark q5 _)))
     have q215 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q194)
     have q221 := fun (q1 : ¬Much (dGoal G) q2 1) => have q155 := (fun (q154 : ¬Grow (dGoal G) 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q154) :); have q156 := (@Iff.mp _ (Tropic.Cmp q5 q14 q7 q22) (@RTrop.grow G (dGoal G) 1 q2)
       (Classical.byContradiction q155) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 15 q22 15 rfl rfl) q156 q11 (Tropic.Mag.rootMark q5 q14) :); have q162 := (fun
       (q143 : Tropic.Promo q5 false q22 q25) => have q153 := (fun (q147 : ¬Tropic.Cmp q5 q36 q25 q21) => have q149 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q26 18 q21 15 rfl rfl) q147 :);
       have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 20)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q139 q148) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))) q149 :); have q151 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q5 q26 _ q25 _ (@Tropic.Lin.radd q5 q26 q25 _ (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) q21 _ (Tropic.spot_intro q5 q26 18 q21 15 rfl rfl) _ _ q139 (@Tropic.Op.subRow q5 _ q21))) _ q150 :);
       (Tropic.Lin.finish q5 q26 true q25 false (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.Pack.spot
       (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))))) q151 0 (@Tropic.checked q5 q26 _ 15 rfl rfl)
       (Tropic.Step.promo_sign _ _ _ _ q143) :) :); have q157 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q143) (Tropic.Step.cmp_link _ _ _ _ q156 q11) :); have q158 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q153) q157 :); have q160 := (Tropic.Mag.plus _ _ _ _ q159 _ (@Tropic.Mag.plus q5 q26 q14 _ (@Tropic.Mag.weak q5 q26 q14 q36 q22 _ (Tropic.spot_intro q5 q26 15 q22 15 rfl rfl) q25 _
       (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q143) (Tropic.Step.cmp_link _ _ _ _ q156 q11) (@Tropic.Mag.twoMark q5 q14)) _ (@Tropic.Mag.weak q5 q26 q14 q36 q25 _
       (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) q21 _ (Tropic.spot_intro q5 q26 18 q21 15 rfl rfl) (Classical.byContradiction q153) q157 (@Tropic.Mag.twoMark q5 q14))) :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q26 18 q21 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) q146 q158 _ q160 (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q161 :) :); have q163 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) q162 :); have q168 := (fun (q165 : Tropic.Good q5 true true q22) => Tropic.Step.cmp_link _ _ _ _ q156 q11 (Tropic.Step.sign_zero _ _ q166 q165) :); have q170 := (fun
       (q137 : ¬Tropic.Promo q5 false q22 q23) => have q142 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 14 q23 15 rfl rfl) q137 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 14)) q142
       (Tropic.Pack.spot (Nat.pow 15 19)) q163 :); (Tropic.Lin.finish q5 q26 true q22 true (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.spot_intro q5 q26 15 q22 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 19)))) (Tropic.Lin.plus _ _ _ _ _ q141 _ q164) 0 (@Tropic.checked q5 q26 _ 15 rfl rfl) q168 :) :); have q171 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q170) :); have q172 := (Tropic.Step.cmp_link _ q36 _ _ q171 (Tropic.Step.cmp_link _ _ _ _ q156 q11) :); have q211 := (fun (q52 : Tropic.Cmp q5 q36 q14 q6) => have q205 := (Tropic.Mag.plus _ _ _ _ q204 _
       (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.weak q5 q26 _ q36 q6 _ (Tropic.spot_intro q5 q26 5 q6 15 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q5 q6) q35 q127) _ (@Tropic.Mag.weak q5 q26 _ q36 q14 _
       (Tropic.spot_intro q5 q26 3 q14 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q26 5 q6 15 rfl rfl) q52 (Tropic.Step.cmp_link _ q36 _ _ q195 q35) q127)) :); have q206 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q5 q26 2 q16 15 rfl rfl) _ q205 (@Tropic.checked q5 q26 _ 15 rfl rfl) :); have q207 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) _ _
       (Tropic.spot_intro q5 q26 15 q22 15 rfl rfl) q156 q11 q206 :); have q208 := (Tropic.Mag.plus _ _ _ _ q207 _ (@Tropic.Mag.weak q5 q26 _ q36 q22 _ (Tropic.spot_intro q5 q26 15 q22 15 rfl rfl) q23 _
       (Tropic.spot_intro q5 q26 14 q23 15 rfl rfl) q171 (Tropic.Step.cmp_link _ _ _ _ q156 q11) q127) :); have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 14 q23 15 rfl rfl) _ _
       (Tropic.spot_intro q5 q26 1 q7 15 rfl rfl) q136 q172 _ q208 (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q133 q209) :) :); have q212 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q5 q26 5 q6 15 rfl rfl) q211 :); have q217 := (fun (q50 : ¬Tropic.Promo q5 false q14 q15) => have q213 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q15 15 rfl rfl) q50 :);
       have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q212 (Tropic.Pack.spot (Nat.pow 15 0)) q213 :); (Tropic.Lin.finish q5 q26 true q14 true (Tropic.Pack.spot (Nat.pow 15 3))
       (Tropic.spot_intro q5 q26 3 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q214) 0 (@Tropic.checked q5 q26 _ 15 rfl rfl) q215 :) :);
       have q218 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q217) :); have q219 := (Tropic.Step.cmp_link _ q36 _ _ q218 (Tropic.Step.cmp_link _ q36 _ _ q195 q35) :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q49 q219 _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.plus q5 q26 _ _ q111 _ (@Tropic.Mag.scaleLB q5 q26 _ q14 _
       (Tropic.spot_intro q5 q26 2 q16 15 rfl rfl))) _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.weak q5 q26 _ q36 q16 _ (Tropic.spot_intro q5 q26 2 q16 15 rfl rfl) q14 _ (Tropic.spot_intro q5 q26 3 q14 15 rfl rfl)
       (Tropic.Step.cost_ub _ _ q202) q177 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q26 _ q36 q14 _ (Tropic.spot_intro q5 q26 3 q14 15 rfl rfl) q15 _ (Tropic.spot_intro q5 q26 0 q15 15 rfl rfl) q218
       (Tropic.Step.cmp_link _ q36 _ _ q195 q35) (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q220 :)
     exact Classical.byContradiction q221)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
