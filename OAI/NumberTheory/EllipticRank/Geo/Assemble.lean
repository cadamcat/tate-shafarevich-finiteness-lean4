-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Pocket
public import OAI.NumberTheory.EllipticRank.FW.Stencil

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : (fixed Stage)} {V : C.Obj} (a : Console p V)

variable [track : Track p G]
open scoped Track SAM.Clock

/-- Common recipe meeting head-loss targets gives FW cube. -/
def buildCube {r} (h : a.Running r) : FW.Cube p V where
  toSkeleton := a.avatar r
  mod_n := show G.Mod (Nbar p) by (set_option backward.isDefEq.respectTransparency false in
                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                   let q5 := Tropic.Step.one q4
                                   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                   let q8 := Tropic.Step.two q4
                                   have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q8 (hnatCast (SAM.Clock.q (meter p G))) q5) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                                   have q10 := Tropic.spot_intro q4 (({ base := 519, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Nbar p) (Tropic.fork q4 2 (fun h => hnatCast (SAM.Clock.q (meter p G)))
                                                                          fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (hnatCast (SAM.Clock.q (meter p G)))) fun h =>
                                     Scale.v G) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128))) } : (Tropic.Basis q4)) :) 2 (hnatCast (SAM.Clock.q
                                     (meter p G))) 519 rfl rfl
                                   have q11 := Tropic.spot_intro q4 (({ base := 519, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Nbar p) (Tropic.fork q4 2 (fun h => hnatCast (SAM.Clock.q (meter p G)))
                                                                          fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (hnatCast (SAM.Clock.q (meter p G)))) fun h =>
                                     Scale.v G) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128))) } : (Tropic.Basis q4)) :) 3 ((hnatCast (SAM.Clock.q
                                     (meter p G)) ^ 128 : (NSA.Obj.El (fixed ℝ))) :) 519 rfl rfl
                                   have q12 := @Eq.refl (NSA.Obj.El (fixed ℝ)) ((hnatCast (SAM.Clock.q (meter p G)) ^ 128 : (NSA.Obj.El (fixed ℝ))) :)
                                   have q13 := Tropic.Mag.ofPow _ _ _ _ q10 _ _ q11 _ q12 (Tropic.Step.cmp_z _ _ _ _ q9)
                                   have q14 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))) _ q13
                                   have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q5 519 rfl rfl))) _ q14
                                   have q16 := Tropic.spot_intro q4 (({ base := 519, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Nbar p) (Tropic.fork q4 2 (fun h => hnatCast (SAM.Clock.q (meter p G)))
                                                                          fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (hnatCast (SAM.Clock.q (meter p G)))) fun h =>
                                     Scale.v G) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128))) } : (Tropic.Basis q4)) :) 4 (Tropic.Step.cost q4
                                     (hnatCast (SAM.Clock.q (meter p G)))) 519 rfl rfl
                                   have q17 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G))))
                                   have q18 := Tropic.Mag.marked _ _ _ _ _ q16 (Tropic.Mag.rightMark _ _ _ _ q17)
                                   have q20 := Tropic.Lin.ofZero _ _ false (Nbar p) _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 519 rfl rfl) _ _ q11 _ _ (@Tropic.spot_intro q4 _ 1 _ 519 rfl rfl)
                                     (@Tropic.Op.subRow q4 _ _)))
                                   have q21 := Tropic.spot_intro q4 (({ base := 519, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Nbar p) (Tropic.fork q4 2 (fun h => hnatCast (SAM.Clock.q (meter p G)))
                                                                          fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (hnatCast (SAM.Clock.q (meter p G)))) fun h =>
                                     Scale.v G) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128))) } : (Tropic.Basis q4)) :) 7 (Tropic.Op.sub q4
                                     (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128) :) 519 rfl rfl
                                   have q22 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128)) :) (@Tropic.Op.eqSub q4 _ _) (@Track.link p G track)
                                   have q26 := Tropic.spot_intro q4 (({ base := 519, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Nbar p) (Tropic.fork q4 2 (fun h => hnatCast (SAM.Clock.q (meter p G)))
                                                                          fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (hnatCast (SAM.Clock.q (meter p G)))) fun h =>
                                     Scale.v G) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128))) } : (Tropic.Basis q4)) :) 1 (Nbar p) 519 rfl rfl
                                   have q27 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G))))
                                   have q31 := Tropic.spot_intro q4 (({ base := 519, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Nbar p) (Tropic.fork q4 2 (fun h => hnatCast (SAM.Clock.q (meter p G)))
                                                                          fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (hnatCast (SAM.Clock.q (meter p G)))) fun h =>
                                     Scale.v G) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128))) } : (Tropic.Basis q4)) :) 0 q5 519 rfl rfl
                                   have q32 := Tropic.checked q4 (({ base := 519, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Nbar p) (Tropic.fork q4 2 (fun h => hnatCast (SAM.Clock.q (meter p G)))
                                                                       fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (hnatCast (SAM.Clock.q (meter p G)))) fun h =>
                                     Scale.v G) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128))) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 519 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 519 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 519 0)) (Tropic.Pack.plus
                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 519 2)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 519 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 519 4))) 128) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 519 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 519 2)))) 128) (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 519 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 519 1)))))))) 519 rfl rfl
                                   have q34 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q5) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
                                   have q35 := Tropic.spot_intro q4 (({ base := 519, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Nbar p) (Tropic.fork q4 2 (fun h => hnatCast (SAM.Clock.q (meter p G)))
                                                                          fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (hnatCast (SAM.Clock.q (meter p G)))) fun h =>
                                     Scale.v G) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128))) } : (Tropic.Basis q4)) :) 5 (Scale.v G) 519 rfl rfl
                                   have q36 := Tropic.spot_intro q4 (({ base := 519, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Nbar p) (Tropic.fork q4 2 (fun h => hnatCast (SAM.Clock.q (meter p G)))
                                                                          fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (hnatCast (SAM.Clock.q (meter p G)))) fun h =>
                                     Scale.v G) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128))) } : (Tropic.Basis q4)) :) 6 (Tropic.Step.cost q4
                                     (Scale.v G)) 519 rfl rfl
                                   have q37 := Tropic.Mag.weak _ _ _ q8 _ _ q35 _ _ q36 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q34) q27
                                   have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 6 _ 519 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _ q17)) _ q37
                                   have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q31)) _ q38
                                   have q40 := Tropic.checked q4 (({ base := 519, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Nbar p) (Tropic.fork q4 2 (fun h => hnatCast (SAM.Clock.q (meter p G)))
                                                                       fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (hnatCast (SAM.Clock.q (meter p G)))) fun h =>
                                     Scale.v G) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128))) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 519 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 519 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 519 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 519 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 519 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 519 5))))))) 519 rfl rfl
                                   have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q35 q34 q7 _ q39 q40
                                   have q43 := fun (q1 : ¬Scale.Mod G (Nbar p)) => have q25 := (fun (q19 : (¬Tropic.Cmp q4 q8 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128) :)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                     (Nat.pow 519 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q19) (Tropic.Pack.spot (Nat.pow 519 7)) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q21 q22) :); (Tropic.Lin.finish q4
                                     (({ base := 519, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Nbar p) (Tropic.fork q4 2 (fun h => hnatCast (SAM.Clock.q (meter p G))) fun h => hnatCast (SAM.Clock.q
                                           (meter p G)) ^ 128)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (hnatCast (SAM.Clock.q (meter p G)))) fun h => Scale.v G) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4
                                     (Scale.v G)) fun h => Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128))) } : (Tropic.Basis q4)) :) false (Nbar p) false (Tropic.Pack.spot (Nat.pow 519 1))
                                     (@Tropic.spot_intro q4 _ 1 _ 519 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 519 7)) (Tropic.Pack.spot (Nat.pow 519 3))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 519 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 519 3)) (Tropic.Pack.spot (Nat.pow 519 7)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0
                                     (@Tropic.checked q4 _ _ 519 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) (Nbar p) q5 q1) :) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q11 (Classical.byContradiction q25) (Tropic.Step.cmp_z q4
                                     (Scale.v G) (Nbar p) q5 q1) q27 :); have q29 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ _ _ (@Tropic.Mag.weak q4 _ _ q8 _ _ q10 _ _ q16 (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q9)
                                     (@Tropic.Mag.twoMark q4 _)) 128) _ q28 :); have q30 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q18 128) _ q29 :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q26 q1 q7 _
                                     (Tropic.Mag.plus _ _ _ _ q15 _ q30) q32 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q41) :)
                                   exact Classical.byContradiction q43)
  big := show 1 ≺ Nbar p by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := Tropic.Step.one q5
                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                             let q9 := Tropic.Step.two q5
                             let q10 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
                             have q11 := Tropic.spot_intro q5 ({ base := 517, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast (SAM.Clock.q (meter p G))) (Tropic.fork q5 2 (fun h => Nbar p) (Tropic.fork q5 3
                               (fun h => q10) fun h => Tropic.Op.sub q5 (Nbar p) q10)) }) 0 q6 517 rfl rfl
                             have q12 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.ofOne _ _ _ q11)
                             have q16 := Tropic.spot_intro q5 ({ base := 517, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast (SAM.Clock.q (meter p G))) (Tropic.fork q5 2 (fun h => Nbar p) (Tropic.fork q5 3
                               (fun h => q10) fun h => Tropic.Op.sub q5 (Nbar p) q10)) }) 4 (Tropic.Op.sub q5 (Nbar p) q10) 517 rfl rfl
                             have q17 := Tropic.spot_intro q5 ({ base := 517, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast (SAM.Clock.q (meter p G))) (Tropic.fork q5 2 (fun h => Nbar p) (Tropic.fork q5 3
                               (fun h => q10) fun h => Tropic.Op.sub q5 (Nbar p) q10)) }) 3 q10 517 rfl rfl
                             have q18 := Tropic.spot_intro q5 ({ base := 517, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast (SAM.Clock.q (meter p G))) (Tropic.fork q5 2 (fun h => Nbar p) (Tropic.fork q5 3
                               (fun h => q10) fun h => Tropic.Op.sub q5 (Nbar p) q10)) }) 2 (Nbar p) 517 rfl rfl
                             have q19 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 (Tropic.Op.subRow q5 (Nbar p) q10)
                             have q20 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzNeg _ _ _ q19)
                             have q21 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q10) (@Track.link p G _))
                             have q25 := fun (q23 : Tropic.Good q5 true true q10) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _
                               (@Tropic.Step.pow_zero_link q5 _ q10 127 rfl) (@Tropic.Step.sign_zero q5 q10 (@Tropic.Step.pow_even q5 _ q10 64 rfl) q23))
                             have q27 := fun (q15 : ¬Tropic.Promo q5 true q10 (Nbar p)) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 517 2))) (@Tropic.Lin.ofNotPromo q5 _ q10 _ _ _ q18 q15)
                               (Tropic.Pack.spot (Nat.pow 517 4)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q16 q21) :);
                               (Tropic.Lin.finish q5 ({ base := 517, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast (SAM.Clock.q (meter p G))) (Tropic.fork q5 2 (fun h => Nbar p) (Tropic.fork q5 3 (fun h => q10)
                                  fun h => Tropic.Op.sub q5 (Nbar p) q10)) }) true q10 true (Tropic.Pack.spot (Nat.pow 517 3)) (@Tropic.spot_intro q5 _ 3 q10 517 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 517 4)) (Tropic.Pack.spot (Nat.pow 517 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 517 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 517 2))) (Tropic.Pack.spot (Nat.pow 517 4)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q22) 0 (@Tropic.checked q5 _ _ 517 rfl rfl) q25 :)
                             have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
                             have q31 := fun (q29 : Tropic.Good q5 false false q10) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _
                               (@Tropic.Step.pow_zero_link q5 _ q10 127 rfl) q29)
                             have q34 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (hnatCast (SAM.Clock.q (meter p G))) q6) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                             have q35 := Tropic.Mag.ofPow _ _ _ _ (@Tropic.spot_intro q5 _ 1 _ 517 rfl rfl) _ _ q17 _ rfl (Tropic.Step.cmp_z _ _ _ _ q34)
                             have q36 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q35)
                             have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q9 _ (@Tropic.Mag.strong q5 _ q9 q9 q6 _ q11 _ _ (@Tropic.spot_intro q5 _ 1 _ 517 rfl rfl) q34 q8) 127) _
                               (@Tropic.Mag.weak q5 _ q9 q9 q10 _ q17 _ _ q18 q28 q31 (Tropic.Mag.rootMark q5 q9))
                             have q39 := Tropic.spot_intro q5 ({ base := 517, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast (SAM.Clock.q (meter p G))) (Tropic.fork q5 2 (fun h => Nbar p) (Tropic.fork q5 3
                               (fun h => q10) fun h => Tropic.Op.sub q5 (Nbar p) q10)) }) 1 (hnatCast (SAM.Clock.q (meter p G))) 517 rfl rfl
                             have q40 := Tropic.checked q5 ({ base := 517, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast (SAM.Clock.q (meter p G))) (Tropic.fork q5 2 (fun h => Nbar p) (Tropic.fork q5 3 (fun h =>
                               q10) fun h => Tropic.Op.sub q5 (Nbar p) q10)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 517 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 517 0)))) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 517 0)) 127) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 517 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 517 2))))) (Tropic.Pack.plus
                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 517 1)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 517 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 517 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 517 0)))) 127) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 517 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 517 3)))))))) 517 rfl rfl
                             have q42 := fun (q1 : ¬Much 2 1 (Nbar p)) => have q14 := (fun (q13 : ¬Tropic.Cmp q5 q9 (Nbar p) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _
                               (@Tropic.spot_intro q5 _ 2 _ 517 rfl rfl) _ _ q11 (Classical.byContradiction q14) (Tropic.Step.cmp_link _ q9 _ _ q28 q31) (Tropic.Mag.rootMark q5 q9) :); have q33 := (Tropic.Mag.plus _ _ _ _
                               (Tropic.Mag.times _ _ _ _ q12 127) _ q32 :); have q38 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q39 q34 q8 _ q38 q40 :);
                               (Tropic.Mag.finish _ _ q41 :)
                             exact Classical.byContradiction q42)
  sep := a.odd
  signal_pos := show 0 < G.res (mist p) by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := mist p
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            let q6 := Tropic.Step.one q5
                                            have q9 := fun (q7 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                            let q11 := Tropic.Step.two q5
                                            let q12 := Scale.R.val (Scale.res G q2)
                                            let q13 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
                                            let q14 := Tropic.Op.inv q5 (Abar p ^ 5)
                                            let q15 := Nbar p ^ 500
                                            let q16 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q12
                                            let q17 : (Tropic.Basis q5) := { base := 1290031, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - q12) fun h => q6) (Tropic.fork q5 2 (fun h =>
                                                                               hnatCast (SAM.Clock.q (meter p G))) (Tropic.fork q5 3 (fun h => q13) fun h => Tropic.Step.cost q5 (hnatCast (SAM.Clock.q (meter p G)))))) (Tropic.fork q5 6
                                                                               (Tropic.fork q5 5 (fun h => Abar p) fun h => Abar p ^ 5) (Tropic.fork q5 7 (fun h => q14) (Tropic.fork q5 8 (fun h => Nbar p) fun h => q15)))) (Tropic.fork q5 14
                                              (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q2) fun h => Scale.v G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v G)) (Tropic.fork q5 13 (fun h => Tropic.Op.sub q5 q2 q6)
                                              fun h => 1 / Abar p ^ 5))) (Tropic.fork q5 17 (Tropic.fork q5 15 (fun h => Tropic.Op.sub q5 (1 / Abar p ^ 5) q2) (Tropic.fork q5 16 (fun h => Tropic.Op.sub q5 (Abar p) q15) fun h =>
                                              Tropic.Op.sub q5 (Nbar p) q13)) (Tropic.fork q5 18 (fun h => q16) (Tropic.fork q5 19 (fun h => q12) fun h => Tropic.Step.zero q5)))) }
                                            have q18 := Tropic.spot_intro q5 q17 13 (Tropic.Op.sub q5 q2 q6) 1290031 rfl rfl
                                            have q19 := @Iff.mp (q2 ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6)) (Tropic.Op.leSub q5 q2 q6) (@And.right _ _ (@mist_bd p))
                                            have q24 := Tropic.spot_intro q5 q17 14 (1 / Abar p ^ 5 :) 1290031 rfl rfl
                                            have q25 := Tropic.Op.scaleMul _ _ _ (1 / Abar p ^ 5 :) _ _ (Tropic.Op.divRow q5 q6 (Abar p ^ 5 :)) (Tropic.Op.oneRow q5)
                                            have q26 := Tropic.Lin.rscale _ _ _ _ q24 _ _ (Tropic.spot_intro q5 q17 7 q14 1290031 rfl rfl) _ _ q25
                                            have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 15 _ 1290031 rfl rfl) q2 _ (@Tropic.spot_intro q5 q17 10 q2 1290031 rfl rfl) _ _ q24
                                              (@Tropic.Op.subRow q5 _ q2))
                                            have q29 := Tropic.spot_intro q5 q17 15 (Tropic.Op.sub q5 (1 / Abar p ^ 5) q2 :) 1290031 rfl rfl
                                            have q30 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / Abar p ^ 5) q2) :) (Tropic.Op.leSub q5 (1 / Abar p ^ 5 :) q2) (@And.left _ _ (@mist_bd p))
                                            have q35 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 16 _ 1290031 rfl rfl) q15 _
                                              (Tropic.spot_intro q5 q17 9 q15 1290031 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 5 _ 1290031 rfl rfl) (@Tropic.Op.subRow q5 _ q15)))
                                            have q36 := Tropic.spot_intro q5 q17 5 (Abar p) 1290031 rfl rfl
                                            have q37 := Tropic.spot_intro q5 q17 16 (Tropic.Op.sub q5 (Abar p) q15) 1290031 rfl rfl
                                            have q38 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q15) (@Track.A_rule p))
                                            have q42 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 17 _ 1290031 rfl rfl) q13 _
                                              (Tropic.spot_intro q5 q17 3 q13 1290031 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 8 _ 1290031 rfl rfl) (@Tropic.Op.subRow q5 _ q13)))
                                            have q43 := Tropic.spot_intro q5 q17 8 (Nbar p) 1290031 rfl rfl
                                            have q44 := Tropic.spot_intro q5 q17 17 (Tropic.Op.sub q5 (Nbar p) q13) 1290031 rfl rfl
                                            have q45 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q13) (@Track.link p G _))
                                            have q49 := fun (q47 : Tropic.Good q5 true true q13) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _
                                              (@Tropic.Step.pow_zero_link q5 _ q13 127 rfl) (@Tropic.Step.sign_zero q5 q13 (@Tropic.Step.pow_even q5 _ q13 64 rfl) q47))
                                            have q51 := fun (q41 : ¬Tropic.Promo q5 true q13 (Nbar p)) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 8)))
                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q43 q41) (Tropic.Pack.spot (Nat.pow 1290031 17)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q44 q45) :);
                                              (Tropic.Lin.finish q5 q17 true q13 true (Tropic.Pack.spot (Nat.pow 1290031 3)) (Tropic.spot_intro q5 q17 3 q13 1290031 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1290031 17)) (Tropic.Pack.spot (Nat.pow 1290031 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 8))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 8))) (Tropic.Pack.spot (Nat.pow 1290031 17)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q46) 0 (@Tropic.checked q5 q17 _ 1290031 rfl rfl) q49 :)
                                            have q52 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51)
                                            have q55 := fun (q53 : Tropic.Good q5 false false q13) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _
                                              (@Tropic.Step.pow_zero_link q5 _ q13 127 rfl) q53)
                                            have q57 := fun (q40 : Tropic.Good q5 true true q15) => Tropic.Step.cmp_link _ q11 _ _ q52 q55 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q15 499 rfl) (@Tropic.Step.sign_zero q5 q15
                                              (@Tropic.Step.pow_even q5 _ q15 250 rfl) q40))
                                            have q59 := fun (q34 : ¬Tropic.Promo q5 true q15 (Abar p)) => have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 5)))
                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q34) (Tropic.Pack.spot (Nat.pow 1290031 16)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q37 q38) :);
                                              (Tropic.Lin.finish q5 q17 true q15 true (Tropic.Pack.spot (Nat.pow 1290031 9)) (Tropic.spot_intro q5 q17 9 q15 1290031 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1290031 16)) (Tropic.Pack.spot (Nat.pow 1290031 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 5))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 5))) (Tropic.Pack.spot (Nat.pow 1290031 16)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q39) 0 (@Tropic.checked q5 q17 _ 1290031 rfl rfl) q57 :)
                                            have q61 := fun (q33 : Tropic.Good q5 true true q14) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q59) (@Iff.mp _ _ (@Tropic.Step.pow_odd q5 _ _ 2 rfl _) (@Iff.mp _ _
                                              (@Tropic.Step.inv_good q5 _ q14 rfl _ _) q33))
                                            have q63 := fun (q23 : ¬Tropic.Promo q5 true q14 q2) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q17 10 q2 1290031 rfl rfl) q23 :); have q31 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 10))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 15))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q29 q30) :);
                                              have q32 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q27) _ q31 :);
                                              (Tropic.Lin.finish q5 q17 true q14 true (Tropic.Pack.spot (Nat.pow 1290031 7)) (Tropic.spot_intro q5 q17 7 q14 1290031 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1290031 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1290031 7)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 1290031 15)) (Tropic.Pack.spot (Nat.pow 1290031 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 14))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 1290031 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 15))))) q32 0 (@Tropic.checked q5 q17 _ 1290031 rfl rfl) q61 :)
                                            have q64 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q63)
                                            have q66 := fun (q10 : ¬Tropic.Cmp q5 q11 q2 q6) => have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 1 q6 1290031 rfl rfl) q10 :); have q21 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 1))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 13))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q18 q19) :);
                                              have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 13 _ 1290031 rfl rfl) q6 _
                                              (@Tropic.spot_intro q5 _ 1 q6 1290031 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 10 q2 1290031 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q21 :);
                                              (Tropic.Lin.finish q5 q17 true q2 true (Tropic.Pack.spot (Nat.pow 1290031 10)) (@Tropic.spot_intro q5 _ 10 q2 1290031 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 1290031 13)) (Tropic.Pack.spot (Nat.pow 1290031 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 10)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 1290031 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 13))))) q22 0 (@Tropic.checked q5 q17 _ 1290031 rfl rfl) q64 :)
                                            have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63)
                                            have q69 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
                                            have q72 := fun (q70 : Tropic.Good q5 false false q15) => Tropic.Step.cmp_link _ q11 _ _ q52 q55 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q15 499 rfl) q70)
                                            have q74 := fun (q68 : Tropic.Good q5 false false q14) => Tropic.Step.cmp_link _ q11 _ _ q69 q72 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ _ 4 rfl) (@Iff.mp _ _
                                              (@Tropic.Step.inv_good q5 _ q14 rfl _ _) q68))
                                            have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 10 q2 1290031 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q6 1290031 rfl rfl) (Classical.byContradiction q66)
                                              (Tropic.Step.cmp_link _ q11 _ _ q67 q74) (Tropic.Mag.twoMark q5 (Scale.v G))
                                            have q77 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 1290031 rfl rfl) _ _
                                              (@Tropic.spot_intro q5 _ 10 q2 1290031 rfl rfl) q3 q9 _ q75 (@Tropic.checked q5 q17 _ 1290031 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :)
                                            have q78 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q77)
                                            have q79 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (q2 - q12)) (@Iff.refl _) q78
                                            have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q16 _ (@Tropic.spot_intro q5 q17 18 q16 1290031 rfl rfl) q12 _
                                              (@Tropic.spot_intro q5 q17 19 q12 1290031 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 20 _ 1290031 rfl rfl) (@Tropic.Op.subRow q5 _ q12))) _ (@Tropic.Lin.radd q5 q17 _ _
                                              (@Tropic.spot_intro q5 q17 0 _ 1290031 rfl rfl) q12 _ (@Tropic.spot_intro q5 q17 19 q12 1290031 rfl rfl) q2 _ (Tropic.spot_intro q5 q17 10 q2 1290031 rfl rfl) (@Tropic.Op.subRow q5 q2 q12))
                                            have q82 := Tropic.spot_intro q5 q17 20 (Tropic.Step.zero q5) 1290031 rfl rfl
                                            have q83 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                                            have q84 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q81) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 20))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q82 q83)
                                            have q87 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                                            have q104 := Tropic.spot_intro q5 q17 2 (hnatCast (SAM.Clock.q (meter p G))) 1290031 rfl rfl
                                            have q105 := @Iff.mp _ (¬Tropic.Cmp q5 q11 (hnatCast (SAM.Clock.q (meter p G))) q6) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                                            have q106 := Tropic.Mag.ofPow _ _ _ _ q104 _ _ (Tropic.spot_intro q5 q17 3 q13 1290031 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q105)
                                            let q107 := Tropic.Mag.join q5 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))
                                            have q108 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q107 _ q106) 2500
                                            have q109 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q17 _ _ (@Tropic.Mag.negUnit q5 q17 _ (@Tropic.Mag.ofOne q5 q17 _ (Tropic.spot_intro q5 q17 1 q6 1290031 rfl rfl)))) _ q108
                                            have q110 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q107)
                                            have q111 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q17 4 _ 1290031 rfl rfl) q110
                                            have q112 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q17 q107 _ (@Tropic.Mag.weak q5 q17 q107 q11 _ _ q104 _ _ (@Tropic.spot_intro q5 q17 4 _ 1290031 rfl rfl) (@Tropic.Step.cost_lb q5 _)
                                              (Tropic.Step.cmp_z _ _ _ _ q105) (@Tropic.Mag.twoMark q5 q107)) 320000) _ (@Tropic.Mag.ofUnit q5 q17 q107 _ (@Tropic.Mag.ofPow q5 q17 _ _ q36 _ _
                                              (@Tropic.spot_intro q5 q17 6 _ 1290031 rfl rfl) 5 rfl (@Tropic.Step.cmp_link q5 q11 q15 _ q69 q72)))
                                            have q113 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q111 320000) _ q112
                                            have q114 := Tropic.spot_intro q5 q17 6 (Abar p ^ 5 :) 1290031 rfl rfl
                                            have q117 := fun (q115 : (Tropic.Good q5 false false (Abar p ^ 5) :)) => Tropic.Step.cmp_link _ q11 _ _ q69 q72 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ _ 4 rfl) q115)
                                            have q118 := Tropic.Mag.ofInv _ _ _ _ q114 _ _ (Tropic.spot_intro q5 q17 7 q14 1290031 rfl rfl) rfl q117
                                            have q119 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 q17 q107 _ (@Tropic.Mag.ofPow q5 q17 _ _ q43 q15 _ (Tropic.spot_intro q5 q17 9 q15 1290031 rfl rfl) 500 rfl
                                              (@Tropic.Step.cmp_link q5 q11 q13 _ q52 q55))) 5
                                            have q120 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q5 q17 7 q14 1290031 rfl rfl) _ _ (Tropic.spot_intro q5 q17 10 q2 1290031 rfl rfl) q67 q74 (Tropic.Mag.twoMark q5 q107)
                                            have q121 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q107 _ q118) _ (Tropic.Mag.plus _ _ _ _ q119 _ q120)
                                            have q124 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q13) (@Track.link p G _))
                                            have q127 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q51)
                                            have q129 := fun (q122 : ¬Tropic.Cmp q5 q11 (Nbar p) q13) => have q123 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 3 q13 1290031 rfl rfl) q122 :);
                                              have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 3))) q123 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 17))) (Tropic.Lin.ofGood _ _ _
                                              (Nbar p) _ _ _ q44 q124) :); have q126 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ _ _ (@Tropic.Lin.radd q5 q17 _ _ q44 q13 _
                                              (Tropic.spot_intro q5 q17 3 q13 1290031 rfl rfl) _ _ q43 (@Tropic.Op.subRow q5 _ q13))) _ q125 :);
                                              (Tropic.Lin.finish q5 q17 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 1290031 8)) q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1290031 17))
                                                 (Tropic.Pack.spot (Nat.pow 1290031 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 3)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 17))))) q126 0 (@Tropic.checked q5 q17 _ 1290031 rfl rfl) q127 :)
                                            have q130 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q17 3 q13 1290031 rfl rfl) (Classical.byContradiction q129) (Tropic.Step.cmp_link _ q11 _ _ q52 q55)
                                              (Tropic.Mag.twoMark q5 q107)
                                            have q133 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q15) (@Track.A_rule p))
                                            have q136 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q59)
                                            have q138 := fun (q131 : ¬Tropic.Cmp q5 q11 (Abar p) q15) => have q132 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 9 q15 1290031 rfl rfl) q131 :);
                                              have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 9))) q132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 16))) (Tropic.Lin.ofGood _ _ _
                                              (Abar p) _ _ _ q37 q133) :); have q135 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ _ _ (@Tropic.Lin.radd q5 q17 _ _ q37 q15 _
                                              (Tropic.spot_intro q5 q17 9 q15 1290031 rfl rfl) _ _ q36 (@Tropic.Op.subRow q5 _ q15))) _ q134 :);
                                              (Tropic.Lin.finish q5 q17 true (Abar p) true (Tropic.Pack.spot (Nat.pow 1290031 5)) q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1290031 16))
                                                 (Tropic.Pack.spot (Nat.pow 1290031 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 9)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 16))))) q135 0 (@Tropic.checked q5 q17 _ 1290031 rfl rfl) q136 :)
                                            have q139 := Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q5 q17 9 q15 1290031 rfl rfl) (Classical.byContradiction q138) (Tropic.Step.cmp_link _ q11 _ _ q69 q72)
                                              (Tropic.Mag.twoMark q5 q107)
                                            have q140 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q130 2500) _ (Tropic.Mag.times _ _ _ _ q139 5)
                                            have q144 := Tropic.spot_intro q5 q17 11 (Scale.v G) 1290031 rfl rfl
                                            have q145 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q17 1 q6 1290031 rfl rfl)
                                            have q146 := Tropic.spot_intro q5 q17 12 (Tropic.Step.cost q5 (Scale.v G)) 1290031 rfl rfl
                                            have q147 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q107)
                                            have q148 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
                                            have q149 := Tropic.Mag.weak _ _ _ q11 _ _ q144 _ _ q146 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q148) (Tropic.Mag.twoMark q5 q107)
                                            have q150 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q146 q147) _ q149
                                            have q151 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q107 _ q145) _ q150
                                            have q152 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1290031 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 1)))) (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 1290031 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1290031 12)) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 1290031 11))))))) 1290031 rfl rfl
                                            have q153 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 1290031 rfl rfl) _ _ q144 q148 q9 _ q151 q152
                                            have q155 := fun (q1 : ¬0 < Scale.res G q2) => have q90 := (fun (q88 : ¬Tropic.Good q5 true true q12) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ q12) q88)) :);
                                              have q91 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q5 q17 19 q12 1290031 rfl rfl) (Classical.byContradiction q90) :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                              (Nat.pow 1290031 20)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q82 q87) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 19))) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ _
                                              (@Tropic.Lin.ofZero q5 q17 _ q16 _ (@Tropic.Lin.radd q5 q17 q16 _ (Tropic.spot_intro q5 q17 18 q16 1290031 rfl rfl) q12 _ (@Tropic.spot_intro q5 q17 19 q12 1290031 rfl rfl) _ _ q82
                                              (@Tropic.Op.subRow q5 _ q12))) _ q92 :); have q95 := (fun (q86 : ¬Tropic.Good q5 true false q16) => Tropic.Lin.finish q5 q17 true q16 false (Tropic.Pack.spot (Nat.pow 1290031 18))
                                              (Tropic.spot_intro q5 q17 18 q16 1290031 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1290031 18)) (Tropic.Pack.spot (Nat.pow 1290031 19)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1290031 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 19))))) q93 0
                                              (@Tropic.checked q5 q17 _ 1290031 rfl rfl) q86 :); have q97 := (fun (q85 : Tropic.Promo q5 false q2 q16) => Tropic.Step.promo_sign _ _ _ _ q85 (Classical.byContradiction q95) :);
                                              have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q17 18 q16 1290031 rfl rfl) q97 :); have q101 := (fun (q80 : ¬Tropic.Promo q5 true q2 (q2 - q12)) =>
                                              have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1290031 18)) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 0))) (@Tropic.Lin.ofNotPromo q5 q17 q2 _ _ _
                                              (@Tropic.spot_intro q5 q17 0 _ 1290031 rfl rfl) q80) :); (Tropic.Lin.finish q5 q17 true q2 true (Tropic.Pack.spot (Nat.pow 1290031 10)) (Tropic.spot_intro q5 q17 10 q2 1290031 rfl rfl)
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1290031 18)) (Tropic.Pack.spot (Nat.pow 1290031 19)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1290031 0)) (Tropic.Pack.spot (Nat.pow 1290031 19))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 1290031 10))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1290031 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1290031 18)) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 1290031 0))))) (Tropic.Lin.plus _ _ _ _ _ q84 _ q99) 0 (@Tropic.checked q5 q17 _ 1290031 rfl rfl) q64 :) :); have q102 := (Tropic.Step.promo_cmp _ _ _ _
                                              (Classical.byContradiction q101) :); have q103 := (Tropic.Step.cmp_link _ q11 _ _ q102 (Tropic.Step.cmp_link _ q11 _ _ q67 q74) :); have q141 := (Tropic.Mag.plus _ _ _ _
                                              (@Tropic.Mag.weak q5 q17 q107 q11 q2 _ (Tropic.spot_intro q5 q17 10 q2 1290031 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 0 _ 1290031 rfl rfl) q102 (Tropic.Step.cmp_link _ q11 _ _ q67 q74)
                                              (Tropic.Mag.twoMark q5 q107)) _ q140 :); have q142 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q109 _ q113) _ (Tropic.Mag.plus _ _ _ _ q121 _ q141) :);
                                              have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 1290031 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 1290031 rfl rfl) q79 q103 _ q142
                                              (@Tropic.checked q5 q17 _ 1290031 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q143 q153) :)
                                            exact Classical.byContradiction q155)
  legal_store := a.legal_store
  legal_edge := a.legal_march r
  fixed := a.march_fixed r
  sends := a.march_sends r
  square := a.march_square r
  short := a.short h
  rough := a.rough
  clear := a.clear
  mist := a.foggy
  pack s hr hb _ := ⟨a.supply h s hr hb⟩

include a in
/-- Thus a console rules out expansion: it would let Sampling supply
the recipe, contradicting FW obstruction. -/
theorem block [(meter p G).Fast] (sam : SAM.Sampling (meter p G) V) :
    ¬ SAM.Port (meter p G) V := by
  intro h
  obtain ⟨r,g⟩ := a.synthesize sam h
  exact (a.buildCube g).absurd

end Console
end OAI.NumberTheory.EllipticRank.Geo
