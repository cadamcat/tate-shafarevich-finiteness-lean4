-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Haze
public import OAI.NumberTheory.EllipticRank.Geo.Sync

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

open FW

/-- Uniform head-kernel target for common recipe. -/
def Running (r : Stories p) := ∀ f, a.loss r f ≤ gap p G 19

def toll (p : (fixed Stage)) (G : Scale) := G.res (mist p) / (G.res (Nbar p))^200

variable [track : Track p G]
open scoped Track SAM.Clock

set_option maxHeartbeats 4000000 in
theorem Running.allowance {r} (h : a.Running r) (f : Steps p) :
    a.loss r f + gap p G 30 ≤ toll p G := by
  unfold toll
  refine (add_le_add_left (h f) _).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := mist p
   let q3 := Scale.res G (Nbar p) ^ 200
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
   let q10 := Tropic.Step.one q6
   let q12 := Scale.R.val (Scale.res G (Nbar p))
   let q13 := Nbar p - q12
   let q15 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 30))
   let q16 := Scale.R.val (Scale.res G (Abar p))
   let q17 := q16 ^ 30
   let q18 := Tropic.Op.inv q6 q17
   let q19 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 19))
   let q20 := q16 ^ 19
   let q21 := Tropic.Op.inv q6 q20
   let q22 := q12 ^ 200
   let q23 := Scale.R.val (Scale.res G q2)
   let q24 := q23 / Scale.R.val q3
   let q25 := Nbar p ^ 500
   let q26 := Tropic.Op.inv q6 (Abar p ^ 5)
   let q27 := q2 - q23
   let q28 := Abar p - q16
   let q29 : (Tropic.Basis q6) := { base := 6372339, env := Tropic.fork q6 16 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 (Nbar p) q8) fun h => q8) (Tropic.fork q6 2 (fun h => Nbar p)
                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => hnatCast (SAM.Clock.q (meter p G))) fun h => Tropic.Step.cost q6 (hnatCast (SAM.Clock.q (meter p G)))) (Tropic.fork q6 6 (fun h => Scale.v G)
                                      fun h => Tropic.Step.cost q6 (Scale.v G)))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q13) fun h => q12) (Tropic.fork q6 10 (fun h => q15) fun h => q18)) (Tropic.fork q6 13
                                      (Tropic.fork q6 12 (fun h => q19) fun h => q21) (Tropic.fork q6 14 (fun h => q16) (Tropic.fork q6 15 (fun h => q20) fun h => q22))))) (Tropic.fork q6 24 (Tropic.fork q6 20 (Tropic.fork q6 18
     (Tropic.fork q6 17 (fun h => Tropic.Op.inv q6 q22) fun h => q23) (Tropic.fork q6 19 (fun h => q24) fun h => q25)) (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Abar p) fun h => Abar p ^ 5) (Tropic.fork q6 23 (fun h => q26) fun h =>
     q17))) (Tropic.fork q6 28 (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => Scale.R.val (gap p G 19) + Scale.R.val (gap p G 30)) fun h => Tropic.Op.sub q6 (Scale.R.val (gap p G 19) + Scale.R.val (gap p G 30)) q24) (Tropic.fork q6 27
     (fun h => q27) fun h => q2)) (Tropic.fork q6 30 (Tropic.fork q6 29 (fun h => 1 / Abar p ^ 5) fun h => Tropic.Op.sub q6 (1 / Abar p ^ 5) q2) (Tropic.fork q6 31 (fun h => Tropic.Op.sub q6 q2 q10) (Tropic.fork q6 32 (fun h => q28)
     fun h => Tropic.Op.sub q6 (Abar p) q25))))) }
   have q30 := Tropic.spot_intro q6 q29 0 (Tropic.Op.sub q6 (Nbar p) q8) 6372339 rfl rfl
   have q31 := Tropic.spot_intro q6 q29 2 (Nbar p) 6372339 rfl rfl
   have q32 := Tropic.Lin.radd _ _ _ _ q30 _ _ (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) _ _ q31 (Tropic.Op.subRow q6 (Nbar p) q8)
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q29 8 q13 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) _ _ q31 (Tropic.Op.subRow q6 (Nbar p) q12)
   have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q32) _ q33
   have q41 := Tropic.spot_intro q6 q29 21 (Abar p) 6372339 rfl rfl
   have q44 := fun (q42 : Tropic.Good q6 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q42)
   have q45 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl)
   have q46 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q45)
   have q49 := fun (q47 : Tropic.Good q6 false false q8) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q8 127 rfl) q47)
   have q68 := Tropic.spot_intro q6 q29 33 (Tropic.Op.sub q6 (Abar p) q25) 6372339 rfl rfl
   have q69 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q25) (@Track.A_rule p))
   have q73 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ q68 q25 _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) _ _ q41 (@Tropic.Op.subRow q6 _ q25)))
   have q74 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q25) (@Track.A_rule p))
   have q109 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q8) (@Track.link p G _))
   have q123 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q29 32 q28 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) _ _ q41 (Tropic.Op.subRow q6 (Abar p) q16)
   have q124 := Tropic.Lin.rzPlus _ _ _ q123 _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ q68 q25 _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) _ _ q41 (@Tropic.Op.subRow q6 _ q25)))
   have q128 := Tropic.spot_intro q6 q29 7 (Tropic.Step.cost q6 (Scale.v G)) 6372339 rfl rfl
   have q129 := Tropic.Mag.marked _ _ _ _ _ q128 (Tropic.Mag.rootMark q6 (Scale.v G))
   have q130 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q45
   have q131 := Tropic.spot_intro q6 q29 6 (Scale.v G) 6372339 rfl rfl
   have q132 := @Iff.mp _ (¬Tropic.Cmp q6 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q10) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
   have q133 := Tropic.Mag.weak _ _ _ q7 _ _ q131 _ _ q128 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q132) (Tropic.Mag.twoMark q6 (Scale.v G))
   have q135 := Tropic.Mag.twoMark q6 (hnatCast (SAM.Clock.q (meter p G)))
   have q139 := Tropic.spot_intro q6 q29 31 (Tropic.Op.sub q6 q2 q10) 6372339 rfl rfl
   have q140 := @Iff.mp (q2 ≤ 1) (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 q10)) (Tropic.Op.leSub q6 q2 q10) (@And.right _ _ (@mist_bd p))
   have q144 := Tropic.spot_intro q6 q29 29 (1 / Abar p ^ 5 :) 6372339 rfl rfl
   have q145 := Tropic.Op.scaleMul _ _ _ (1 / Abar p ^ 5 :) _ _ (Tropic.Op.divRow q6 q10 (Abar p ^ 5 :)) (Tropic.Op.oneRow q6)
   have q146 := Tropic.Lin.rscale _ _ _ _ q144 _ _ (Tropic.spot_intro q6 q29 23 q26 6372339 rfl rfl) _ _ q145
   have q147 := Tropic.Lin.rzPlus _ _ _ q146 _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 30 _ 6372339 rfl rfl) q2 _ (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) _ _ q144 (@Tropic.Op.subRow q6 _ q2))
   have q149 := Tropic.spot_intro q6 q29 30 (Tropic.Op.sub q6 (1 / Abar p ^ 5) q2 :) 6372339 rfl rfl
   have q150 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / Abar p ^ 5) q2) :) (Tropic.Op.leSub q6 (1 / Abar p ^ 5 :) q2) (@And.left _ _ (@mist_bd p))
   have q175 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzPlus q6 q29 _ (@Tropic.Lin.radd q6 q29 q27 _ (Tropic.spot_intro q6 q29 27 q27 6372339 rfl rfl) q23 _ (@Tropic.spot_intro q6 q29 18 q23 6372339 rfl rfl) q2 _
     (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) (@Tropic.Op.subRow q6 q2 q23)) _ q147)
   have q183 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q29 q19 _ (@Tropic.spot_intro q6 q29 12 q19 6372339 rfl rfl) q15 _ (@Tropic.spot_intro q6 q29 10 q15 6372339 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 25 _ 6372339 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 26 _ 6372339 rfl rfl) q24 _ (Tropic.spot_intro q6 q29 19 q24 6372339 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 25 _ 6372339 rfl rfl)
     (@Tropic.Op.subRow q6 _ q24)))
   have q185 := Tropic.spot_intro q6 q29 4 (hnatCast (SAM.Clock.q (meter p G))) 6372339 rfl rfl
   have q186 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q45) 870400
   have q199 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (hnatCast (SAM.Clock.q (meter p G))) q10) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
   have q200 := Tropic.Mag.ofPow _ _ _ _ q185 _ _ (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q199)
   have q201 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q200)
   have q205 := Tropic.spot_intro q6 q29 22 (Abar p ^ 5 :) 6372339 rfl rfl
   have q215 := Tropic.Op.scaleMul _ _ _ q19 _ _ (Tropic.Op.divRow q6 q10 q20) (Tropic.Op.oneRow q6)
   have q216 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q29 12 q19 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 13 q21 6372339 rfl rfl) _ _ q215
   have q217 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzNeg _ _ _ q216)
   have q231 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 13)) 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 12)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 13))) 1))) 6372339 rfl rfl
   have q237 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 3)) 870400) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 14)) 19) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 15)) (Tropic.Pack.spot (Nat.pow 6372339 13)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6372339 9)) 200) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 16)) (Tropic.Pack.spot (Nat.pow 6372339 17)))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 18)) (Tropic.Pack.spot (Nat.pow 6372339 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 19)))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 4)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 1))))) 6800) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6372339 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 3)))) 870399) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 2)) 500)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 20))))) 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 21)) 5) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6372339 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 22)) (Tropic.Pack.spot (Nat.pow 6372339 23)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 1)))) 6800) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 9)))) 7000))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 20)))) 14) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 18)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6372339 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6372339 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 19)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 14)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 21)))) 5))))))) 6372339 rfl rfl
   have q243 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q45) 1574400
   have q257 := Tropic.Op.scaleMul _ _ _ q15 _ _ (Tropic.Op.divRow q6 q10 q17) (Tropic.Op.oneRow q6)
   have q258 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q29 10 q15 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 11 q18 6372339 rfl rfl) _ _ q257
   have q259 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzNeg _ _ _ q258)
   have q264 := Iff.mpr (Tropic.Step.inv_good q6 q17 q18 rfl true false) (Tropic.Step.pow_even q6 q16 q17 15 rfl)
   have q276 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 11)) 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 10)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 11))) 1))) 6372339 rfl rfl
   have q410 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 32)) (Tropic.Pack.spot (Nat.pow 6372339 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 32))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 21))) 1))) 6372339 rfl rfl
   have q416 := Tropic.Lin.ofZero _ _ true q28 _ (@Tropic.Lin.rzPlus q6 q29 _ (@Tropic.Lin.rzNeg q6 q29 _ q123) _ (@Tropic.Lin.radd q6 q29 _ _ q68 q25 _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) _ _ q41
     (@Tropic.Op.subRow q6 _ q25)))
   have q453 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q130 63999) _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ (Tropic.Mag.negUnit _ _ _ q200)) 500) _ (@Tropic.Mag.times q6 q29 _ _
     (@Tropic.Mag.strong q6 q29 _ q7 q10 _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q185 q199 q44) 64000))
   have q470 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q8) (@Track.link p G _))
   have q475 := fun (q473 : Tropic.Good q6 true true q8) => Tropic.Step.cmp_z _ _ _ _ q199 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q8 127 rfl) (@Tropic.Step.sign_zero q6 q8 (@Tropic.Step.pow_even q6 _ q8 64 rfl) q473))
   have q477 := fun (q469 : ¬Tropic.Promo q6 true q8 (Nbar p)) => have q471 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q469) (Tropic.Pack.spot
     (Nat.pow 6372339 0)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q30 q470) :); have q472 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ q8 _ (Tropic.Lin.rzNeg _ _ _ q32)) _ q471 :);
     (Tropic.Lin.finish q6 q29 true q8 true (Tropic.Pack.spot (Nat.pow 6372339 1)) (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 6372339 0)) (Tropic.Pack.spot (Nat.pow 6372339 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 2))) (Tropic.Pack.spot
        (Nat.pow 6372339 0)))) q472 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q475 :)
   have q478 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q477)
   have q479 := Tropic.Mag.ofPow _ _ _ _ q31 _ _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q7 _ _ q478 q49)
   have q480 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q479) 2
   have q491 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q477)
   have q502 := fun (q500 : Tropic.Good q6 true true q25) => Tropic.Step.cmp_link _ q7 _ _ q478 q49 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q25 499 rfl) (@Tropic.Step.sign_zero q6 q25 (@Tropic.Step.pow_even q6 _ q25 250 rfl) q500))
   have q504 := fun (q499 : ¬Tropic.Promo q6 true q25 (Abar p)) => Tropic.Lin.finish q6 q29 true q25 true (Tropic.Pack.spot (Nat.pow 6372339 20)) (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 33)) (Tropic.Pack.spot (Nat.pow 6372339 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 21))) (Tropic.Pack.spot (Nat.pow 6372339 33)))) (@Tropic.Lin.plus q6 q29 _ q25 _ q73 _ (@Tropic.Lin.plus q6 q29 _ q25 _ (@Tropic.Lin.ofNotPromo q6 q29 q25 _ _ _ q41 q499) _
     (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q68 q74))) 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q502
   have q505 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q504)
   have q507 := fun (q495 : ¬Tropic.Cmp q6 q7 (Abar p) q25) => have q496 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) q495 :); have q497 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6372339 20))) q496 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 33))) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q68 q69) :); have q498 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ _ _
     (@Tropic.Lin.radd q6 q29 _ _ q68 q25 _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) _ _ q41 (@Tropic.Op.subRow q6 _ q25))) _ q497 :);
     (Tropic.Lin.finish q6 q29 true (Abar p) true (Tropic.Pack.spot (Nat.pow 6372339 21)) q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 33)) (Tropic.Pack.spot (Nat.pow 6372339 20)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 33))))) q498 0
        (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q505 :)
   have q508 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q504)
   have q511 := fun (q509 : Tropic.Good q6 false false q25) => Tropic.Step.cmp_link _ q7 _ _ q478 q49 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q25 499 rfl) q509)
   have q512 := Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) (Classical.byContradiction q507) (Tropic.Step.cmp_link _ q7 _ _ q508 q511) (Tropic.Mag.twoMark q6 (Scale.v G))
   have q534 := Tropic.spot_intro q6 q29 5 (Tropic.Step.cost q6 (hnatCast (SAM.Clock.q (meter p G)))) 6372339 rfl rfl
   have q535 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G))))
   have q536 := Tropic.Mag.marked _ _ _ _ _ q534 (Tropic.Mag.rightMark _ _ _ _ q535)
   have q537 := Tropic.Step.cost_lb q6 (hnatCast (SAM.Clock.q (meter p G)))
   have q538 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G))))
   have q539 := Tropic.Mag.weak _ _ _ q7 _ _ q185 _ _ q534 q537 (Tropic.Step.cmp_z _ _ _ _ q199) q538
   have q544 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6372339 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 4)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 5))) 128) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 4)))) 128) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6372339 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 2)))))))) 6372339 rfl rfl
   have q546 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ q45) _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.marked q6 q29 _ _ _ q128 (@Tropic.Mag.leftMark q6 _ _ _ q535)) _ (@Tropic.Mag.weak q6 q29 _ q7 _ _ q131 _ _ q128
     (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q132) q538))
   have q547 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q131 q132 q44 _ q546 (@Tropic.checked q6 q29 _ 6372339 rfl rfl)
   have q554 := fun (q1 : ¬gap p G 19 + gap p G 30 ≤ Scale.res G q2 / q3) => have q288 := (fun (q286 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (Scale.R.val (gap p G 19) + Scale.R.val (gap p G 30)) q24)) => q1 (@Iff.mpr _ _
     (@RTrop.le G _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q24) (@Tropic.Step.sign_cover q6 _ q286))) :); have q289 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q6 q29 26 _ 6372339 rfl rfl) (Classical.byContradiction q288) :);
     have q521 := (fun (q35 : Tropic.Promo q6 true q8 q12) => have q50 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q35) q49 :); have q51 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) _ _
     (Tropic.spot_intro q6 q29 16 q22 6372339 rfl rfl) _ rfl q50 :); have q52 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q51) :); have q53 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q46 3) _
     (Tropic.Mag.times _ _ _ _ q52 5) :); have q57 := (fun (q55 : Tropic.Good q6 false false q22) => Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q35) q49 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q12 q22 199 rfl) q55) :);
     have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 16 q22 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) (@Scale.R.mod G q3) q57 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q105 := (fun
     (q103 : ¬Tropic.Good q6 true false q12) => Tropic.Step.promo_sign _ _ _ _ q35 (Tropic.Step.sign_cover _ _ q103) :); have q106 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl)
     (Classical.byContradiction q105) :); have q107 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ q13 _ (@Tropic.Lin.rzPlus q6 q29 _ q32 _ (@Tropic.Lin.rzNeg q6 q29 _ q33))) (Tropic.Pack.spot (Nat.pow 6372339 9)) q106 :);
     have q181 := (fun (q179 : Tropic.Good q6 false false (Tropic.Op.inv q6 q22)) => Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q35) q49 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q12 q22 199 rfl) (@Iff.mp _ _
     (@Tropic.Step.inv_good q6 q22 _ rfl _ _) q179)) :); have q456 := (fun (q39 : Tropic.Promo q6 true q12 (Nbar p)) => have q60 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q39) q50 :);
     have q61 := (Tropic.Mag.ofPow _ _ _ _ q31 _ _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) _ rfl q60 :); have q62 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q61) 2 :);
     have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.weak q6 q29 _ q7 q8 _ (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) q12 _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q35) q49 (@Tropic.Mag.twoMark q6 _)) 1000) :); have q78 := (fun (q76 : Tropic.Good q6 true true q25) => Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q39) q50 (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q6 _ q25 499 rfl) (@Tropic.Step.sign_zero q6 q25 (@Tropic.Step.pow_even q6 _ q25 250 rfl) q76)) :); have q80 := (fun (q72 : ¬Tropic.Promo q6 true q25 (Abar p)) => have q75 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q41 q72) (Tropic.Pack.spot (Nat.pow 6372339 33)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q68 q74) :); (Tropic.Lin.finish q6 q29 true q25 true
     (Tropic.Pack.spot (Nat.pow 6372339 20)) (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 33)) (Tropic.Pack.spot
     (Nat.pow 6372339 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21))) (Tropic.Pack.spot (Nat.pow 6372339 33))))
     (Tropic.Lin.plus _ _ _ _ _ q73 _ q75) 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q78 :) :); have q81 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q80) :); have q83 := (fun (q66 : ¬Tropic.Cmp q6 q7 (Abar p) q25) =>
     have q67 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) q66 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 20))) q67 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6372339 33))) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q68 q69) :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ _ _ (@Tropic.Lin.radd q6 q29 _ _
     (@Tropic.spot_intro q6 q29 33 _ 6372339 rfl rfl) q25 _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) _ _ q41 (@Tropic.Op.subRow q6 _ q25))) _ q70 :); (Tropic.Lin.finish q6 q29 true (Abar p) true (Tropic.Pack.spot
     (Nat.pow 6372339 21)) q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 33)) (Tropic.Pack.spot (Nat.pow 6372339 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 33))))) q71 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q81 :) :);
     have q84 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80) :); have q87 := (fun (q85 : Tropic.Good q6 false false q25) => Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q39) q50 (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q6 _ q25 499 rfl) q85) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) (Classical.byContradiction q83) (Tropic.Step.cmp_link _ q7 _ _ q84 q87)
     (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q119 := (fun (q40 : ¬Tropic.Cmp q6 (Scale.v G) (Abar p) q10) => have q54 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q41 q40 q44 :);
     have q59 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.times _ _ _ _ q58 5) :); have q93 := (fun (q65 : Tropic.Cmp q6 q7 (Nbar p) q12) => have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q29 _ _
     (@Tropic.Mag.weak q6 q29 _ q7 _ _ q31 q12 _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) q65 q60 (@Tropic.Mag.twoMark q6 _)) 1000) _ (Tropic.Mag.times _ _ _ _ q88 2) :); have q90 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q6 q29 _ _ (Tropic.Mag.times _ _ _ _ q58 5) _ q62) _ q89 :); have q91 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q29 _ _ (Tropic.Mag.times _ _ _ _ q46 3) _ (@Tropic.Mag.plus q6 q29 _ _
     (Tropic.Mag.times _ _ _ _ q52 5) _ q54)) _ q90 :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q41 q40 q44 _ q91 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :);
     (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) q93 :); have q99 := (fun (q64 : ¬Tropic.Promo q6 true (Nbar p) q13) =>
     have q95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 8 q13 6372339 rfl rfl) q64 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 9))) q94 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6372339 8))) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ _ _ q33) _ q96 :); (Tropic.Lin.finish q6 q29 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 6372339 2)) q31
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 8)) (Tropic.Pack.spot (Nat.pow 6372339 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6372339 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 8))))) q97 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q39) :) :);
     have q100 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q99) :); have q101 := (Tropic.Mag.weak _ _ _ q7 _ _ q31 _ _ (Tropic.spot_intro q6 q29 8 q13 6372339 rfl rfl) q100 q60 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
     have q111 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q99) :); have q113 := (fun (q102 : ¬Tropic.Cmp q6 q7 q13 q8) => have q108 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) q102 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 1))) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 0)))
     (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q30 q109) :); (Tropic.Lin.finish q6 q29 true q13 true (Tropic.Pack.spot (Nat.pow 6372339 8)) (Tropic.spot_intro q6 q29 8 q13 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 0)) (Tropic.Pack.spot (Nat.pow 6372339 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6372339 8)) (Tropic.Pack.spot (Nat.pow 6372339 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 2)))))) (Tropic.Pack.spot (Nat.pow 6372339 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 0))))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q110) 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q111 :) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q29 8 q13 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) (Classical.byContradiction q113) (Tropic.Step.cmp_link _ q7 _ _ q100 q60) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
     have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q88 2) _ (Tropic.Mag.times _ _ _ _ q114 1000) :); have q116 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q101 1000) _ q115 :);
     have q117 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q53 _ q59) _ (Tropic.Mag.plus _ _ _ _ q63 _ q116) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q41 q40 q44 _ q117
     (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :) :); have q120 := (Tropic.Op.impApp _ _ (@Scale.res_approx G (Abar p)) (Classical.byContradiction q119) :); have q121 := (@Iff.mp _ (¬Tropic.Cmp q6
     (Scale.v G) q10 q28) (@Iff.refl _) q120 :); have q155 := (fun (q153 : Tropic.Good q6 true true q26) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q80) (@Iff.mp _ _ (@Tropic.Step.pow_odd q6 _ _ 2 rfl _) (@Iff.mp _ _
     (@Tropic.Step.inv_good q6 _ q26 rfl _ _) q153)) :); have q157 := (fun (q143 : ¬Tropic.Promo q6 true q26 q2) => have q148 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) q143 :);
     have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 28))) q148 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 30))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q149 q150) :);
     have q152 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q147) _ q151 :); (Tropic.Lin.finish q6 q29 true q26 true (Tropic.Pack.spot (Nat.pow 6372339 23)) (Tropic.spot_intro q6 q29 23 q26 6372339 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 23)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6372339 30)) (Tropic.Pack.spot (Nat.pow 6372339 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 28)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 30))))) q152 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q155 :) :); have q158 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q157) :); have q160 := (fun
     (q137 : ¬Tropic.Cmp q6 q7 q2 q10) => have q138 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) q137 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 3))) q138 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 31))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q139 q140) :); have q142 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ q2 _
     (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 31 _ 6372339 rfl rfl) q10 _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) q2 _ (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) (@Tropic.Op.subRow q6 q2 q10))) _ q141 :);
     (Tropic.Lin.finish q6 q29 true q2 true (Tropic.Pack.spot (Nat.pow 6372339 28)) (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 31))
     (Tropic.Pack.spot (Nat.pow 6372339 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 31))))) q142 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q158 :) :); have q161 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q157) :); have q164 := (fun (q162 : Tropic.Good q6 false false q26) =>
     Tropic.Step.cmp_link _ q7 _ _ q84 q87 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ _ 4 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q26 rfl _ _) q162)) :); have q165 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) (Classical.byContradiction q160) (Tropic.Step.cmp_link _ q7 _ _ q161 q164) q135 :); have q167 := (fun (q134 : Tropic.Cmp q6 q7
     (Scale.v G) q2) => have q136 := (Tropic.Mag.weak _ _ _ _ _ _ q131 _ _ (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) q134 (Tropic.Step.cmp_z _ _ _ _ q132) q135 :); have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q131 q132 q44 _ (Tropic.Mag.plus _ _ _ _ q136 _ q165) (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q166 :) :); have q168 := (Tropic.Mag.strong _ _
     (Scale.v G) _ _ _ (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) _ _ q131 q167 (Tropic.Step.cmp_link _ q7 _ _ q161 q164) :); have q169 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q130 _ q129) _
     (Tropic.Mag.plus _ _ _ _ q133 _ q168) :); have q171 := (fun (q127 : ¬Tropic.Cmp q6 (Scale.v G) q2 q10) => have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _
     (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) q127 q44 _ q169 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q170 :) :); have q172 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
     (Classical.byContradiction q171) :); have q173 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q10 q27) (@Iff.refl _) q172 :); have q202 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.strong q6 q29 q7 q7 q10 _
     (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q185 q199 q44) 870399) _ (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.ofUnit q6 q29 q7 _ (@Tropic.Mag.negUnit q6 q29 _ q61)) 14) :); have q203 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q201 6800) _ q202 :); have q208 := (fun (q206 : (Tropic.Good q6 false false (Abar p ^ 5) :)) => Tropic.Step.cmp_link _ q7 _ _ q84 q87 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ _ 4 rfl) q206) :);
     have q209 := (Tropic.Mag.ofInv _ _ _ _ q205 _ _ (Tropic.spot_intro q6 q29 23 q26 6372339 rfl rfl) rfl q208 :); have q210 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 q7 _ (@Tropic.Mag.ofPow q6 q29 _ _ q41 _ _
     (@Tropic.spot_intro q6 q29 22 _ 6372339 rfl rfl) 5 rfl (Tropic.Step.cmp_link _ q7 _ _ q84 q87))) _ (Tropic.Mag.ofUnit _ _ q7 _ q209) :); have q211 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q29 q7 _
     (@Tropic.Mag.weak q6 q29 q7 q7 q8 _ (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) q12 _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q35) q49 (@Tropic.Mag.rootMark q6 q7)) 6800) _
     (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 q12 _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) _ _ q31 (Tropic.Step.promo_cmp _ _ _ _ q39) q50 (@Tropic.Mag.rootMark q6 q7)) 7000) :);
     have q252 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.strong q6 q29 q7 q7 q10 _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q185 q199 q44) 1574399) _ (@Tropic.Mag.times q6 q29 q7 _
     (@Tropic.Mag.ofUnit q6 q29 q7 _ (@Tropic.Mag.negUnit q6 q29 _ q61)) 25) :); have q253 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q29 q7 _ q201 12300) _ q252 :); have q255 := (Tropic.Mag.plus _ _ _ _ q210 _
     (@Tropic.Mag.plus q6 q29 q7 _ (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 q8 _ (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) q12 _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q35) q49 (Tropic.Mag.rootMark q6 q7)) 12300) _ (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 q12 _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) _ _ q31
     (Tropic.Step.promo_cmp _ _ _ _ q39) q50 (Tropic.Mag.rootMark q6 q7)) 12500)) :); have q310 := (Tropic.Mag.ofPow _ _ _ _ q41 _ _ q205 _ rfl (Tropic.Step.cmp_link _ q7 _ _ q84 q87) :); have q311 := (Tropic.Mag.times _ _ _ _
     (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q310) 19 :); have q312 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q209) 19 :); have q445 := (fun (q125 : Tropic.Promo q6 true q25 q16) =>
     have q187 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q125) q87 :); have q188 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) _ _
     (Tropic.spot_intro q6 q29 15 q20 6372339 rfl rfl) _ rfl q187 :); have q189 := (Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q188) :); have q192 := (fun (q190 : Tropic.Good q6 false false q20) => Tropic.Step.cmp_link _ q7 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q125) q87 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q16 q20 18 rfl) q190) :); have q193 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q29 15 q20 6372339 rfl rfl) _ _
     (Tropic.spot_intro q6 q29 13 q21 6372339 rfl rfl) rfl q192 :); have q194 := (Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q193) :); have q195 := (Tropic.Mag.plus _ _ _ _ q194 _ (@Tropic.Mag.ofUnit q6 q29 q7 _ q51) :);
     have q196 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q186 _ q189) _ q195 :); have q223 := (fun (q221 : Tropic.Good q6 true true q21) => Tropic.Step.promo_sign _ _ _ _ q125 (@Iff.mp _ _
     (@Tropic.Step.pow_odd q6 q16 q20 9 rfl _) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q20 q21 rfl _ _) q221)) :); have q225 := (fun (q220 : Tropic.Good q6 true true q19) => Tropic.Lin.finish q6 q29 true q21 true (Tropic.Pack.spot
     (Nat.pow 6372339 13)) (Tropic.spot_intro q6 q29 13 q21 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6372339 13)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 12)))) (@Tropic.Lin.plus q6 q29 _ q21 _ (@Tropic.Lin.ofZero q6 q29 _ q21 _ q216) _ (@Tropic.Lin.ofGood q6 q29 _ q21 _ q19 _
     (Tropic.spot_intro q6 q29 12 q19 6372339 rfl rfl) q220)) 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q223 :); have q227 := (fun (q214 : ¬Tropic.Cmp q6 q7 q19 q21) => have q218 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q29 13 q21 6372339 rfl rfl) q214 :); have q219 := (Tropic.Lin.plus _ _ _ _ _ q217 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 13))) q218 :); (Tropic.Lin.finish q6 q29 true q19 true (Tropic.Pack.spot
     (Nat.pow 6372339 12)) (Tropic.spot_intro q6 q29 12 q19 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 6372339 13)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 13)))) q219 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q225 :) :); have q233 := (fun (q228 : Tropic.Good q6 false false q19) =>
     have q229 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q6 q29 12 q19 6372339 rfl rfl) (Tropic.Step.of_zero q6 q19 true q228) :); have q230 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ q21 _ q216)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 12))) q229 :); (Tropic.Lin.finish q6 q29 true q21 true (Tropic.Pack.spot (Nat.pow 6372339 13)) (Tropic.spot_intro q6 q29 13 q21 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 13)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 12)))) q230 0 q231 q223 :) :);
     have q234 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 12 q19 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 13 q21 6372339 rfl rfl) (Classical.byContradiction q227) q233 (Tropic.Mag.rootMark q6 q7) :);
     have q244 := (Tropic.Mag.ofUnit _ _ q7 _ (@Tropic.Mag.negUnit q6 q29 _ (@Tropic.Mag.ofPow q6 q29 q16 _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) q17 _ (@Tropic.spot_intro q6 q29 24 q17 6372339 rfl rfl) 30 rfl q187)) :);
     have q247 := (fun (q245 : Tropic.Good q6 false false q17) => Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q125) q87 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q16 q17 29 rfl) q245) :);
     have q248 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q29 24 q17 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 11 q18 6372339 rfl rfl) rfl q247 :); have q249 := (Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q248) :);
     have q250 := (Tropic.Mag.plus _ _ _ _ q249 _ (@Tropic.Mag.ofUnit q6 q29 q7 _ q51) :); have q251 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q243 _ q244) _ q250 :); have q268 := (fun (q263 : Tropic.Good q6 true true q18) =>
     have q265 := (Iff.mp (Tropic.Step.inv_good q6 q17 q18 rfl false false) (Tropic.Step.sign_zero _ _ q264 q263) :); have q266 := (@Iff.mp (Tropic.Good q6 false false q17) (Tropic.Good q6 false false q16)
     (Tropic.Step.pow_zero_link q6 q16 q17 29 rfl) q265 :); (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q125) q87 q266 :) :); have q270 := (fun (q262 : Tropic.Good q6 true true q15) =>
     Tropic.Lin.finish q6 q29 true q18 true (Tropic.Pack.spot (Nat.pow 6372339 11)) (Tropic.spot_intro q6 q29 11 q18 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 10)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 11)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 10)))) (@Tropic.Lin.plus q6 q29 _ q18 _ (@Tropic.Lin.ofZero q6 q29 _ q18 _ q258) _
     (@Tropic.Lin.ofGood q6 q29 _ q18 _ q15 _ (Tropic.spot_intro q6 q29 10 q15 6372339 rfl rfl) q262)) 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q268 :); have q272 := (fun (q256 : ¬Tropic.Cmp q6 q7 q15 q18) =>
     have q260 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 11 q18 6372339 rfl rfl) q256 :); have q261 := (Tropic.Lin.plus _ _ _ _ _ q259 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 11))) q260 :);
     (Tropic.Lin.finish q6 q29 true q15 true (Tropic.Pack.spot (Nat.pow 6372339 10)) (Tropic.spot_intro q6 q29 10 q15 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6372339 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 11)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 11)))) q261 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q270 :) :);
     have q278 := (fun (q273 : Tropic.Good q6 false false q15) => have q274 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q29 10 q15 6372339 rfl rfl) (Tropic.Step.of_zero q6 q15 true q273) :);
     have q275 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ q18 _ q258) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 10))) q274 :); (Tropic.Lin.finish q6 q29 true q18 true (Tropic.Pack.spot (Nat.pow 6372339 11))
     (Tropic.spot_intro q6 q29 11 q18 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 11)) 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 10)))) q275 0 q276 q268 :) :); have q279 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 10 q15 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 11 q18 6372339 rfl rfl)
     (Classical.byContradiction q272) q278 (Tropic.Mag.rootMark q6 q7) :); have q306 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 15 q20 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) (@Scale.R.mod G
     (Scale.res G (Abar p) ^ 19 :)) q192 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q315 := (fun (q126 : Tropic.Cmp q6 q7 (Abar p) q16) => have q298 := (fun (q176 : Tropic.Promo q6 true q26 q23) =>
     have q178 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q176) q164 :); have q197 := (Tropic.Mag.ofUnit _ _ q7 _ (@Tropic.Mag.negUnit q6 q29 _ (@Tropic.Mag.ofMul q6 q29 q23 _
     (Tropic.spot_intro q6 q29 18 q23 6372339 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 17 _ 6372339 rfl rfl) q24 _ (Tropic.spot_intro q6 q29 19 q24 6372339 rfl rfl) (Tropic.Op.divRow q6 q23 q22) (@Tropic.Step.prod_nz q6 q23 _ q24
     (Tropic.Op.divRow q6 q23 q22) q178 q181))) :); have q198 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 q7 _ (@Tropic.Mag.ofInv q6 q29 q22 _ (Tropic.spot_intro q6 q29 16 q22 6372339 rfl rfl) _ _
     (@Tropic.spot_intro q6 q29 17 _ 6372339 rfl rfl) rfl q57)) _ q197 :); have q204 := (Tropic.Mag.plus _ _ _ _ q196 _ (Tropic.Mag.plus _ _ _ _ q198 _ q203) :); have q212 := (Tropic.Mag.weak _ _ _ q7 _ _
     (Tropic.spot_intro q6 q29 23 q26 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 18 q23 6372339 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q176) q164 (Tropic.Mag.rootMark q6 q7) :); have q213 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 q25 _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) q16 _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q125) q87
     (@Tropic.Mag.rootMark q6 q7)) 14) _ q212 :); have q239 := (fun (q184 : Tropic.Cmp q6 q7 q24 q19) => have q235 := (Tropic.Mag.plus _ _ _ _ q234 _ (@Tropic.Mag.plus q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 q24 _
     (Tropic.spot_intro q6 q29 19 q24 6372339 rfl rfl) q19 _ (Tropic.spot_intro q6 q29 12 q19 6372339 rfl rfl) q184 (@Tropic.Step.prod_nz q6 q23 _ q24 (Tropic.Op.divRow q6 q23 q22) q178 q181) (Tropic.Mag.rootMark q6 q7)) _
     (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 _ _ q41 q16 _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) q126 (Tropic.Step.cmp_link _ q7 _ _ q84 q87) (Tropic.Mag.rootMark q6 q7)) 5)) :);
     have q236 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q210 _ q211) _ (Tropic.Mag.plus _ _ _ _ q213 _ q235) :); have q238 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q185 q199 q44 _
     (Tropic.Mag.plus _ _ _ _ q204 _ q236) q237 :); (Tropic.Mag.finish _ _ q238 :) :); have q240 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 12 q19 6372339 rfl rfl) q239 :); have q241 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q24 _ q183) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 12))) q240 :); have q254 := (Tropic.Mag.plus _ _ _ _ q251 _ (Tropic.Mag.plus _ _ _ _ q198 _ q253) :); have q284 := (fun
     (q242 : Tropic.Cmp q6 q7 q24 q15) => have q280 := (Tropic.Mag.plus _ _ _ _ q279 _ (@Tropic.Mag.plus q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 q24 _ (Tropic.spot_intro q6 q29 19 q24 6372339 rfl rfl) q15 _
     (Tropic.spot_intro q6 q29 10 q15 6372339 rfl rfl) q242 (@Tropic.Step.prod_nz q6 q23 _ q24 (Tropic.Op.divRow q6 q23 q22) q178 q181) (Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.times q6 q29 q7 _
     (@Tropic.Mag.weak q6 q29 q7 q7 _ _ q41 q16 _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) q126 (Tropic.Step.cmp_link _ q7 _ _ q84 q87) (Tropic.Mag.rootMark q6 q7)) 5)) :); have q281 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q6 q29 q7 _ (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 q25 _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) q16 _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q125) q87 (Tropic.Mag.rootMark q6 q7)) 25) _ q212) _ q280 :); have q282 := (Tropic.Mag.plus _ _ _ _ q254 _ (Tropic.Mag.plus _ _ _ _ q255 _ q281) :); have q283 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q185 q199 q44 _ q282 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q283 :) :); have q285 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q29 10 q15 6372339 rfl rfl) q284 :); have q290 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 10))) q285 (Tropic.Pack.spot (Nat.pow 6372339 26)) q289 :); have q292 := (fun
     (q182 : ¬Tropic.Good q6 true true q24) => Tropic.Lin.finish q6 q29 true q24 true (Tropic.Pack.spot (Nat.pow 6372339 19)) (Tropic.spot_intro q6 q29 19 q24 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 12)) (Tropic.Pack.spot (Nat.pow 6372339 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 25)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6372339 26)) (Tropic.Pack.spot (Nat.pow 6372339 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 25)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 12)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 10))) (Tropic.Pack.spot (Nat.pow 6372339 26)))) (Tropic.Lin.plus _ _ _ _ _ q241 _ q290) 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q182 :); have q296 := (fun
     (q177 : Tropic.Good q6 true false q23) => have q293 := (Tropic.Step.prod_sign q6 q23 (Tropic.Op.inv q6 q22) q24 (Tropic.Op.divRow q6 q23 q22) false false q177 (@Iff.mpr _ _ (@Tropic.Step.inv_good q6 q22 _ rfl _ _)
     (@Tropic.Step.pow_even q6 q12 q22 100 rfl)) :); have q294 := (Tropic.Step.sign_zero _ _ q293 (Classical.byContradiction q292) :); (Tropic.Step.prod_nz _ q23 _ q24 (Tropic.Op.divRow q6 q23 q22) q178 q181 q294 :) :);
     (Tropic.Step.promo_sign _ _ _ _ q176 (Tropic.Step.sign_cover _ _ q296) :) :); have q299 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 18 q23 6372339 rfl rfl) q298 :); have q300 := (Tropic.Lin.plus _ _ _ _ _ q175
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 18))) q299 :); have q304 := (fun (q174 : ¬Tropic.Promo q6 true q26 q27) => have q301 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 27 q27 6372339 rfl rfl) q174 :);
     have q302 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 27))) q301 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 30))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q149 q150) :);
     (Tropic.Lin.finish q6 q29 true q26 true (Tropic.Pack.spot (Nat.pow 6372339 23)) (Tropic.spot_intro q6 q29 23 q26 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6372339 27)) (Tropic.Pack.spot (Nat.pow 6372339 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6372339 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 23)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 30)) (Tropic.Pack.spot (Nat.pow 6372339 28)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 29)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 27))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 30))))) (Tropic.Lin.plus _ _ _ _ _ q300 _ q302) 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q155 :) :); have q305 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q304) :);
     have q307 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q29 27 q27 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) q173 (Tropic.Step.cmp_link _ q7 _ _ q305 q164) :);
     have q308 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q306 5) _ (Tropic.Mag.times _ _ _ _ q307 18) :); have q309 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.times q6 q29 _ _ q46 24) _
     (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ (Tropic.Mag.negUnit _ _ _ q188)) 5)) _ q308 :); have q313 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q311 _ q312) _ (@Tropic.Mag.plus q6 q29 _ _
     (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.weak q6 q29 _ q7 q26 _ (Tropic.spot_intro q6 q29 23 q26 6372339 rfl rfl) q27 _ (Tropic.spot_intro q6 q29 27 q27 6372339 rfl rfl) q305 q164 (Tropic.Mag.twoMark q6 (Scale.v G))) 19) _
     (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.weak q6 q29 _ q7 _ _ q41 q16 _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) q126 (Tropic.Step.cmp_link _ q7 _ _ q84 q87) (Tropic.Mag.twoMark q6 (Scale.v G))) 95)) :);
     have q314 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 27 q27 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) q173 (Tropic.Step.cmp_link _ q7 _ _ q305 q164) _ (Tropic.Mag.plus _ _ _ _ q309 _ q313)
     (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q314 :) :); have q316 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) q315 :);
     have q404 := (Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q125) q87 (Tropic.Mag.rootMark q6 q7) :);
     have q419 := (fun (q417 : ¬Tropic.Good q6 true false q21) => Tropic.Step.promo_sign _ _ _ _ q125 (@Iff.mp _ _ (@Tropic.Step.pow_odd q6 q16 q20 9 rfl _) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q20 q21 rfl _ _)
     (@Tropic.Step.sign_cover q6 q21 q417))) :); have q420 := (Iff.mp (Tropic.Step.inv_good q6 q20 q21 rfl true false) (Classical.byContradiction q419) :); have q421 := (Iff.mp (Tropic.Step.pow_odd q6 q16 q20 9 rfl false) q420 :);
     have q422 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) q421 :); have q423 := (Tropic.Lin.plus _ _ _ _ _ q416 (Tropic.Pack.spot (Nat.pow 6372339 14)) q422 :); have q432 := (fun
     (q319 : Tropic.Promo q6 true q16 (Abar p)) => have q331 := (fun (q329 : Tropic.Good q6 true true q26) => Tropic.Step.promo_sign _ _ _ _ q319 (@Iff.mp _ _ (@Tropic.Step.pow_odd q6 _ _ 2 rfl _) (@Iff.mp _ _
     (@Tropic.Step.inv_good q6 _ q26 rfl _ _) q329)) :); have q333 := (fun (q328 : ¬Tropic.Promo q6 true q26 q2) => Tropic.Lin.finish q6 q29 true q26 true (Tropic.Pack.spot (Nat.pow 6372339 23))
     (Tropic.spot_intro q6 q29 23 q26 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6372339 23)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 30)) (Tropic.Pack.spot (Nat.pow 6372339 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 29))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 30))))) (@Tropic.Lin.plus q6 q29 _ q26 _ (Tropic.Lin.ofZero _ _ true q26 _ q147) _ (@Tropic.Lin.plus q6 q29 _ q26 _
     (@Tropic.Lin.ofNotPromo q6 q29 q26 _ q2 _ (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) q328) _ (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q149 q150))) 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q331 :);
     have q334 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q333) :); have q336 := (fun (q324 : ¬Tropic.Cmp q6 q7 q2 q10) => have q325 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) q324 :); have q326 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 3))) q325 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 31)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q139 q140) :); have q327 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ q2 _ (@Tropic.Lin.radd q6 q29 _ _ q139 q10 _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) q2 _
     (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) (@Tropic.Op.subRow q6 q2 q10))) _ q326 :); (Tropic.Lin.finish q6 q29 true q2 true (Tropic.Pack.spot (Nat.pow 6372339 28)) (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 31)) (Tropic.Pack.spot (Nat.pow 6372339 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 28)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6372339 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 31))))) q327 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q334 :) :); have q337 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q333) :); have q340 := (fun (q338 : Tropic.Good q6 false false q26) => Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q319) q187 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ _ 4 rfl)
     (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q26 rfl _ _) q338)) :); have q341 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl)
     (Classical.byContradiction q336) (Tropic.Step.cmp_link _ q7 _ _ q337 q340) q135 :); have q343 := (fun (q322 : Tropic.Cmp q6 q7 (Scale.v G) q2) => have q323 := (Tropic.Mag.weak _ _ _ _ _ _ q131 _ _
     (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) q322 (Tropic.Step.cmp_z _ _ _ _ q132) q135 :); have q342 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q131 q132 q44 _
     (Tropic.Mag.plus _ _ _ _ q323 _ q341) (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q342 :) :); have q344 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
     (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) _ _ q131 q343 (Tropic.Step.cmp_link _ q7 _ _ q337 q340) :); have q345 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q130 _ q129) _ (Tropic.Mag.plus _ _ _ _ q133 _ q344) :);
     have q347 := (fun (q321 : ¬Tropic.Cmp q6 (Scale.v G) q2 q10) => have q346 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 28 q2 6372339 rfl rfl) q321 q44 _ q345
     (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q346 :) :); have q348 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q347) :); have q349 := (@Iff.mp _ (¬Tropic.Cmp q6
     (Scale.v G) q10 q27) (@Iff.refl _) q348 :); have q361 := (fun (q359 : (Tropic.Good q6 false false (Abar p ^ 5) :)) => Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q319) q187 (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q6 _ _ 4 rfl) q359) :); have q362 := (Tropic.Mag.ofInv _ _ _ _ q205 _ _ (Tropic.spot_intro q6 q29 23 q26 6372339 rfl rfl) rfl q361 :); have q363 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 q7 _
     (@Tropic.Mag.ofPow q6 q29 _ _ q41 _ _ q205 5 rfl (@Tropic.Step.cmp_link q6 q7 q16 _ (Tropic.Step.promo_cmp _ _ _ _ q319) q187))) _ (Tropic.Mag.ofUnit _ _ q7 _ q362) :); have q373 := (Tropic.Mag.plus _ _ _ _ q363 _
     (@Tropic.Mag.plus q6 q29 q7 _ (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 q8 _ (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) q12 _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q35) q49 (Tropic.Mag.rootMark q6 q7)) 12300) _ (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 q12 _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) _ _ q31
     (Tropic.Step.promo_cmp _ _ _ _ q39) q50 (Tropic.Mag.rootMark q6 q7)) 12500)) :); have q398 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q319) q187 :); have q399 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _
     (Tropic.Mag.ofPow _ _ _ _ q41 _ _ q205 _ rfl q398) :); have q400 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q399 19) _ (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ q362) 19) :); have q403 := (fun
     (q320 : Tropic.Cmp q6 q7 (Abar p) q16) => have q389 := (fun (q351 : Tropic.Promo q6 true q26 q23) => have q353 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q351) q340 :); have q356 := (Tropic.Mag.ofUnit _ _ q7 _
     (@Tropic.Mag.negUnit q6 q29 _ (@Tropic.Mag.ofMul q6 q29 q23 _ (Tropic.spot_intro q6 q29 18 q23 6372339 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 17 _ 6372339 rfl rfl) q24 _ (Tropic.spot_intro q6 q29 19 q24 6372339 rfl rfl)
     (Tropic.Op.divRow q6 q23 q22) (@Tropic.Step.prod_nz q6 q23 _ q24 (Tropic.Op.divRow q6 q23 q22) q353 q181))) :); have q357 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 q7 _ (@Tropic.Mag.ofInv q6 q29 q22 _
     (Tropic.spot_intro q6 q29 16 q22 6372339 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 17 _ 6372339 rfl rfl) rfl q57)) _ q356 :); have q358 := (Tropic.Mag.plus _ _ _ _ q196 _ (Tropic.Mag.plus _ _ _ _ q357 _ q203) :); have q369 := (fun
     (q355 : Tropic.Cmp q6 q7 q24 q19) => have q364 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 19 q24 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 12 q19 6372339 rfl rfl) q355 (@Tropic.Step.prod_nz q6 q23 _ q24
     (Tropic.Op.divRow q6 q23 q22) q353 q181) (Tropic.Mag.rootMark q6 q7) :); have q365 := (Tropic.Mag.plus _ _ _ _ q364 _ (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 _ _ q41 q16 _
     (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) q320 (@Tropic.Step.cmp_link q6 q7 q16 _ (Tropic.Step.promo_cmp _ _ _ _ q319) q187) (Tropic.Mag.rootMark q6 q7)) 5) :); have q366 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q6 q29 q7 _ (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 q25 _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) q16 _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q125) q87 (Tropic.Mag.rootMark q6 q7)) 14) _ (@Tropic.Mag.weak q6 q29 q7 q7 q26 _ (Tropic.spot_intro q6 q29 23 q26 6372339 rfl rfl) q23 _ (Tropic.spot_intro q6 q29 18 q23 6372339 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q351) q340 (Tropic.Mag.rootMark q6 q7))) _ (Tropic.Mag.plus _ _ _ _ q234 _ q365) :); have q367 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q363 _ q211) _ q366 :);
     have q368 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q185 q199 q44 _ (Tropic.Mag.plus _ _ _ _ q358 _ q367) q237 :); (Tropic.Mag.finish _ _ q368 :) :);
     have q370 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 12 q19 6372339 rfl rfl) q369 :); have q371 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q183) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 12))) q370 :); have q379 := (fun (q372 : Tropic.Cmp q6 q7 q24 q15) => have q374 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 19 q24 6372339 rfl rfl) _ _
     (Tropic.spot_intro q6 q29 10 q15 6372339 rfl rfl) q372 (@Tropic.Step.prod_nz q6 q23 _ q24 (Tropic.Op.divRow q6 q23 q22) q353 q181) (Tropic.Mag.rootMark q6 q7) :); have q375 := (Tropic.Mag.plus _ _ _ _ q374 _
     (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 _ _ q41 q16 _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) q320 (@Tropic.Step.cmp_link q6 q7 q16 _ (Tropic.Step.promo_cmp _ _ _ _ q319) q187)
     (Tropic.Mag.rootMark q6 q7)) 5) :); have q376 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q29 q7 _ (@Tropic.Mag.times q6 q29 q7 _ (@Tropic.Mag.weak q6 q29 q7 q7 q25 _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) q16 _
     (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q125) q87 (Tropic.Mag.rootMark q6 q7)) 25) _ (@Tropic.Mag.weak q6 q29 q7 q7 q26 _ (Tropic.spot_intro q6 q29 23 q26 6372339 rfl rfl) q23 _
     (Tropic.spot_intro q6 q29 18 q23 6372339 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q351) q340 (Tropic.Mag.rootMark q6 q7))) _ (Tropic.Mag.plus _ _ _ _ q279 _ q375) :); have q377 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q6 q29 q7 _ q251 _ (@Tropic.Mag.plus q6 q29 q7 _ q357 _ q253)) _ (Tropic.Mag.plus _ _ _ _ q373 _ q376) :); have q378 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q185 q199 q44 _ q377 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q378 :) :); have q380 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q29 10 q15 6372339 rfl rfl) q379 :); have q381 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 10))) q380 (Tropic.Pack.spot (Nat.pow 6372339 26)) q289 :); have q383 := (fun
     (q354 : ¬Tropic.Good q6 true true q24) => Tropic.Lin.finish q6 q29 true q24 true (Tropic.Pack.spot (Nat.pow 6372339 19)) (Tropic.spot_intro q6 q29 19 q24 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 12)) (Tropic.Pack.spot (Nat.pow 6372339 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 25)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6372339 26)) (Tropic.Pack.spot (Nat.pow 6372339 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 25)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 12)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 10))) (Tropic.Pack.spot (Nat.pow 6372339 26)))) (Tropic.Lin.plus _ _ _ _ _ q371 _ q381) 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q354 :); have q387 := (fun
     (q352 : Tropic.Good q6 true false q23) => have q384 := (Tropic.Step.prod_sign q6 q23 (Tropic.Op.inv q6 q22) q24 (Tropic.Op.divRow q6 q23 q22) false false q352 (@Iff.mpr _ _ (@Tropic.Step.inv_good q6 q22 _ rfl _ _)
     (@Tropic.Step.pow_even q6 q12 q22 100 rfl)) :); have q385 := (Tropic.Step.sign_zero _ _ q384 (Classical.byContradiction q383) :); (Tropic.Step.prod_nz _ q23 _ q24 (Tropic.Op.divRow q6 q23 q22) q353 q181 q385 :) :);
     (Tropic.Step.promo_sign _ _ _ _ q351 (Tropic.Step.sign_cover _ _ q387) :) :); have q390 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 18 q23 6372339 rfl rfl) q389 :); have q391 := (Tropic.Lin.plus _ _ _ _ _ q175
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 18))) q390 :); have q395 := (fun (q350 : ¬Tropic.Promo q6 true q26 q27) => have q392 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 27 q27 6372339 rfl rfl) q350 :);
     have q393 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 27))) q392 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 30))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q149 q150) :);
     (Tropic.Lin.finish q6 q29 true q26 true (Tropic.Pack.spot (Nat.pow 6372339 23)) (Tropic.spot_intro q6 q29 23 q26 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6372339 27)) (Tropic.Pack.spot (Nat.pow 6372339 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6372339 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6372339 23)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 30)) (Tropic.Pack.spot (Nat.pow 6372339 28)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 29)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 27))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 30))))) (Tropic.Lin.plus _ _ _ _ _ q391 _ q393) 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q331 :) :); have q396 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q395) :);
     have q397 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.times q6 q29 _ _ q46 24) _ (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ (Tropic.Mag.negUnit _ _ _ q188)) 5)) _ (@Tropic.Mag.plus q6 q29 _ _
     (Tropic.Mag.times _ _ _ _ q306 5) _ (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.strong q6 q29 _ _ q27 _ (Tropic.spot_intro q6 q29 27 q27 6372339 rfl rfl) q10 _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) q349
     (Tropic.Step.cmp_link _ q7 _ _ q396 q340)) 18)) :); have q401 := (Tropic.Mag.plus _ _ _ _ q400 _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.weak q6 q29 _ q7 q26 _
     (Tropic.spot_intro q6 q29 23 q26 6372339 rfl rfl) q27 _ (Tropic.spot_intro q6 q29 27 q27 6372339 rfl rfl) q396 q340 (Tropic.Mag.twoMark q6 (Scale.v G))) 19) _ (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.weak q6 q29 _ q7 _ _ q41 q16 _
     (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) q320 q398 (Tropic.Mag.twoMark q6 (Scale.v G))) 95)) :); have q402 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 27 q27 6372339 rfl rfl) _ _
     (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) q349 (Tropic.Step.cmp_link _ q7 _ _ q396 q340) _ (Tropic.Mag.plus _ _ _ _ q397 _ q401) (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q402 :) :);
     have q406 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) q403 :); have q412 := (fun (q405 : ¬Tropic.Promo q6 true (Abar p) q28) => have q407 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q29 32 q28 6372339 rfl rfl) q405 :); have q408 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 14))) q406 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 32))) q407 :);
     have q409 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ _ _ q123) _ q408 :); (Tropic.Lin.finish q6 q29 true (Abar p) true (Tropic.Pack.spot (Nat.pow 6372339 21)) q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6372339 32)) (Tropic.Pack.spot (Nat.pow 6372339 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6372339 32))))) q409 0 q410 (Tropic.Step.promo_sign _ _ _ _ q319) :) :); have q413 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q412) :); have q414 := (Tropic.Mag.weak _ _ _ q7 _ _ q41 _ _
     (Tropic.spot_intro q6 q29 32 q28 6372339 rfl rfl) q413 q398 (Tropic.Mag.rootMark q6 q7) :); have q426 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q412) :); have q428 := (fun (q415 : ¬Tropic.Cmp q6 q7 q28 q25) =>
     have q424 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) q415 :); have q425 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 20))) q424 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6372339 33))) (@Tropic.Lin.ofGood q6 q29 _ q28 _ _ _ q68 q69) :); (Tropic.Lin.finish q6 q29 true q28 true (Tropic.Pack.spot (Nat.pow 6372339 32)) (Tropic.spot_intro q6 q29 32 q28 6372339 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 32)) (Tropic.Pack.spot (Nat.pow 6372339 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 33)) (Tropic.Pack.spot (Nat.pow 6372339 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21))))) (Tropic.Pack.spot
     (Nat.pow 6372339 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 33))))) (Tropic.Lin.plus _ _ _ _ _ q423 _ q425) 0
     (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q426 :) :); have q429 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 32 q28 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) (Classical.byContradiction q428)
     (Tropic.Step.cmp_link _ q7 _ _ q413 q398) (Tropic.Mag.rootMark q6 q7) :); have q430 := (Tropic.Mag.plus _ _ _ _ q404 _ (Tropic.Mag.plus _ _ _ _ q414 _ q429) :); have q431 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) _ _ q41 q403 q187 _ q430 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q431 :) :); have q437 := (fun (q318 : ¬Tropic.Promo q6 false q16 q28) =>
     have q433 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 32 q28 6372339 rfl rfl) q318 :); have q434 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q41 q432) (Tropic.Pack.spot (Nat.pow 6372339 32)) q433 :); have q435 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ q16 _ (@Tropic.Lin.rzNeg q6 q29 _ q123)) _ q434 :);
     (Tropic.Lin.finish q6 q29 true q16 true (Tropic.Pack.spot (Nat.pow 6372339 14)) (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6372339 32)) (Tropic.Pack.spot (Nat.pow 6372339 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21))) (Tropic.Pack.spot
     (Nat.pow 6372339 32)))) q435 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q125) :) :); have q438 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q437) :); have q440 := (fun
     (q317 : Tropic.Promo q6 true (Abar p) q28) => Tropic.Step.promo_sign _ _ _ _ q317 (Tropic.Step.sign_cover _ _ q438) :); have q441 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 32 q28 6372339 rfl rfl) q440 :);
     have q442 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 14))) q316 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 32))) q441 :); have q443 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q6 q29 _ _ _ q123) _ q442 :); (Tropic.Lin.finish q6 q29 true (Abar p) true (Tropic.Pack.spot (Nat.pow 6372339 21)) q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 32))
     (Tropic.Pack.spot (Nat.pow 6372339 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 32))))) q443 0 q410 q81 :) :); have q446 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 14 q16 6372339 rfl rfl) q445 :); have q447 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q124)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 14))) q446 :); have q451 := (fun (q122 : ¬Tropic.Promo q6 true q25 q28) => have q448 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 32 q28 6372339 rfl rfl) q122 :);
     have q449 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 32))) q448 (Tropic.Pack.spot (Nat.pow 6372339 33)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q68 q74) :); (Tropic.Lin.finish q6 q29 true q25 true
     (Tropic.Pack.spot (Nat.pow 6372339 20)) (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 32))
     (Tropic.Pack.spot (Nat.pow 6372339 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 33)) (Tropic.Pack.spot (Nat.pow 6372339 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 21)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 32))) (Tropic.Pack.spot
     (Nat.pow 6372339 33)))) (Tropic.Lin.plus _ _ _ _ _ q447 _ q449) 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q78 :) :); have q452 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q451) :);
     have q454 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ (@Tropic.Mag.negUnit q6 q29 _ q61)) _ (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.weak q6 q29 _ q7 q8 _
     (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) q12 _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q35) q49 (Tropic.Mag.twoMark q6 (Scale.v G))) 500)) _ (@Tropic.Mag.plus q6 q29 _ _
     (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.weak q6 q29 _ q7 q12 _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) _ _ q31 (Tropic.Step.promo_cmp _ _ _ _ q39) q50 (Tropic.Mag.twoMark q6 (Scale.v G))) 500) _
     (@Tropic.Mag.weak q6 q29 _ q7 q25 _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) q28 _ (Tropic.spot_intro q6 q29 32 q28 6372339 rfl rfl) q452 q87 (Tropic.Mag.twoMark q6 (Scale.v G)))) :);
     have q455 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 32 q28 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) q121 (Tropic.Step.cmp_link _ q7 _ _ q452 q87) _ (Tropic.Mag.plus _ _ _ _ q453 _ q454)
     (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q455 :) :); have q461 := (fun (q38 : ¬Tropic.Promo q6 false q12 q13) => have q457 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q29 8 q13 6372339 rfl rfl) q38 :); have q458 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q456) (Tropic.Pack.spot
     (Nat.pow 6372339 8)) q457 :); have q459 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ q12 _ (@Tropic.Lin.rzNeg q6 q29 _ q33)) _ q458 :); (Tropic.Lin.finish q6 q29 true q12 true (Tropic.Pack.spot (Nat.pow 6372339 9))
     (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 8)) (Tropic.Pack.spot (Nat.pow 6372339 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 2))) (Tropic.Pack.spot (Nat.pow 6372339 8)))) q459 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q35) :) :);
     have q462 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q461) :); have q463 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.times q6 q29 _ _ q130 127) _ (@Tropic.Mag.ofUnit q6 q29 _ _
     (Tropic.Mag.negUnit _ _ _ q200))) _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.strong q6 q29 _ q7 q10 _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q185 q199 q44) 128) _
     (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.weak q6 q29 _ q7 q8 _ (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) q12 _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q35) q49 (Tropic.Mag.twoMark q6
     (Scale.v G))) _ (@Tropic.Mag.weak q6 q29 _ q7 q12 _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) q13 _ (Tropic.spot_intro q6 q29 8 q13 6372339 rfl rfl) q462 q50 (Tropic.Mag.twoMark q6 (Scale.v G))))) :); have q465 := (fun
     (q37 : ¬Tropic.Cmp q6 (Scale.v G) q10 q13) => have q464 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 8 q13 6372339 rfl rfl) _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) q37
     (Tropic.Step.cmp_link _ q7 _ _ q462 q50) _ q463 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q464 :) :); have q467 := (fun (q36 : Tropic.Cmp q6 (Scale.v G) (Nbar p) q10) => @Iff.mp _ (¬Tropic.Cmp q6
     (Scale.v G) q10 q13) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q36) (Classical.byContradiction q465) :); have q481 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q58 5) _ q480 :);
     have q485 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q461) :); have q487 := (fun (q484 : Tropic.Promo q6 true (Nbar p) q13) => Tropic.Step.promo_sign _ _ _ _ q484 (Tropic.Step.sign_cover _ _ q485) :);
     have q488 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 8 q13 6372339 rfl rfl) q487 :); have q493 := (fun (q482 : ¬Tropic.Cmp q6 q7 (Nbar p) q12) => have q483 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) q482 :); have q489 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 9))) q483 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 8))) q488 :);
     have q490 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ _ _ q33) _ q489 :); (Tropic.Lin.finish q6 q29 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 6372339 2)) q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6372339 8)) (Tropic.Pack.spot (Nat.pow 6372339 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6372339 8))))) q490 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q491 :) :); have q494 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) (Classical.byContradiction q493)
     (Tropic.Step.cmp_link _ q7 _ _ q478 q49) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q513 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q494 1000) _ (Tropic.Mag.times _ _ _ _ q512 2) :); have q516 := (fun
     (q468 : ¬Tropic.Cmp q6 (Scale.v G) (Abar p) q10) => have q514 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q29 _ _ (Tropic.Mag.times _ _ _ _ q46 3) _ (@Tropic.Mag.plus q6 q29 _ _ (Tropic.Mag.times _ _ _ _ q52 5) _
     (@Tropic.Mag.strong q6 q29 _ _ q10 _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q41 q468 q44))) _ (Tropic.Mag.plus _ _ _ _ q481 _ q513) :); have q515 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q41 q468 q44 _ q514 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q515 :) :); have q517 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _
     (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) (Classical.byContradiction q516) (Tropic.Step.cmp_link _ q7 _ _ q508 q511) (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q518 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q130 499) _ q517 :); have q519 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.strong q6 q29 _ _ q10 _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q31 q467 q44) 499) _
     (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ (@Tropic.Mag.negUnit q6 q29 _ q479)) _ (@Tropic.Mag.weak q6 q29 _ q7 q25 _ (Tropic.spot_intro q6 q29 20 q25 6372339 rfl rfl) _ _ q41 q508 q511 (Tropic.Mag.twoMark q6
     (Scale.v G)))) :); have q520 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q31 q467 q44 _ (Tropic.Mag.plus _ _ _ _ q518 _ q519) (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :);
     (Tropic.Mag.finish _ _ q520 :) :); have q522 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 9 q12 6372339 rfl rfl) q521 :); have q523 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q34)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 9))) q522 :); have q527 := (fun (q14 : ¬Tropic.Promo q6 true q8 q13) => have q524 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 8 q13 6372339 rfl rfl) q14 :);
     have q525 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6372339 0)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q30 q470) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 8))) q524 :); (Tropic.Lin.finish q6 q29 true q8 true
     (Tropic.Pack.spot (Nat.pow 6372339 1)) (@Tropic.spot_intro q6 _ 1 q8 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 0))
     (Tropic.Pack.spot (Nat.pow 6372339 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 8)) (Tropic.Pack.spot (Nat.pow 6372339 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6372339 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 8)))))
     (Tropic.Lin.plus _ _ _ _ _ q523 _ q525) 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q475 :) :); have q528 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q527) :); have q529 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.times q6 q29 _ _ q130 127) _ (@Tropic.Mag.ofUnit q6 q29 _ _ (Tropic.Mag.negUnit _ _ _ q200))) _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.strong q6 q29 _ q7 q10 _
     (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q185 q199 q44) 128) _ (@Tropic.Mag.weak q6 q29 _ q7 q8 _ (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) q13 _ (Tropic.spot_intro q6 q29 8 q13 6372339 rfl rfl) q528 q49
     (Tropic.Mag.twoMark q6 (Scale.v G)))) :); have q531 := (fun (q11 : ¬Tropic.Cmp q6 (Scale.v G) q10 q13) => have q530 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 8 q13 6372339 rfl rfl) _ _
     (@Tropic.spot_intro q6 _ 3 q10 6372339 rfl rfl) q11 (Tropic.Step.cmp_link _ q7 _ _ q528 q49) _ q529 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) :); (Tropic.Mag.finish _ _ q530 :) :); have q533 := (fun (q9 : Tropic.Cmp q6 (Scale.v G)
     (Nbar p) q10) => @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q10 q13) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q9) (Classical.byContradiction q531) :); have q549 := (fun (q4 : Tropic.Cmp q6 q7 (Nbar p) q8) =>
     have q540 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) q4 (Tropic.Step.cmp_link _ q7 _ _ q478 q49) q538 :); have q541 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q539 128) _ q540 :);
     have q542 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q536 128) _ q541 :); have q543 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ q45) _
     (@Tropic.Mag.ofUnit q6 q29 _ _ q200)) _ q542 :); have q545 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q10 6372339 rfl rfl) _ _ q31 q533 q44 _ q543 q544 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q545 q547) :) :); have q550 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 1 q8 6372339 rfl rfl) q549 :); have q551 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6372339 1))) q550 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 0))) (@Tropic.Lin.ofGood q6 q29 _ _ _ _ _ q30 q109) :); have q552 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Nbar p) _ q32) _ q551 :);
     (Tropic.Lin.finish q6 q29 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 6372339 2)) (@Tropic.spot_intro _ _ 2 _ 6372339 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6372339 0))
        (Tropic.Pack.spot (Nat.pow 6372339 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6372339 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 6372339 0))))) q552 0 (@Tropic.checked q6 q29 _ 6372339 rfl rfl) q491 :)
   exact Classical.byContradiction q554)

theorem Running.single {r} (h : a.Running r) (f : Steps p) :
    a.loss r f ≤ toll p G :=
  le_trans (le_add_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 30))
                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                        have q5 := Tropic.spot_intro q4 (({ base := 5, env := Tropic.fork q4 0 (fun h => q2) fun h => Tropic.Op.inv q4 (Scale.R.val (Scale.res G (Abar p)) ^ 30) } : (Tropic.Basis q4)) :) 0 q2 5 rfl rfl
                                        have q6 := Tropic.spot_intro q4 (({ base := 5, env := Tropic.fork q4 0 (fun h => q2) fun h => Tropic.Op.inv q4 (Scale.R.val (Scale.res G (Abar p)) ^ 30) } : (Tropic.Basis q4)) :) 1 (Tropic.Op.inv q4
                                          (Scale.R.val (Scale.res G (Abar p)) ^ 30) :) 5 rfl rfl
                                        have q7 := Tropic.Op.divRow q4 (Tropic.Step.one q4) (Scale.R.val (Scale.res G (Abar p)) ^ 30 :)
                                        have q8 := Tropic.Op.scaleMul _ _ _ q2 _ _ q7 (Tropic.Op.oneRow q4)
                                        have q9 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rscale _ _ _ _ q5 _ _ q6 _ _ q8)
                                        have q10 := Tropic.Step.pow_even q4 (Scale.R.val (Scale.res G (Abar p))) (Scale.R.val (Scale.res G (Abar p)) ^ 30 :) 15 rfl
                                        have q11 := Tropic.Step.inv_good q4 (Scale.R.val (Scale.res G (Abar p)) ^ 30 :) (Tropic.Op.inv q4 (Scale.R.val (Scale.res G (Abar p)) ^ 30) :) rfl true false
                                        have q12 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q6 (Iff.mpr q11 q10)
                                        have q13 := Tropic.Lin.plus _ _ _ _ _ q9 (Tropic.Pack.spot (Nat.pow 5 1)) q12
                                        have q17 := fun (q1 : ¬0 ≤ gap p G 30) => have q15 := (fun (q14 : Tropic.Good q4 true false q2) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q14) :);
                                          (Tropic.Lin.finish q4 (({ base := 5, env := Tropic.fork q4 0 (fun h => q2) fun h => Tropic.Op.inv q4 (Scale.R.val (Scale.res G (Abar p)) ^ 30) } : (Tropic.Basis q4)) :) true q2 false
                                             (Tropic.Pack.spot (Nat.pow 5 0)) (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 5 0)) 1) (Tropic.Pack.swap
                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 5 1)) 1))) (Tropic.Pack.spot (Nat.pow 5 1))) q13 0 (@Tropic.checked q4 _ _ 5 rfl rfl) q15 :)
                                        exact Classical.byContradiction q17)))
    (Running.allowance a h f)

set_option maxHeartbeats 4000000 in
private theorem head_count (s : Scene p) (i : Color) (hi : s.Pending i) :
    (a.store (s.push i 1)).dim ≤ (a.head (move hi)).dim + gap p G 30 := by
  let m : Masks p := Transfer.Prog.read { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue // (delta% (delta% ρ.1).2).n (delta% ρ.2) < Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2) } (fun
    (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue // (delta% (delta% ρ.1).2).n (delta% ρ.2) < Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2) }) => Mask (delta% (delta% (delta% (delta% ρ.1).1).1).2))
    (fun (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue // (delta% (delta% ρ.1).2).n (delta% ρ.2) < Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2) }) =>
    Step.head { s := (delta% (delta% (delta% ρ.1).1).2), i := (delta% (delta% ρ.1).2), active := ((fun hpb0 => (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q1 := @Subtype.property ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) hpb0
                          exact move._proof_1 (⟨⟨⟨⟨PUnit.unit, hpb0.val.fst.fst.snd⟩, hpb0.val.fst.snd⟩, hpb0.val.snd⟩, q1⟩)))) : ∀ (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue // (delta% (delta% ρ.1).2).n (delta% ρ.2) < Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2) }), @LT.lt ℕ _ (@Shape.n ((delta% (delta% (delta% (delta% (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) => @LT.lt Nat instLTNat (@Shape.n (delta% (delta% (delta% ρ.1).1).2) (@Board.toShape (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2)) ρ.2).1).1).1).2)) (@Board.toShape ((delta% (delta% (delta% (delta% (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) => @LT.lt Nat instLTNat (@Shape.n (delta% (delta% (delta% ρ.1).1).2) (@Board.toShape (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2)) ρ.2).1).1).1).2)) ((delta% (delta% (delta% (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) => @LT.lt Nat instLTNat (@Shape.n (delta% (delta% (delta% ρ.1).1).2) (@Board.toShape (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2)) ρ.2).1).1).2))) ((delta% (delta% (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) => @LT.lt Nat instLTNat (@Shape.n (delta% (delta% (delta% ρ.1).1).2) (@Board.toShape (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2)) ρ.2).1).2))) (@Stage.full ((delta% (delta% (delta% (delta% (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) => @LT.lt Nat instLTNat (@Shape.n (delta% (delta% (delta% ρ.1).1).2) (@Board.toShape (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2)) ρ.2).1).1).1).2)) ((delta% (delta% (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) => @LT.lt Nat instLTNat (@Shape.n (delta% (delta% (delta% ρ.1).1).2) (@Board.toShape (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board (delta% ρ.2)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2)) ρ.2).1).2)))) ρ }) (Transfer.Prog.assumeProof ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue) => (delta% (delta% ρ.1).2).n (delta% ρ.2) < Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Scene.Pending s i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun (ρ : (_ : PUnit.{1}) × Stage) => Board (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun (ρ : (_ : PUnit.{1}) × Stage) => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) (fixed Stage) Transfer.Prog.empty p) s) i) hi) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun (ρ : (_ : PUnit.{1}) × Stage) => Mask (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                          let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q7
                          have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q26 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i)))
                            (q6 : Rep q4.stage s q5) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                            have q12 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q8 _ s _ q5 q11 q6 :); have q24 := (fun (q9 : ShelfModel.Sample → Hue) (q10 : Rep q4.stage i q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                            Hue) Color _ i _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q13 :); have q23 := (fun (q15 : Reidx q4.stage) (q16 : ∀ (i : ShelfModel.Sample), (q5
                            (q15.run i)).n (q9 (q15.run i)) < Stage.full (q2 (q4.run (q15.run i))) (q9 (q15.run i))) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q15.run i)))
                            (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q4) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q8 _ s _ (fun i => q5 (q15.run i)) q17 (Rep.reidx q6 q15) :);
                            have q19 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q9 (q15.run i)) q18 (Rep.reidx q10 q15) :); have q20 := (@Transfer.Prog.models_assumeProof q15.stage
                            ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending s i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color
                            (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q8 q7 s) i) hi (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q15.run i))⟩, q5 (q15.run i)⟩, q9 (q15.run i)⟩) q16 q19 :);
                            have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q17 :); have q22 := (@Transfer.Prog.fits q15.stage
                            ({ ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue // ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2 }) (fun ρ => Mask ρ.1.1.1.2) (fun ρ =>
                            Step.head { s := ρ.1.1.2, i := ρ.1.2, active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.1.2⟩, ρ.1.2⟩, ρ.2⟩ }) (Transfer.Prog.assumeProof ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ =>
                            ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending s i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
                            Board ρ.2) q8 q7 s) i) hi) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q7) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q15.run i))⟩, q5 (q15.run i)⟩, q9 (q15.run i)⟩, q16 i⟩) q20 q21 :);
                            (Transfer.doneBase q15.stage _ q22 :) :); (Transfer.dischargeProof _ _ _ hi _ q14 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type Hue) q24 :) :);
                            have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q27 :);
                            (Transfer.discharge _ _ _ _ _ q28 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q29 :)
                          exact Transfer.doneClose _ _ q31))
  have e : weight (stageMask (s.push i 1)) ≤ weight m + 1/(Abar p)^30 := by
    unfold m
    (suffices q0 : ∀ {x12 : Stage}, ∀ (x13 : Board x12), ∀ (x14 : Hue), ∀ (x15 : x13.n x14 < Stage.full x12 x14), @LE.le ℝ _ (@stake x12 (@scene x12 (@Board.push x12 x13 x14 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) (stake
       (Step.head { s := x13, i := x14, active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, x12⟩, x13⟩, x14⟩, x15⟩ }) + 1 / Nat.cast (Stage.A x12) ^ 30) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q7
        let q17 := stageMask (Scene.push s i 1)
        let q25 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q7
        let q29 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q8 q7 s) i
        let q30 := Transfer.Prog.assumeProof ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending s i) q29 hi
        have q59 := fun (q31 : ShelfModel.Stage) => have q57 := (fun (q32 : ShelfModel.Sample → Stage) (q33 : Rep q31 p q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q32
          (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q34 :); have q56 := (fun (q36 : Reidx q31) (q37 : (i : ShelfModel.Sample) → Board (q32 (q36.run i)))
          (q38 : Rep q36.stage s q37) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q32 (q36.run i)) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q33 q36) :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q8 _ s _ q37 q41 q38 :); have q54 := (fun (q39 : ShelfModel.Sample → Hue) (q40 : Rep q36.stage i q39) => have q43 := (Transfer.Prog.models_push _ (fun ρ =>
          Hue) Color _ i _ q39 q42 q40 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q43 :); have q53 := (fun (q45 : Reidx q36.stage) (q46 : ∀ (i : ShelfModel.Sample), (q37 (q45.run i)).n
          (q39 (q45.run i)) < Stage.full (q32 (q36.run (q45.run i))) (q39 (q45.run i))) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q32 (q36.run (q45.run i)))
          (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q33 q36) q45) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q8 _ s _ (fun i => q37 (q45.run i)) q47 (Rep.reidx q38 q45) :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q39 (q45.run i)) q48 (Rep.reidx q40 q45) :); have q50 := (@Transfer.Prog.models_assumeProof q45.stage
          ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending s i) q29 hi (fun i => ⟨⟨⟨PUnit.unit, q32 (q36.run (q45.run i))⟩, q37 (q45.run i)⟩, q39
          (q45.run i)⟩) q46 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q47 :); have q52 := (@Transfer.Prog.fits q45.stage
          ({ ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue // ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2 }) (fun ρ => Mask ρ.1.1.1.2) (fun ρ =>
          Step.head { s := ρ.1.1.2, i := ρ.1.2, active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.1.2⟩, ρ.1.2⟩, ρ.2⟩ }) q30 q25 (fun i => ⟨⟨⟨⟨PUnit.unit, q32 (q36.run (q45.run i))⟩, q37 (q45.run i)⟩, q39
          (q45.run i)⟩, q46 i⟩) q50 q51 :); (Transfer.doneBase q45.stage _ q52 :) :); (Transfer.dischargeProof _ _ _ hi _ q44 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage Type Hue) q54 :) :);
          (Transfer.discharge _ _ _ _ _ q35 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Stage) q57 :)
        have q60 := Transfer.doneClose _ _ q59
        let q61 := Transfer.Prog.read { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue // ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2 } (fun
          (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue // ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2 }) => Mask ρ.1.1.1.2) (fun
          (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue // ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2 }) =>
          Step.head { s := ρ.1.1.2, i := ρ.1.2, active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.1.2⟩, ρ.1.2⟩, ρ.2⟩ }) q30 q25 q60
        let q62 := weight q61
        let q63 := Abar p ^ 30
        let q64 := 1 / q63
        have q67 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q63
        have q69 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 30 (Abar p)
        have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q84 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
          Board ρ.2) q8 _ s _ q5 q11 q6 :); have q82 := (fun (q9 : ShelfModel.Sample → Hue) (q10 : Rep q4.stage i q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q9 q12 q10 :);
          have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q13 :); have q81 := (fun (q15 : Reidx q4.stage) (q16 : ∀ (i : ShelfModel.Sample), (q5 (q15.run i)).n (q9 (q15.run i)) < Stage.full (q2
          (q4.run (q15.run i))) (q9 (q15.run i))) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
          (Rep.reidx q3 q4) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q8 _ s _ (fun i => q5 (q15.run i)) q18 (Rep.reidx q6 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i =>
          q9 (q15.run i)) q19 (Rep.reidx q10 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q20 (@Transfer.tr_std q15.stage ℕ 1) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Scene.push._proof_1 p s i 1) _ q21 :); have q23 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q8 q7 (Scene.push s i 1) (fun i => ⟨PUnit.unit, q2 (q4.run (q15.run i))⟩) (fun i =>
          Board.push (q5 (q15.run i)) (q9 (q15.run i)) 1) q18 q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@stageMask._proof_1 p (Scene.push s i 1)) _ q23 :); have q26 := (@Transfer.Prog.models_push q15.stage
          ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q25 q7 q17 (fun i => ⟨PUnit.unit, q2 (q4.run (q15.run i))⟩) (fun i => scene (Board.push (q5 (q15.run i)) (q9 (q15.run i)) 1)) q18 q24 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
          (@weight._proof_1 p q17) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (weight q17) _ (fun i => stake (scene (Board.push (q5 (q15.run i)) (q9 (q15.run i)) 1)))
          (@Transfer.Prog.models_empty q15.stage) q27 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@weight._proof_1 p q61) _ (@Transfer.Prog.models_push _ _ _ q25 q7 q61 _ _ q18 (@Transfer.Prog.rep_read _ _ _ _ q30 q25 q60 _
          (@Transfer.Prog.models_assumeProof _ _ _ _ q29 hi _ q16 q20))) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q62 _ (fun i => stake
          (Step.head { s := q5 (q15.run i), i := q9 (q15.run i), active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q15.run i))⟩, q5 (q15.run i)⟩, q9 (q15.run i)⟩, q16 i⟩ })) (@Transfer.Prog.models_empty q15.stage) q65 :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage ℝ 1) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _
          (Abar._proof_1 p) _ q18 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Abar p) _ (fun i => Nat.cast (Stage.A (q2 (q4.run (q15.run i))))) (@Transfer.Prog.models_empty q15.stage) q70 :);
          have q72 := (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q63 _ ((fun i => Nat.cast (Stage.A (q2 (q4.run
          (q15.run i)))) ^ 30 : (ShelfModel.Sample → ℝ)) :) q68 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q64 _ ((fun i => 1 / Nat.cast (Stage.A (q2 (q4.run
          (q15.run i)))) ^ 30 : (ShelfModel.Sample → ℝ)) :) q66 (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q73) :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q62 q64) _ q74 :);
          have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q62 + q64) _ (fun i => stake (Step.head { s := q5 (q15.run i), i := q9 (q15.run i), active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q15.run i))⟩, q5
          (q15.run i)⟩, q9 (q15.run i)⟩, q16 i⟩ }) + 1 / Nat.cast (Stage.A (q2 (q4.run (q15.run i)))) ^ 30 :) q28 q75 :); have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q76 :); have q79 := (fun
          (q78 : ShelfModel.Sample) => q0 _ _ (q16 q78) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q77 q79) :) :); (Transfer.dischargeProof _ _ _ hi _ q14 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q4.stage Type Hue) q82 :) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Board ρ.2) _ _ q85 :); (Transfer.discharge _ _ _ _ _ q86 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q87 :)
        exact Transfer.doneClose _ _ q89); clear p a track head_count s i hi m; intro p s i hi); exact Step.head_stake ⟨s,i,hi⟩
  have one : gap p G 30 = G.res (1/(Abar p)^30) := by
    rw [gap,Scale.res_div,Scale.res_one,Scale.res_pow] <;> (first
                                                            | (set_option backward.isDefEq.respectTransparency false in
                                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                               let q5 := Tropic.Step.one q4
                                                               have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                               let q8 := Tropic.Step.two q4
                                                               have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q8 (hnatCast (SAM.Clock.q (meter p G))) q5) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                                                               let q10 : (Tropic.Basis q4) := { base := 258007, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Abar p) (Tropic.fork q4 2 (fun h => hnatCast
                                                                                                  (SAM.Clock.q (meter p G))) (Tropic.fork q4 3 (fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128) fun h => Nbar p))) (Tropic.fork q4 7
                                                                 (Tropic.fork q4 5 (fun h => Nbar p ^ 500) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (hnatCast (SAM.Clock.q (meter p G)))) fun h => Scale.v G)) (Tropic.fork q4 8
                                                                 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (Abar p) (Nbar p ^ 500)) fun h => Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q
                                                                 (meter p G)) ^ 128)))) }
                                                               have q11 := Tropic.spot_intro q4 q10 2 (hnatCast (SAM.Clock.q (meter p G))) 258007 rfl rfl
                                                               have q12 := Tropic.spot_intro q4 q10 3 ((hnatCast (SAM.Clock.q (meter p G)) ^ 128 : (NSA.Obj.El (fixed ℝ))) :) 258007 rfl rfl
                                                               have q13 := @Eq.refl (NSA.Obj.El (fixed ℝ)) ((hnatCast (SAM.Clock.q (meter p G)) ^ 128 : (NSA.Obj.El (fixed ℝ))) :)
                                                               have q14 := Tropic.Mag.ofPow _ _ _ _ q11 _ _ q12 _ q13 (Tropic.Step.cmp_z _ _ _ _ q9)
                                                               let q15 := Tropic.Mag.join q4 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))
                                                               have q16 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q14) 500
                                                               have q17 := Tropic.spot_intro q4 q10 4 (Nbar p) 258007 rfl rfl
                                                               have q18 := Tropic.spot_intro q4 q10 5 (Nbar p ^ 500 :) 258007 rfl rfl
                                                               have q21 := Tropic.spot_intro q4 q10 1 (Abar p) 258007 rfl rfl
                                                               have q22 := Tropic.Lin.ofZero _ _ false (Abar p) _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 9 _ 258007 rfl rfl) _ _ q18 _ _ q21
                                                                 (@Tropic.Op.subRow q4 _ _)))
                                                               have q23 := Tropic.spot_intro q4 q10 9 (Tropic.Op.sub q4 (Abar p) (Nbar p ^ 500) :) 258007 rfl rfl
                                                               have q24 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Abar p) (Nbar p ^ 500)) :) (Tropic.Op.eqSub q4 (Abar p) (Nbar p ^ 500 :)) (Track.A_rule p)
                                                               have q32 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q15)
                                                               have q33 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q10 6 _ 258007 rfl rfl) q32
                                                               have q34 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q33 64000) _ (@Tropic.Mag.times q4 q10 q15 _ (@Tropic.Mag.weak q4 q10 q15 q8 _ _ q11 _ _
                                                                 (@Tropic.spot_intro q4 q10 6 _ 258007 rfl rfl) (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q4 q15)) 64000)
                                                               have q37 := Tropic.Lin.ofZero _ _ false (Nbar p) _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 10 _ 258007 rfl rfl) _ _ q12 _ _ q17
                                                                 (@Tropic.Op.subRow q4 _ _)))
                                                               have q38 := Tropic.spot_intro q4 q10 10 (Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128) :) 258007 rfl rfl
                                                               have q39 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128)) :) (@Tropic.Op.eqSub q4 _ _) (@Track.link p G track)
                                                               have q46 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 0))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                 (Nat.pow 258007 2)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 3)))) 500) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 258007 4)) 500)
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 258007 6))) 64000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 2)))) 64000))
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 1)))) (Tropic.Pack.times (Tropic.Pack.plus
                                                                 (Tropic.Pack.spot (Nat.pow 258007 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 4)))) 500))))) 258007 rfl rfl
                                                               have q48 := Tropic.spot_intro q4 q10 7 (Scale.v G) 258007 rfl rfl
                                                               have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q10 0 q5 258007 rfl rfl)
                                                               have q50 := Tropic.spot_intro q4 q10 8 (Tropic.Step.cost q4 (Scale.v G)) 258007 rfl rfl
                                                               have q51 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q15)
                                                               have q52 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q5) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
                                                               have q53 := Tropic.Mag.weak _ _ _ q8 _ _ q48 _ _ q50 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q4 q15)
                                                               have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q50 q51) _ q53
                                                               have q55 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q49) _ q54
                                                               have q56 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 0))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 8))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 258007 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 7))))))) 258007 rfl rfl
                                                               have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q10 0 q5 258007 rfl rfl) _ _ q48 q52 q7 _ q55 q56
                                                               have q59 := fun (q1 : ¬Scale.Mod G (Abar p)) => have q27 := (fun (q20 : (¬Tropic.Cmp q4 q8 (Abar p) (Nbar p ^ 500) :)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                 (Nat.pow 258007 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q18 q20) (Tropic.Pack.spot (Nat.pow 258007 9)) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q23 q24) :);
                                                                 (Tropic.Lin.finish q4 q10 false (Abar p) false (Tropic.Pack.spot (Nat.pow 258007 1)) q21 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.spot (Nat.pow 258007 9)) (Tropic.Pack.spot (Nat.pow 258007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 258007 5)) (Tropic.Pack.spot (Nat.pow 258007 9)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q25) 0 (@Tropic.checked q4 q10 _ 258007 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G)
                                                                 (Abar p) q5 q1) :) :); have q29 := (fun (q19 : Tropic.Good q4 false false (Nbar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z q4
                                                                 (Scale.v G) (Abar p) q5 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 _ _ 499 rfl) q19) :); have q30 := (Tropic.Mag.ofUnit _ _ q15 _
                                                                 (Tropic.Mag.ofPow _ _ _ _ q17 _ _ q18 _ rfl q29) :); have q31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _
                                                                 (@Tropic.spot_intro q4 _ 0 q5 258007 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q16 _ q30) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q18 (Classical.byContradiction q27)
                                                                 (Tropic.Step.cmp_z q4 (Scale.v G) (Abar p) q5 q1) (Tropic.Mag.twoMark q4 q15) :); have q42 := (fun (q36 : (¬Tropic.Cmp q4 q8 (Nbar p) (hnatCast (SAM.Clock.q
                                                                 (meter p G)) ^ 128) :)) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 258007 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q36) (Tropic.Pack.spot
                                                                 (Nat.pow 258007 10)) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q38 q39) :); (Tropic.Lin.finish q4 q10 false (Nbar p) false (Tropic.Pack.spot (Nat.pow 258007 4)) q17
                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 10)) (Tropic.Pack.spot (Nat.pow 258007 3))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 258007 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 3)) (Tropic.Pack.spot (Nat.pow 258007 10))))
                                                                 (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q4 q10 _ 258007 rfl rfl) q29 :) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q12
                                                                 (Classical.byContradiction q42) q29 (Tropic.Mag.twoMark q4 q15) :); have q44 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.times _ _ _ _ q43 500) :);
                                                                 have q45 := (Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q34 _ q44) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                 (Tropic.spot_intro q4 q10 0 q5 258007 rfl rfl) _ _ q21 q1 q7 _ q45 q46 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q57) :)
                                                               exact Classical.byContradiction q59)
                                                            | (set_option backward.isDefEq.respectTransparency false in
                                                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                               let q4 := Tropic.Step.one q3
                                                               let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                                               have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1
                                                                 (Tropic.Step.cmp_z q3 (Scale.v G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                                               exact Classical.byContradiction q7)
                                                            | (set_option backward.isDefEq.respectTransparency false in
                                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                               let q5 := Tropic.Step.one q4
                                                               have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                               let q11 : (Tropic.Basis q4) := { base := 7740125, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Abar p ^ 30) fun h =>
                                                                                                  Abar p)) (Tropic.fork q4 3 (fun h => hnatCast (SAM.Clock.q (meter p G))) (Tropic.fork q4 4 (fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128)
                                                                                                  fun h => Nbar p))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Nbar p ^ 500) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 (hnatCast
                                                                 (SAM.Clock.q (meter p G)))) fun h => Scale.v G)) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 10 (fun h => Tropic.Op.sub q4 (Abar p)
                                                                 (Nbar p ^ 500)) fun h => Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128)))) }
                                                               have q12 := Tropic.spot_intro q4 q11 2 (Abar p) 7740125 rfl rfl
                                                               have q13 := Tropic.spot_intro q4 q11 1 (Abar p ^ 30 :) 7740125 rfl rfl
                                                               let q15 := Tropic.Mag.join q4 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))
                                                               have q17 := Tropic.spot_intro q4 q11 3 (hnatCast (SAM.Clock.q (meter p G))) 7740125 rfl rfl
                                                               let q18 := Tropic.Step.two q4
                                                               have q19 := @Iff.mp _ (¬Tropic.Cmp q4 q18 (hnatCast (SAM.Clock.q (meter p G))) q5) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                                                               have q20 := Tropic.Mag.ofPow _ _ _ _ q17 _ _ (@Tropic.spot_intro q4 q11 4 _ 7740125 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q19)
                                                               have q21 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q20) 15000
                                                               have q22 := Tropic.spot_intro q4 q11 5 (Nbar p) 7740125 rfl rfl
                                                               have q23 := Tropic.spot_intro q4 q11 6 (Nbar p ^ 500 :) 7740125 rfl rfl
                                                               have q26 := Tropic.Lin.ofZero _ _ false (Abar p) _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 10 _ 7740125 rfl rfl) _ _ q23 _ _ q12
                                                                 (@Tropic.Op.subRow q4 _ _)))
                                                               have q27 := Tropic.spot_intro q4 q11 10 (Tropic.Op.sub q4 (Abar p) (Nbar p ^ 500) :) 7740125 rfl rfl
                                                               have q28 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Abar p) (Nbar p ^ 500)) :) (Tropic.Op.eqSub q4 (Abar p) (Nbar p ^ 500 :)) (Track.A_rule p)
                                                               have q36 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q15)
                                                               have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q11 7 _ 7740125 rfl rfl) q36
                                                               have q38 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q37 1920000) _ (@Tropic.Mag.times q4 q11 q15 _ (@Tropic.Mag.weak q4 q11 q15 q18 _ _ q17 _ _
                                                                 (@Tropic.spot_intro q4 q11 7 _ 7740125 rfl rfl) (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q19) (@Tropic.Mag.twoMark q4 q15)) 1920000)
                                                               have q40 := Tropic.Lin.ofZero _ _ false (Nbar p) _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 11 _ 7740125 rfl rfl) _ _
                                                                 (@Tropic.spot_intro q4 q11 4 _ 7740125 rfl rfl) _ _ q22 (@Tropic.Op.subRow q4 _ _)))
                                                               have q42 := Tropic.spot_intro q4 q11 11 (Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128) :) 7740125 rfl rfl
                                                               have q43 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128)) :) (@Tropic.Op.eqSub q4 _ _) (@Track.link p G track)
                                                               have q50 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740125 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740125 0))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740125 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740125 2)) 30)
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740125 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                 (Nat.pow 7740125 3)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740125 4)))) 15000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                 (Nat.pow 7740125 5)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740125 6)))) 30))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 7740125 7))) 1920000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740125 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 7740125 3)))) 1920000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740125 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 7740125 2)))) 30) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740125 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 7740125 5)))) 15000))))) 7740125 rfl rfl
                                                               have q52 := Tropic.spot_intro q4 q11 8 (Scale.v G) 7740125 rfl rfl
                                                               have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 0 q5 7740125 rfl rfl)
                                                               have q54 := Tropic.spot_intro q4 q11 9 (Tropic.Step.cost q4 (Scale.v G)) 7740125 rfl rfl
                                                               have q55 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q15)
                                                               have q56 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q5) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
                                                               have q57 := Tropic.Mag.weak _ _ _ q18 _ _ q52 _ _ q54 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q56) (Tropic.Mag.twoMark q4 q15)
                                                               have q58 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q54 q55) _ q57
                                                               have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q53) _ q58
                                                               have q60 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740125 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740125 0))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740125 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740125 9))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 7740125 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740125 8))))))) 7740125 rfl rfl
                                                               have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 7740125 rfl rfl) _ _ q52 q56 q7 _ q59 q60
                                                               have q63 := fun (q1 : (¬Scale.Mod G (Abar p ^ 30) :)) => have q10 := (fun (q8 : Tropic.Good q4 false false (Abar p)) => Tropic.Step.cmp_z q4 (Scale.v G) (Abar p ^ 30 :) q5 q1
                                                                 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 _ _ 29 rfl) q8) :); have q14 := (Tropic.Mag.ofPow _ _ _ _ q12 _ _ q13 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (Abar p ^ 30 :)) q10 :);
                                                                 have q16 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q5 7740125 rfl rfl))) _
                                                                 (Tropic.Mag.ofUnit _ _ q15 _ q14) :); have q31 := (fun (q25 : (¬Tropic.Cmp q4 q18 (Abar p) (Nbar p ^ 500) :)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                 (Nat.pow 7740125 6)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q23 q25) (Tropic.Pack.spot (Nat.pow 7740125 10)) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q27 q28) :);
                                                                 (Tropic.Lin.finish q4 q11 false (Abar p) false (Tropic.Pack.spot (Nat.pow 7740125 2)) q12 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.spot (Nat.pow 7740125 10)) (Tropic.Pack.spot (Nat.pow 7740125 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740125 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 7740125 6)) (Tropic.Pack.spot (Nat.pow 7740125 10)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q4 q11 _ 7740125 rfl rfl) q10 :) :); have q33 := (fun
                                                                 (q24 : Tropic.Good q4 false false (Nbar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q10 (@Iff.mpr _ _
                                                                 (@Tropic.Step.pow_zero_link q4 _ _ 499 rfl) q24) :); have q34 := (Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.ofPow _ _ _ _ q22 _ _ q23 _ rfl q33) :);
                                                                 have q35 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.times _ _ _ _ q34 30) :); have q46 := (fun (q39 : (¬Tropic.Cmp q4 q18 (Nbar p) (hnatCast (SAM.Clock.q
                                                                 (meter p G)) ^ 128) :)) => have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q4 q11 4 _ 7740125 rfl rfl) q39 :); have q44 := (Tropic.Lin.plus _ _ _ _
                                                                 (Tropic.Pack.spot (Nat.pow 7740125 4)) q41 (Tropic.Pack.spot (Nat.pow 7740125 11)) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q42 q43) :); (Tropic.Lin.finish q4 q11 false
                                                                 (Nbar p) false (Tropic.Pack.spot (Nat.pow 7740125 5)) q22 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740125 11))
                                                                 (Tropic.Pack.spot (Nat.pow 7740125 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740125 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740125 4)) (Tropic.Pack.spot
                                                                 (Nat.pow 7740125 11)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q44) 0 (@Tropic.checked q4 q11 _ 7740125 rfl rfl) q33 :) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _
                                                                 (@Tropic.spot_intro q4 q11 4 _ 7740125 rfl rfl) (Classical.byContradiction q46) q33 (Tropic.Mag.twoMark q4 q15) :); have q48 := (Tropic.Mag.plus _ _ _ _
                                                                 (@Tropic.Mag.times q4 q11 q15 _ (@Tropic.Mag.weak q4 q11 q15 q18 _ _ q12 _ _ q23 (Classical.byContradiction q31) q10 (@Tropic.Mag.twoMark q4 q15)) 30) _
                                                                 (Tropic.Mag.times _ _ _ _ q47 15000) :); have q49 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q16 _ q35) _ (Tropic.Mag.plus _ _ _ _ q38 _ q48) :);
                                                                 have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 7740125 rfl rfl) _ _ q13 q1 q7 _ q49 q50 :);
                                                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q61) :)
                                                               exact Classical.byContradiction q63)
                                                            | (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 := Abar p ^ 30
                                                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                               let q10 := Nbar p ^ 500
                                                               let q11 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
                                                               let q12 : (Tropic.Basis q6) := { base := 7740123, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2) fun h => Tropic.Step.one q6) (Tropic.fork q6 2
                                                                                                  (fun h => Abar p) fun h => hnatCast (SAM.Clock.q (meter p G)))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Nbar p)
                                                                 (Tropic.fork q6 6 (fun h => q10) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (Abar p) q10) fun h => Tropic.Op.sub q6 (Nbar p) q11))) }
                                                               have q13 := Tropic.spot_intro q6 q12 7 (Tropic.Op.sub q6 (Abar p) q10) 7740123 rfl rfl
                                                               have q14 := Tropic.spot_intro q6 q12 2 (Abar p) 7740123 rfl rfl
                                                               have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q6 q12 6 q10 7740123 rfl rfl) _ _ q14 (Tropic.Op.subRow q6 (Abar p) q10)
                                                               have q16 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                               have q17 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q10) (@Track.A_rule p))
                                                               have q21 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 8 _ 7740123 rfl rfl) q11 _
                                                                 (Tropic.spot_intro q6 q12 4 q11 7740123 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 5 _ 7740123 rfl rfl) (@Tropic.Op.subRow q6 _ q11)))
                                                               have q22 := Tropic.spot_intro q6 q12 5 (Nbar p) 7740123 rfl rfl
                                                               have q23 := Tropic.spot_intro q6 q12 8 (Tropic.Op.sub q6 (Nbar p) q11) 7740123 rfl rfl
                                                               have q24 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q11) (@Track.link p G _))
                                                               have q28 := fun (q26 : Tropic.Good q6 true true q11) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _
                                                                 (@Tropic.Step.pow_zero_link q6 _ q11 127 rfl) (@Tropic.Step.sign_zero q6 q11 (@Tropic.Step.pow_even q6 _ q11 64 rfl) q26))
                                                               have q30 := fun (q20 : ¬Tropic.Promo q6 true q11 (Nbar p)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740123 5)))
                                                                 (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q22 q20) (Tropic.Pack.spot (Nat.pow 7740123 8)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q23 q24) :);
                                                                 (Tropic.Lin.finish q6 q12 true q11 true (Tropic.Pack.spot (Nat.pow 7740123 4)) (Tropic.spot_intro q6 q12 4 q11 7740123 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740123 8)) (Tropic.Pack.spot (Nat.pow 7740123 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 7740123 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740123 5))) (Tropic.Pack.spot (Nat.pow 7740123 8))))
                                                                    (Tropic.Lin.plus _ _ _ _ _ q21 _ q25) 0 (@Tropic.checked q6 q12 _ 7740123 rfl rfl) q28 :)
                                                               have q31 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30)
                                                               have q34 := fun (q32 : Tropic.Good q6 false false q11) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _
                                                                 (@Tropic.Step.pow_zero_link q6 _ q11 127 rfl) q32)
                                                               let q35 := Tropic.Step.two q6
                                                               have q37 := fun (q19 : Tropic.Good q6 true true q10) => Tropic.Step.cmp_link _ q35 _ _ q31 q34 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q10 499 rfl)
                                                                 (@Tropic.Step.sign_zero q6 q10 (@Tropic.Step.pow_even q6 _ q10 250 rfl) q19))
                                                               have q39 := fun (q9 : ¬Tropic.Promo q6 true q10 (Abar p)) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740123 2)))
                                                                 (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q9) (Tropic.Pack.spot (Nat.pow 7740123 7)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q13 q17) :);
                                                                 (Tropic.Lin.finish q6 q12 true q10 true (Tropic.Pack.spot (Nat.pow 7740123 6)) (@Tropic.spot_intro q6 _ 6 q10 7740123 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740123 7)) (Tropic.Pack.spot (Nat.pow 7740123 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 7740123 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740123 2))) (Tropic.Pack.spot (Nat.pow 7740123 7))))
                                                                    (Tropic.Lin.plus _ _ _ _ _ q16 _ q18) 0 (@Tropic.checked q6 q12 _ 7740123 rfl rfl) q37 :)
                                                               have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
                                                               have q43 := fun (q41 : Tropic.Good q6 false false q10) => Tropic.Step.cmp_link _ q35 _ _ q31 q34 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q10 499 rfl) q41)
                                                               have q45 := fun (q8 : Tropic.Good q6 false false q2) => Tropic.Step.cmp_link _ q35 _ _ q40 q43 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q2 29 rfl) q8)
                                                               have q46 := Tropic.spot_intro q6 q12 1 (Tropic.Step.one q6) 7740123 rfl rfl
                                                               have q47 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q46)
                                                               have q48 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q6 q12 _ (@Tropic.Mag.ofPow q6 q12 _ _ q14 q2 _ (@Tropic.spot_intro q6 q12 0 q2 7740123 rfl rfl) 30 rfl
                                                                 (@Tropic.Step.cmp_link q6 q35 q10 _ q40 q43)))
                                                               have q49 := Tropic.spot_intro q6 q12 3 (hnatCast (SAM.Clock.q (meter p G))) 7740123 rfl rfl
                                                               have q50 := @Iff.mp _ (¬Tropic.Cmp q6 q35 (hnatCast (SAM.Clock.q (meter p G))) (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                                                               have q51 := Tropic.Mag.ofPow _ _ _ _ q49 _ _ (Tropic.spot_intro q6 q12 4 q11 7740123 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q50)
                                                               have q52 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q51)
                                                               have q53 := Tropic.Mag.plus _ _ _ _ q48 _ (Tropic.Mag.times _ _ _ _ q52 15000)
                                                               have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q47 1919999) _ q53
                                                               have q55 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q6 q12 _ (@Tropic.Mag.ofPow q6 q12 _ _ q22 q10 _ (Tropic.spot_intro q6 q12 6 q10 7740123 rfl rfl) 500 rfl
                                                                 (@Tropic.Step.cmp_link q6 q35 q11 _ q31 q34)))
                                                               have q57 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q6 q12 4 q11 7740123 rfl rfl) _ _ q22 q31 q34 (Tropic.Mag.twoMark q6 (Scale.v G))
                                                               have q58 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q6 q12 6 q10 7740123 rfl rfl) _ _ q14 q40 q43 (Tropic.Mag.twoMark q6 (Scale.v G))
                                                               have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q57 15000) _ (Tropic.Mag.times _ _ _ _ q58 30)
                                                               have q61 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740123 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740123 0))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740123 1)) 1919999) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                 (Tropic.Pack.spot (Nat.pow 7740123 2)) 30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740123 0))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740123 3)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740123 4))))) 15000))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740123 5)) 500) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 7740123 6))))) 30) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740123 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740123 1)))) 1920000))
                                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740123 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740123 4)))) 15000)
                                                                 (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740123 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740123 6)))) 30))))) 7740123 rfl rfl
                                                               have q63 := fun (q1 : ¬¬Scale.Tiny G q2) => have q4 := (fun (q3 : ¬¬Grow (Scale.v G) 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q7 := (@Iff.mp _ (¬Tropic.Cmp q6
                                                                 (Scale.v G) (Tropic.Step.one q6) q2) (@Iff.refl _) (Classical.byContradiction q4) :); have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q55 30) _
                                                                 (@Tropic.Mag.times q6 q12 _ _ (@Tropic.Mag.strong q6 q12 _ q35 _ _ q46 _ _ q49 q50 (@Tropic.Step.cmp_z q6 _ _ q2 q7)) 1920000) :); have q60 := (Tropic.Mag.plus _ _ _ _ q54 _
                                                                 (Tropic.Mag.plus _ _ _ _ q56 _ q59) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q2 7740123 rfl rfl) _ _ q46 q7 q45 _ q60 q61 :);
                                                                 (Tropic.Mag.finish _ _ q62 :)
                                                               exact Classical.byContradiction q63))
  rw [a.store_size,head,a.view_dim m (by unfold m; (suffices q0 : ∀ {x14 : Stage}, ∀ (x15 : Board x14), ∀ (x16 : Hue), ∀ (x17 : x15.n x16 < Stage.full x14 x16), @Eq (Scope x14) (Seat
                                                      (Step.head { s := x15, i := x16, active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, x14⟩, x15⟩, x16⟩, x17⟩ })) (Seat
                                                      (Step.head { s := x15, i := x16, active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, x14⟩, x15⟩, x16⟩, x17⟩ })) from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                       let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q7
                                                       let q18 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q8 q7 s) i
                                                       let q44 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q7
                                                       let q46 := Transfer.Prog.assumeProof ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending s i) q18 hi
                                                       have q54 := fun (q24 : ShelfModel.Stage) => have q52 := (fun (q25 : ShelfModel.Sample → Stage) (q26 : Rep q24 p q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                         (fixed Stage) _ p _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q27 :); have q51 := (fun (q29 : Reidx q24)
                                                         (q30 : (i : ShelfModel.Sample) → Board (q25 (q29.run i))) (q31 : Rep q29.stage s q30) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q25
                                                         (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q26 q29) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q8 _ s _ q30 q34 q31 :); have q49 := (fun
                                                         (q32 : ShelfModel.Sample → Hue) (q33 : Rep q29.stage i q32) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q32 q35 q33 :);
                                                         have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q36 :); have q48 := (fun (q38 : Reidx q29.stage) (q39 : ∀ (i : ShelfModel.Sample), (q30
                                                         (q38.run i)).n (q32 (q38.run i)) < Stage.full (q25 (q29.run (q38.run i))) (q32 (q38.run i))) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i =>
                                                         q25 (q29.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q26 q29) q38) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q8 _ s _
                                                         (fun i => q30 (q38.run i)) q40 (Rep.reidx q31 q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q32 (q38.run i)) q41 (Rep.reidx q33 q38) :);
                                                         have q43 := (@Transfer.Prog.models_assumeProof q38.stage ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2)
                                                         (Scene.Pending s i) q18 hi (fun i => ⟨⟨⟨PUnit.unit, q25 (q29.run (q38.run i))⟩, q30 (q38.run i)⟩, q32 (q38.run i)⟩) q39 q42 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                         Mask ρ.2) _ _ q40 :); have q47 := (@Transfer.Prog.fits q38.stage ({ ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue // ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2 }) (fun ρ =>
                                                         Mask ρ.1.1.1.2) (fun ρ => Step.head { s := ρ.1.1.2, i := ρ.1.2, active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.1.2⟩, ρ.1.2⟩, ρ.2⟩ }) q46 q44 (fun i => ⟨⟨⟨⟨PUnit.unit, q25
                                                         (q29.run (q38.run i))⟩, q30 (q38.run i)⟩, q32 (q38.run i)⟩, q39 i⟩) q43 q45 :); (Transfer.doneBase q38.stage _ q47 :) :); (Transfer.dischargeProof _ _ _ hi _ q37 q48 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29.stage Type Hue) q49 :) :); (Transfer.discharge _ _ _ _ _ q28 q51 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type Stage) q52 :)
                                                       have q56 := Transfer.doneClose _ _ q54
                                                       have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q65 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board
                                                         (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i))
                                                         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q8 _ s _ q5 q11 q6 :); have q63 := (fun
                                                         (q9 : ShelfModel.Sample → Hue) (q10 : Rep q4.stage i q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _
                                                         (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q13 :); have q62 := (fun (q15 : Reidx q4.stage) (q16 : ∀ (i : ShelfModel.Sample), (q5 (q15.run i)).n (q9 (q15.run i)) < Stage.full
                                                         (q2 (q4.run (q15.run i))) (q9 (q15.run i))) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q15.run i)))
                                                         (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q4) q15) :); have q19 := (@Transfer.Prog.models_assumeProof q15.stage
                                                         ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending s i) q18 hi (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
                                                         (q15.run i))⟩, q5 (q15.run i)⟩, q9 (q15.run i)⟩) q16 (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ _ _ q8 q7 s _ _ q17 (@Rep.reidx _ q8 _ s q5 q6 q15))
                                                         (@Rep.reidx _ _ _ i q9 q10 q15)) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (move._proof_2 hi) _ q19 :); have q21 := (@Transfer.Prog.models_push q15.stage
                                                         ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q7 (move hi) (fun i => ⟨PUnit.unit, q2 (q4.run (q15.run i))⟩) (fun i =>
                                                         { s := q5 (q15.run i), i := q9 (q15.run i), active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q15.run i))⟩, q5 (q15.run i)⟩, q9 (q15.run i)⟩, q16 i⟩ }) q17 q20 :);
                                                         have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@front._proof_1 p (move hi)) _ q21 :); have q23 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2)
                                                         (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7) q7 (front (move hi)) (fun i => ⟨PUnit.unit, q2 (q4.run (q15.run i))⟩) (fun i => Seat
                                                         (Step.head { s := q5 (q15.run i), i := q9 (q15.run i), active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q15.run i))⟩, q5 (q15.run i)⟩, q9 (q15.run i)⟩, q16 i⟩ })) q17 q22 :);
                                                         have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q19 :); have q57 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2)
                                                         (fun ρ => Mask ρ.1.2) q44 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7) q7 (front
                                                         (move hi))) (Transfer.Prog.read { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue // ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2 } (fun
                                                         (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue // ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2 }) => Mask ρ.1.1.1.2) (fun
                                                         (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue // ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2 }) =>
                                                         Step.head { s := ρ.1.1.2, i := ρ.1.2, active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.1.2⟩, ρ.1.2⟩, ρ.2⟩ }) q46 q44 q56) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q15.run i))⟩, Seat
                                                         (Step.head { s := q5 (q15.run i), i := q9 (q15.run i), active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q15.run i))⟩, q5 (q15.run i)⟩, q9 (q15.run i)⟩, q16 i⟩ })⟩) (fun i =>
                                                         Step.head { s := q5 (q15.run i), i := q9 (q15.run i), active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q15.run i))⟩, q5 (q15.run i)⟩, q9 (q15.run i)⟩, q16 i⟩ }) q23 q55 :);
                                                         have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 = Seat ρ.2) _ _ q57 :); have q60 := (fun (q59 : ShelfModel.Sample) => q0 _ _ (q16 q59) :); (Transfer.doneBase q15.stage _
                                                         (Transfer.finish _ _ q58 q60) :) :); (Transfer.dischargeProof _ _ _ hi _ q14 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type Hue) q63 :) :);
                                                         have q66 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                         Board ρ.2) _ _ q66 :); (Transfer.discharge _ _ _ _ _ q67 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q68 :)
                                                       exact Transfer.doneClose _ _ q70); clear p a track head_count s i hi m e one; intro p s i hi); rfl),one,
    ← Scale.res_add,Scale.res_le_iff] <;> (first
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := weight m + 1 / Abar p ^ 30
                                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                              let q5 := weight (stageMask (Scene.push s i 1)) - q2
                                              let q6 := max q5 0
                                              let q7 := Tropic.Op.sub q4 q6 (Tropic.Step.zero q4)
                                              let q8 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 q5) fun h => q5) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                                q7) fun h => Tropic.Step.zero q4)) }
                                              have q9 := Tropic.spot_intro q4 q8 0 (Tropic.Op.sub q4 q6 q5) 11 rfl rfl
                                              have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q4 q8 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q6 11 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
                                              have q11 := Tropic.spot_intro q4 q8 4 (Tropic.Step.zero q4) 11 rfl rfl
                                              have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 3 q7 11 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro q4 q8 2 q6 11 rfl rfl) (Tropic.Op.subRow q4 q6 (Tropic.Step.zero q4))
                                              have q13 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                              have q14 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                              have q15 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q11 (Tropic.Step.of_zero _ _ false q14)
                                              have q16 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q13) (Tropic.Pack.spot (Nat.pow 11 4)) q15
                                              have q17 := @Iff.mp _ (Tropic.Good q4 true true q5) (@Tropic.Op.leSub q4 _ q2) e
                                              have q18 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q8 1 q5 11 rfl rfl) q17
                                              let q25 := Tropic.Step.one q4
                                              have q29 := fun (q27 : Tropic.Good q4 false false q25) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q27)
                                              have q43 := fun (q1 : ¬AlmostLE (Scale.v G) (weight (stageMask (Scene.push s i 1))) q2) => have q26 := (fun (q24 : ¬Tropic.Cmp q4 (Scale.v G) q25 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
                                                have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q29 :); have q32 := (fun (q19 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) =>
                                                have q20 := (Tropic.Op.maxComp q4 q5 (Tropic.Step.zero q4) q19 :); have q21 := (Tropic.Lin.ofGood _ _ false q6 true _ _ (Tropic.spot_intro q4 q8 3 q7 11 rfl rfl) q20 :);
                                                have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ false q6 true _ _ q11 rfl) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 11 3))) q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q8 _ q6 _ q12) _ q22 :); (Tropic.Lin.finish q4 q8 false q6 true (Tropic.Pack.spot (Nat.pow 11 2))
                                                (Tropic.spot_intro q4 q8 2 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q23 0
                                                (@Tropic.checked q4 q8 _ 11 rfl rfl) q30 :) :); have q33 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q32) :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 11 1))) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q33) :); have q41 := (fun
                                                (q35 : Tropic.Good q4 true true q7) => have q36 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q4 q5 (Tropic.Step.zero q4)) q35 :); have q37 := (Tropic.Lin.ofGood _ _ false q6 true _ _
                                                (Tropic.spot_intro q4 q8 3 q7 11 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ false q6 true _ _ q11 rfl)
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q8 _ q6 _ q12) _ q38 :); (Tropic.Lin.finish q4 q8 false q6 true
                                                (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q8 2 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 11 3))))) q39 0 (@Tropic.checked q4 q8 _ 11 rfl rfl) q30 :) :);
                                                (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q34) 0
                                                   (@Tropic.checked q4 q8 _ 11 rfl rfl) q41 :)
                                              exact Classical.byContradiction q43)
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := weight (stageMask (Scene.push s i 1))
                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                              let q6 := Tropic.Step.one q5
                                              have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                              have q10 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                              have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              have q12 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2) (Tropic.fork q5 3 (fun h =>
                                                1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) 2 (Tropic.Op.inv q5 2) 19 rfl rfl
                                              have q13 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2) (Tropic.fork q5 3 (fun h =>
                                                1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) 0 q6 19 rfl rfl
                                              have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q10)
                                              have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 19 rfl rfl) _ _ q12 1 1 (@Tropic.Op.scaleMul q5 q6 _ _ 1 1 (@Tropic.Op.divRow q5 q6 _)
                                                (@Tropic.Op.oneRow q5)))
                                              have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q15 2) _ (@Tropic.Lin.rzTimes q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 19 rfl rfl) _ _
                                                (@Tropic.spot_intro q5 _ 3 _ 19 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) 2)
                                              have q17 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
                                              have q18 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2) (Tropic.fork q5 3 (fun h =>
                                                1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) 4 (Tropic.Op.sub q5 q2 (1 / 2)) 19 rfl rfl
                                              have q19 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (1 / 2))) (Tropic.Op.leSub q5 q2 (1 / 2)) (@And.right _ _ (@Track.weight_bd p _))
                                              have q20 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q18 q19) 2
                                              have q27 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2) (Tropic.fork q5 3 (fun h =>
                                                1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) 1 q2 19 rfl rfl
                                              have q29 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2) (Tropic.fork q5 3 (fun h =>
                                                1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) 19 rfl rfl
                                              have q31 := fun (q1 : ¬Scale.Mod G q2) => have q24 := (fun (q22 : Tropic.Good q5 true true q2) => have q23 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _ (@Track.weight_bd p _)) q22 :);
                                                (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q23 :) :); have q26 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q9) _ q20 :); (Tropic.Lin.finish q5
                                                ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2) (Tropic.fork q5 3 (fun h => 1 / 2) fun h =>
                                                Tropic.Op.sub q5 q2 (1 / 2))) }) true q2 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q5 _ 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 1)))) 2) (Tropic.Pack.times
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) 2))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q21) 1
                                                (@Tropic.checked q5 _ _ 19 rfl rfl) q24 :) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ q13 (Classical.byContradiction q26) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1)
                                                (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q27 q1 q8 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
                                              exact Classical.byContradiction q31)
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := Abar p ^ 30
                                              let q3 := weight m + 1 / q2
                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                              let q7 := Tropic.Step.one q6
                                              have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                              let q11 := Tropic.Step.two q6
                                              have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q13 := Tropic.Op.sub q6 (weight m) (1 / 2)
                                              let q14 := Tropic.Op.inv q6 2
                                              let q15 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
                                              let q16 := Nbar p ^ 500
                                              let q17 : (Tropic.Basis q6) := { base := 7740129, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q13)
                                                                                 fun h => 1 / q2)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Op.inv q6 q2) fun h => weight m) (Tropic.fork q6 6 (fun h => 1 / 2) fun h => q14)))
                                                                                 (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Abar p) fun h => q2) (Tropic.fork q6 10 (fun h => hnatCast (SAM.Clock.q (meter p G))) fun h =>
                                                q15)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Nbar p) fun h => q16) (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 (Abar p) q16) fun h => Tropic.Op.sub q6 (Nbar p) q15))) }
                                              have q18 := Tropic.spot_intro q6 q17 3 (1 / q2) 7740129 rfl rfl
                                              have q19 := Tropic.spot_intro q6 q17 4 (Tropic.Op.inv q6 q2) 7740129 rfl rfl
                                              have q20 := Tropic.Op.scaleMul _ _ _ (1 / q2) _ _ (Tropic.Op.divRow q6 q7 q2) (Tropic.Op.oneRow q6)
                                              have q21 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q18 _ _ q19 _ _ q20)
                                              have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 5 _ 7740129 rfl rfl) _ _ q18 q3 _ (@Tropic.spot_intro q6 q17 1 q3 7740129 rfl rfl) rfl)
                                              have q23 := Tropic.spot_intro q6 q17 6 (1 / 2) 7740129 rfl rfl
                                              have q24 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q7 2) (Tropic.Op.oneRow q6)
                                              have q25 := Tropic.Lin.rscale _ _ _ _ q23 _ _ (Tropic.spot_intro q6 q17 7 q14 7740129 rfl rfl) _ _ q24
                                              have q26 := Tropic.spot_intro q6 q17 5 (weight m) 7740129 rfl rfl
                                              have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 2 q13 7740129 rfl rfl) _ _ q23 _ _ q26 (Tropic.Op.subRow q6 (weight m) (1 / 2))
                                              have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q27
                                              have q29 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q28)
                                              have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 0 q7 7740129 rfl rfl)
                                              have q32 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q31) 1920001
                                              have q33 := Tropic.spot_intro q6 q17 8 (Abar p) 7740129 rfl rfl
                                              have q35 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 14 _ 7740129 rfl rfl) q16 _
                                                (Tropic.spot_intro q6 q17 13 q16 7740129 rfl rfl) _ _ q33 (@Tropic.Op.subRow q6 _ q16)))
                                              have q36 := Tropic.spot_intro q6 q17 14 (Tropic.Op.sub q6 (Abar p) q16) 7740129 rfl rfl
                                              have q37 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q16) (@Track.A_rule p))
                                              have q41 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 15 _ 7740129 rfl rfl) q15 _
                                                (Tropic.spot_intro q6 q17 11 q15 7740129 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 12 _ 7740129 rfl rfl) (@Tropic.Op.subRow q6 _ q15)))
                                              have q42 := Tropic.spot_intro q6 q17 12 (Nbar p) 7740129 rfl rfl
                                              have q43 := Tropic.spot_intro q6 q17 15 (Tropic.Op.sub q6 (Nbar p) q15) 7740129 rfl rfl
                                              have q44 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q15) (@Track.link p G _))
                                              have q48 := fun (q46 : Tropic.Good q6 true true q15) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _
                                                (@Tropic.Step.pow_zero_link q6 _ q15 127 rfl) (@Tropic.Step.sign_zero q6 q15 (@Tropic.Step.pow_even q6 _ q15 64 rfl) q46))
                                              have q50 := fun (q40 : ¬Tropic.Promo q6 true q15 (Nbar p)) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 12)))
                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q40) (Tropic.Pack.spot (Nat.pow 7740129 15)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q43 q44) :);
                                                (Tropic.Lin.finish q6 q17 true q15 true (Tropic.Pack.spot (Nat.pow 7740129 11)) (Tropic.spot_intro q6 q17 11 q15 7740129 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 15)) (Tropic.Pack.spot (Nat.pow 7740129 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 12))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 12))) (Tropic.Pack.spot (Nat.pow 7740129 15)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q45) 0
                                                   (@Tropic.checked q6 q17 _ 7740129 rfl rfl) q48 :)
                                              have q51 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50)
                                              have q54 := fun (q52 : Tropic.Good q6 false false q15) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _
                                                (@Tropic.Step.pow_zero_link q6 _ q15 127 rfl) q52)
                                              have q56 := fun (q39 : Tropic.Good q6 true true q16) => Tropic.Step.cmp_link _ q11 _ _ q51 q54 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q16 499 rfl) (@Tropic.Step.sign_zero q6 q16
                                                (@Tropic.Step.pow_even q6 _ q16 250 rfl) q39))
                                              have q58 := fun (q34 : ¬Tropic.Promo q6 true q16 (Abar p)) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 8)))
                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q33 q34) (Tropic.Pack.spot (Nat.pow 7740129 14)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q36 q37) :);
                                                (Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot (Nat.pow 7740129 13)) (Tropic.spot_intro q6 q17 13 q16 7740129 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 14)) (Tropic.Pack.spot (Nat.pow 7740129 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 8))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 8))) (Tropic.Pack.spot (Nat.pow 7740129 14)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) 0 (@Tropic.checked q6 q17 _ 7740129 rfl rfl) q56 :)
                                              have q59 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58)
                                              have q62 := fun (q60 : Tropic.Good q6 false false q16) => Tropic.Step.cmp_link _ q11 _ _ q51 q54 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q16 499 rfl) q60)
                                              have q63 := Tropic.Mag.ofPow _ _ _ _ q33 _ _ (Tropic.spot_intro q6 q17 9 q2 7740129 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q11 _ _ q59 q62)
                                              have q64 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q63)
                                              have q67 := fun (q65 : Tropic.Good q6 false false q2) => Tropic.Step.cmp_link _ q11 _ _ q59 q62 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q2 29 rfl) q65)
                                              have q68 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q17 9 q2 7740129 rfl rfl) _ _ q19 rfl q67
                                              have q69 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q68)
                                              have q70 := Tropic.spot_intro q6 q17 10 (hnatCast (SAM.Clock.q (meter p G))) 7740129 rfl rfl
                                              have q71 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (hnatCast (SAM.Clock.q (meter p G))) q7) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                                              have q72 := Tropic.Mag.ofPow _ _ _ _ q70 _ _ (Tropic.spot_intro q6 q17 11 q15 7740129 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q71)
                                              have q73 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q72)
                                              have q74 := Tropic.Mag.plus _ _ _ _ q69 _ (Tropic.Mag.times _ _ _ _ q73 15000)
                                              have q75 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q32 _ q64) _ q74
                                              have q76 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q6 q17 _ (@Tropic.Mag.ofPow q6 q17 _ _ q42 q16 _ (Tropic.spot_intro q6 q17 13 q16 7740129 rfl rfl) 500 rfl
                                                (@Tropic.Step.cmp_link q6 q11 q15 _ q51 q54)))
                                              have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q76 30) _ (@Tropic.Mag.times q6 q17 _ _ (@Tropic.Mag.strong q6 q17 _ q11 q7 _
                                                (Tropic.spot_intro q6 q17 0 q7 7740129 rfl rfl) _ _ q70 q71 q9) 1920000)
                                              have q78 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q17 13 q16 7740129 rfl rfl) _ _ q33 q59 q62 (Tropic.Mag.twoMark q6 (Scale.v G))
                                              have q89 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                              have q90 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q17 7 q14 7740129 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q7 7740129 rfl rfl) _ _ q89
                                              have q91 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzNeg _ _ _ q90)
                                              have q95 := fun (q88 : ¬Tropic.Cmp q6 q11 q14 q7) => have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 0 q7 7740129 rfl rfl) q88 :);
                                                have q93 := (Tropic.Lin.plus _ _ _ _ _ q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 0))) q92 :);
                                                (Tropic.Lin.finish q6 q17 true q14 true (Tropic.Pack.spot (Nat.pow 7740129 7)) (Tropic.spot_intro q6 q17 7 q14 7740129 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740129 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740129 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 7740129 0)))) q93 1 (@Tropic.checked q6 q17 _ 7740129 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q89) :)
                                              have q98 := fun (q96 : Tropic.Good q6 false false q14) => Tropic.Op.scalePos _ _ _ _ q89 (Tropic.Step.of_zero _ _ true q96)
                                              have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 7 q14 7740129 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q7 7740129 rfl rfl) (Classical.byContradiction q95) q98
                                                (Tropic.Mag.twoMark q6 (Scale.v G))
                                              have q109 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q6 q17 _ (Tropic.Lin.rzNeg _ _ _ q90) _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rzTimes q6 q17 _
                                                (Tropic.Lin.rzNeg _ _ _ q25) 2) _ (@Tropic.Lin.rzTimes q6 q17 _ q27 2)))
                                              have q111 := Tropic.Lin.ofGood _ _ true q13 false _ _ q26 (And.left (@Track.weight_bd p m))
                                              have q112 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 7740129 5)) q111 2
                                              have q122 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 0)))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 0)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 7740129 2)))))) 7740129 rfl rfl
                                              have q124 := fun (q1 : ¬Scale.Mod G q3) => have q84 := (fun (q30 : Tropic.Cmp q6 q11 q3 (Tropic.Op.inv q6 q2)) => have q79 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q6 q17 1 q3 7740129 rfl rfl) _ _ q19 q30 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q80 := (Tropic.Mag.plus _ _ _ _
                                                (Tropic.Mag.times _ _ _ _ q78 30) _ q79 :); have q81 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q11 q15 _
                                                (Tropic.spot_intro q6 q17 11 q15 7740129 rfl rfl) _ _ q42 q51 q54 (@Tropic.Mag.twoMark q6 _)) 15000) _ q80 :); have q82 := (Tropic.Mag.plus _ _ _ _ q75 _
                                                (Tropic.Mag.plus _ _ _ _ q77 _ q81) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q7 7740129 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q17 1 q3 7740129 rfl rfl) q1 q9 _ q82 (@Tropic.checked q6 q17 _ 7740129 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Lin.plus _ _ _ _ _ q29
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 4))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q19 q84) :); have q101 := (fun (q86 : Tropic.Cmp q6 q11 q3 q14) =>
                                                have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q3 7740129 rfl rfl) _ _ (Tropic.spot_intro q6 q17 7 q14 7740129 rfl rfl) q86 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1)
                                                (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q7 7740129 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q17 1 q3 7740129 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q87 _ q99) (@Tropic.checked q6 q17 _ 7740129 rfl rfl) :); (Tropic.Mag.finish _ _ q100 :) :);
                                                have q102 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q17 7 q14 7740129 rfl rfl) q101 :); have q106 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 q13) =>
                                                have q103 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q17 2 q13 7740129 rfl rfl) q10 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 7740129 7))) q102 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 2))) q103 :); (Tropic.Lin.finish q6 q17 false q3 true (Tropic.Pack.spot (Nat.pow 7740129 1))
                                                (@Tropic.spot_intro q6 _ 1 q3 7740129 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                (Nat.pow 7740129 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740129 4)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 5))
                                                (Tropic.Pack.spot (Nat.pow 7740129 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                (Nat.pow 7740129 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740129 7)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 2))
                                                (Tropic.Pack.spot (Nat.pow 7740129 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 4)))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 2))))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q104) 0
                                                (@Tropic.checked q6 q17 _ 7740129 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) :) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q3 7740129 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q17 2 q13 7740129 rfl rfl) (Classical.byContradiction q106) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q117 := (fun
                                                (q114 : Tropic.Good q6 true false q13) => have q115 := (Tropic.Step.sign_zero _ _ q114 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ _) (@And.right _ _ (@Track.weight_bd p m))) :);
                                                (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) q115 :) :); have q119 := (fun (q108 : ¬Tropic.Cmp q6 q11 q13 q7) =>
                                                have q110 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 0 q7 7740129 rfl rfl) q108 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 7740129 0))) q110 _ q112 :); (Tropic.Lin.finish q6 q17 true q13 false (Tropic.Pack.spot (Nat.pow 7740129 2)) (Tropic.spot_intro q6 q17 2 q13 7740129 rfl rfl) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740129 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                (Nat.pow 7740129 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740129 6)) 1) (Tropic.Pack.swap
                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740129 7)) 1)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 2)) (Tropic.Pack.spot
                                                (Nat.pow 7740129 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 5)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 0))) (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 7740129 5)) 2))) (Tropic.Lin.plus _ _ _ _ _ q109 _ q113) 1 (@Tropic.checked q6 q17 _ 7740129 rfl rfl) q117 :) :); have q120 := (Tropic.Step.cmp_link _ _ _ _
                                                (Classical.byContradiction q106) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) :); have q121 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 2 q13 7740129 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q17 0 q7 7740129 rfl rfl) (Classical.byContradiction q119) q120 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q6 q17 0 q7 7740129 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q3 7740129 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q107 _ q121) q122 :); (Tropic.Mag.finish _ _ q123 :)
                                              exact Classical.byContradiction q124)
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := weight m
                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                              let q6 := Tropic.Step.one q5
                                              have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                              have q10 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                              have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              have q12 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2) (Tropic.fork q5 3 (fun h =>
                                                1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) 2 (Tropic.Op.inv q5 2) 19 rfl rfl
                                              have q13 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2) (Tropic.fork q5 3 (fun h =>
                                                1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) 0 q6 19 rfl rfl
                                              have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q10)
                                              have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 19 rfl rfl) _ _ q12 1 1 (@Tropic.Op.scaleMul q5 q6 _ _ 1 1 (@Tropic.Op.divRow q5 q6 _)
                                                (@Tropic.Op.oneRow q5)))
                                              have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q15 2) _ (@Tropic.Lin.rzTimes q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 19 rfl rfl) _ _
                                                (@Tropic.spot_intro q5 _ 3 _ 19 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) 2)
                                              have q17 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
                                              have q18 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2) (Tropic.fork q5 3 (fun h =>
                                                1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) 4 (Tropic.Op.sub q5 q2 (1 / 2)) 19 rfl rfl
                                              have q19 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (1 / 2))) (Tropic.Op.leSub q5 q2 (1 / 2)) (And.right (@Track.weight_bd p m))
                                              have q20 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q18 q19) 2
                                              have q27 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2) (Tropic.fork q5 3 (fun h =>
                                                1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) 1 q2 19 rfl rfl
                                              have q29 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2) (Tropic.fork q5 3 (fun h =>
                                                1 / 2) fun h => Tropic.Op.sub q5 q2 (1 / 2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) 19 rfl rfl
                                              have q31 := fun (q1 : ¬Scale.Mod G q2) => have q24 := (fun (q22 : Tropic.Good q5 true true q2) => have q23 := (Tropic.Step.sign_zero q5 q2 (And.left (@Track.weight_bd p m)) q22 :);
                                                (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q23 :) :); have q26 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q9) _ q20 :); (Tropic.Lin.finish q5
                                                ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Op.inv q5 2) (Tropic.fork q5 3 (fun h => 1 / 2) fun h =>
                                                Tropic.Op.sub q5 q2 (1 / 2))) }) true q2 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q5 _ 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 1)))) 2) (Tropic.Pack.times
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) 2))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q21) 1
                                                (@Tropic.checked q5 _ _ 19 rfl rfl) q24 :) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ q13 (Classical.byContradiction q26) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1)
                                                (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q27 q1 q8 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
                                              exact Classical.byContradiction q31)
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := Abar p ^ 30
                                              let q3 := 1 / q2
                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                              have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                              let q9 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
                                              let q10 := Nbar p ^ 500
                                              let q11 : (Tropic.Basis q6) := { base := 7740129, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => Abar p)
                                                                                 (Tropic.fork q6 3 (fun h => q2) fun h => Tropic.Op.inv q6 q2))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => hnatCast (SAM.Clock.q (meter p G)))
                                                (Tropic.fork q6 6 (fun h => q9) fun h => Nbar p)) (Tropic.fork q6 8 (fun h => q10) (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 (Abar p) q10) fun h => Tropic.Op.sub q6 (Nbar p) q9))) }
                                              have q12 := Tropic.spot_intro q6 q11 0 (Tropic.Step.one q6) 7740129 rfl rfl
                                              have q13 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q12)
                                              have q14 := Tropic.spot_intro q6 q11 2 (Abar p) 7740129 rfl rfl
                                              have q16 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 9 _ 7740129 rfl rfl) q10 _
                                                (Tropic.spot_intro q6 q11 8 q10 7740129 rfl rfl) _ _ q14 (@Tropic.Op.subRow q6 _ q10)))
                                              have q17 := Tropic.spot_intro q6 q11 9 (Tropic.Op.sub q6 (Abar p) q10) 7740129 rfl rfl
                                              have q18 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q10) (@Track.A_rule p))
                                              have q22 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 10 _ 7740129 rfl rfl) q9 _
                                                (Tropic.spot_intro q6 q11 6 q9 7740129 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 7 _ 7740129 rfl rfl) (@Tropic.Op.subRow q6 _ q9)))
                                              have q23 := Tropic.spot_intro q6 q11 7 (Nbar p) 7740129 rfl rfl
                                              have q24 := Tropic.spot_intro q6 q11 10 (Tropic.Op.sub q6 (Nbar p) q9) 7740129 rfl rfl
                                              have q25 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) (@Track.link p G _))
                                              have q29 := fun (q27 : Tropic.Good q6 true true q9) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _
                                                (@Tropic.Step.pow_zero_link q6 _ q9 127 rfl) (@Tropic.Step.sign_zero q6 q9 (@Tropic.Step.pow_even q6 _ q9 64 rfl) q27))
                                              have q31 := fun (q21 : ¬Tropic.Promo q6 true q9 (Nbar p)) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 7)))
                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q23 q21) (Tropic.Pack.spot (Nat.pow 7740129 10)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 q25) :);
                                                (Tropic.Lin.finish q6 q11 true q9 true (Tropic.Pack.spot (Nat.pow 7740129 6)) (Tropic.spot_intro q6 q11 6 q9 7740129 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 10)) (Tropic.Pack.spot (Nat.pow 7740129 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 7))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 7))) (Tropic.Pack.spot (Nat.pow 7740129 10)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q26) 0 (@Tropic.checked q6 q11 _ 7740129 rfl rfl) q29 :)
                                              have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                              have q35 := fun (q33 : Tropic.Good q6 false false q9) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _
                                                (@Tropic.Step.pow_zero_link q6 _ q9 127 rfl) q33)
                                              let q36 := Tropic.Step.two q6
                                              have q38 := fun (q20 : Tropic.Good q6 true true q10) => Tropic.Step.cmp_link _ q36 _ _ q32 q35 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q10 499 rfl) (@Tropic.Step.sign_zero q6 q10
                                                (@Tropic.Step.pow_even q6 _ q10 250 rfl) q20))
                                              have q40 := fun (q15 : ¬Tropic.Promo q6 true q10 (Abar p)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 2)))
                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q15) (Tropic.Pack.spot (Nat.pow 7740129 9)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q17 q18) :);
                                                (Tropic.Lin.finish q6 q11 true q10 true (Tropic.Pack.spot (Nat.pow 7740129 8)) (Tropic.spot_intro q6 q11 8 q10 7740129 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 9)) (Tropic.Pack.spot (Nat.pow 7740129 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 2))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 2))) (Tropic.Pack.spot (Nat.pow 7740129 9)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q19) 0 (@Tropic.checked q6 q11 _ 7740129 rfl rfl) q38 :)
                                              have q41 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
                                              have q44 := fun (q42 : Tropic.Good q6 false false q10) => Tropic.Step.cmp_link _ q36 _ _ q32 q35 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q10 499 rfl) q42)
                                              have q45 := Tropic.Mag.ofPow _ _ _ _ q14 _ _ (Tropic.spot_intro q6 q11 3 q2 7740129 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q36 _ _ q41 q44)
                                              have q46 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q45)
                                              have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q13 1920001) _ q46
                                              have q50 := fun (q48 : Tropic.Good q6 false false q2) => Tropic.Step.cmp_link _ q36 _ _ q41 q44 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q2 29 rfl) q48)
                                              have q51 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q11 3 q2 7740129 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 7740129 rfl rfl) rfl q50
                                              have q52 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q51)
                                              have q53 := Tropic.spot_intro q6 q11 5 (hnatCast (SAM.Clock.q (meter p G))) 7740129 rfl rfl
                                              have q54 := @Iff.mp _ (¬Tropic.Cmp q6 q36 (hnatCast (SAM.Clock.q (meter p G))) (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                                              have q55 := Tropic.Mag.ofPow _ _ _ _ q53 _ _ (Tropic.spot_intro q6 q11 6 q9 7740129 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q54)
                                              have q56 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q55)
                                              have q57 := Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.times _ _ _ _ q56 15000)
                                              have q58 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q6 q11 _ (@Tropic.Mag.ofPow q6 q11 _ _ q23 q10 _ (Tropic.spot_intro q6 q11 8 q10 7740129 rfl rfl) 500 rfl
                                                (@Tropic.Step.cmp_link q6 q36 q9 _ q32 q35)))
                                              have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q58 30) _ (@Tropic.Mag.times q6 q11 _ _ (@Tropic.Mag.strong q6 q11 _ q36 _ _ q12 _ _ q53 q54 q8) 1920000)
                                              have q61 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 q11 q3 _ (Tropic.spot_intro q6 q11 1 q3 7740129 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 7740129 rfl rfl) 1 1
                                                (@Tropic.Op.scaleMul q6 _ _ q3 1 1 (@Tropic.Op.divRow q6 _ q2) (@Tropic.Op.oneRow q6)))
                                              have q71 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 0)))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740129 0)) 1920001) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                (Nat.pow 7740129 2)) 30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 3))
                                                (Tropic.Pack.spot (Nat.pow 7740129 4)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740129 5)) 128) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 7740129 6))))) 15000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                (Nat.pow 7740129 7)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 8))))) 30) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 5)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 7740129 0)))) 1920000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 7740129 6)))) 15000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 8)))) 30)
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7740129 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 1))))))))) 7740129 rfl rfl
                                              have q73 := fun (q1 : ¬Scale.Mod G q3) => have q64 := (Tropic.Step.cmp_z q6 (Scale.v G) q3 (Tropic.Step.one q6) q1 :); have q66 := (fun (q60 : ¬Tropic.Cmp q6 q36 q3 (Tropic.Op.inv q6 q2)) =>
                                                have q62 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q6 q11 4 _ 7740129 rfl rfl) q60 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q61)
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 4))) q62 :); (Tropic.Lin.finish q6 q11 false q3 true (Tropic.Pack.spot (Nat.pow 7740129 1)) (Tropic.spot_intro q6 q11 1 q3 7740129 rfl rfl)
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7740129 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                (Nat.pow 7740129 4)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7740129 4)))) q63 0 (@Tropic.checked q6 q11 _ 7740129 rfl rfl) q64 :) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q6 q11 1 q3 7740129 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 7740129 rfl rfl) (Classical.byContradiction q66) q64 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                have q68 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q11 _ _ (@Tropic.Mag.weak q6 q11 _ q36 q10 _ (Tropic.spot_intro q6 q11 8 q10 7740129 rfl rfl) _ _ q14 q41 q44
                                                (@Tropic.Mag.twoMark q6 _)) 30) _ q67 :); have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q11 _ _ (@Tropic.Mag.weak q6 q11 _ q36 q9 _
                                                (Tropic.spot_intro q6 q11 6 q9 7740129 rfl rfl) _ _ q23 q32 q35 (@Tropic.Mag.twoMark q6 _)) 15000) _ q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q47 _ q57) _
                                                (Tropic.Mag.plus _ _ _ _ q59 _ q69) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q6 q11 1 q3 7740129 rfl rfl) q1 q8 _ q70 q71 :); (Tropic.Mag.finish _ _ q72 :)
                                              exact Classical.byContradiction q73))

/-- Shortfall bound: head has nearly enough length already. -/
theorem short {r} (h : a.Running r) (s : Scene p) (i : Color) (hi : s.Pending i) :
    (a.store (s.push i 1)).dim - ((a.march r s i).image (a.store s)).dim ≤ toll p G := by
  let f := move hi
  have sub : a.head f ≤ a.store s := by
    unfold f
    apply a.view_mono
    (suffices q0 : ∀ {p : Stage} (s : Board p) (i : Hue) (hi : s.n i < Stage.full p i) (i_1 : Slot p), Seat (Step.head { s := s, i := i, active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, p⟩, s⟩, i⟩, hi⟩ }) i_1 → Seat (scene s) i_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q21 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
        have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2)
          (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q7) _ s _ q5 q10 q6 :); have q30 := (fun (q8 : ShelfModel.Sample → Hue) (q9 : Rep q4.stage i q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
          Hue) Color _ i _ q8 q11 q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q12 :); have q29 := (fun (q14 : Reidx q4.stage) (q15 : ∀ (i : ShelfModel.Sample), (q5 (q14.run i)).n (q8
          (q14.run i)) < Stage.full (q2 (q4.run (q14.run i))) (q8 (q14.run i))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage)
          (Rep.reidx (Rep.reidx q3 q4) q14) :); have q17 := (@Transfer.Prog.models_assumeProof q14.stage ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending s i)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
          Board ρ.2) q7) q7 s) i) hi (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q14.run i))⟩, q5 (q14.run i)⟩, q8 (q14.run i)⟩) q15 (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ _ _ _ q7 s _ _ q16
          (@Rep.reidx _ _ _ s q5 q6 q14)) (@Rep.reidx _ _ _ i q8 q9 q14)) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (move._proof_2 hi) _ q17 :); have q19 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
          Step ρ.2) (Steps p) q7 (move hi) (fun i => ⟨PUnit.unit, q2 (q4.run (q14.run i))⟩) (fun i => { s := q5 (q14.run i), i := q8 (q14.run i), active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q14.run i))⟩, q5 (q14.run i)⟩, q8
          (q14.run i)⟩, q15 i⟩ }) q16 q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@front._proof_1 p (move hi)) _ q19 :); have q22 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q21 q7
          (front (move hi)) (fun i => ⟨PUnit.unit, q2 (q4.run (q14.run i))⟩) (fun i => Seat (Step.head { s := q5 (q14.run i), i := q8 (q14.run i), active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q14.run i))⟩, q5 (q14.run i)⟩, q8
          (q14.run i)⟩, q15 i⟩ })) q16 q20 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@stageScope._proof_1 p s) _ (@Transfer.Prog.models_push _ _ _ _ q7 s _ _ q16 (@Rep.reidx _ _ _ s q5 q6 q14)) :);
          have q24 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Scope ρ.1.2) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q21 q7 (front (move hi))) (stageScope s)
          (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q14.run i))⟩, Seat (Step.head { s := q5 (q14.run i), i := q8 (q14.run i), active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q14.run i))⟩, q5 (q14.run i)⟩, q8 (q14.run i)⟩, q15 i⟩ })⟩)
          (fun i => Seat (scene (q5 (q14.run i)))) q22 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ρ.2 i) _ _ q24 :); have q27 := (fun (q26 : ShelfModel.Sample) => q0 _ _ (q15 q26) :);
          (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q25 q27) :) :); (Transfer.dischargeProof _ _ _ hi _ q13 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type Hue) q30 :) :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q33 :);
          (Transfer.discharge _ _ _ _ _ q34 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q35 :)
        exact Transfer.doneClose _ _ q37); clear p a track short r h s i hi f; intro p s i hi); exact fun _ h => ⟨h.1,h.2.1⟩
  have sm := Sub.dim_mono ((a.run r f).image_mono sub)
  have rk : a.loss r f + ((a.run r f).image (a.head f)).dim = (a.head f).dim :=
    Hom.dim_inf_ker_add_image ..
  rw [a.march_eq r _ _ hi]
  refine le_trans ?_ (Running.allowance a h f)
  linarith only [a.head_count s i hi,rk,sm]

end Console
end OAI.NumberTheory.EllipticRank.Geo
