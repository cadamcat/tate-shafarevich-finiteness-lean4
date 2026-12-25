-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Pivot

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Barrier
open scoped Clock
variable {c : Clock G}

/-- Concave scores tolerating perturbations below every inverse power of S. -/
structure Elastic (c : Clock G) (f : V.Flag → G.R) : Prop where
  mid (X Y) : (f X + f Y) / 2 ≤ f (X.mid Y)
  near {X Y : V.Flag} : X.d Y ^ 2 ≺ₐ[G.res c.S] 1 → f X =ₐ[c.d] f Y

/-- Work penalty contraction. -/
def factor (c : Clock G) := 32 * G.res (Mix.rate ^ c.L)

theorem factor_props (c : Clock G) :
    0 < factor c ∧ factor c ≺ 1 ∧
    1 ≼ₐ[c.d] factor c ∧ c.d ≼ₐ[(factor c)⁻¹] 1 := by
  have p : 0 < Mix.rate := by unfold Mix.rate; norm_num
  have l : 1 ≼ Mix.rate := by unfold Mix.rate; (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                have q5 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2000000)
                                                let q6 := Tropic.Step.one q4
                                                have q7 := Tropic.spot_intro q4 ({ base := 16000001, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q6) (Tropic.fork q4 2 (fun h => 1 / 2000000)
                                                  fun h => 1 - 1 / 2000000) }) 0 (Tropic.Op.inv q4 2000000) 16000001 rfl rfl
                                                have q8 := Tropic.spot_intro q4 ({ base := 16000001, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q6) (Tropic.fork q4 2 (fun h => 1 / 2000000)
                                                  fun h => 1 - 1 / 2000000) }) 1 q6 16000001 rfl rfl
                                                have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q5)
                                                have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 16000001 rfl rfl) _ _ q7 1 1 (@Tropic.Op.scaleMul q4 q6 _ _ 1 1 (@Tropic.Op.divRow q4 q6 _)
                                                  (@Tropic.Op.oneRow q4)))
                                                have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q10 2000000) _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 16000001 rfl rfl) _ _
                                                  (@Tropic.spot_intro q4 _ 2 _ 16000001 rfl rfl) q6 _ q8 (@Tropic.Op.subRow q4 q6 _)) 2000000)
                                                have q12 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q11)
                                                have q13 := Tropic.spot_intro q4 ({ base := 16000001, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q6) (Tropic.fork q4 2 (fun h => 1 / 2000000)
                                                  fun h => 1 - 1 / 2000000) }) 3 (1 - 1 / 2000000) 16000001 rfl rfl
                                                have q16 := fun (q1 : @Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ 2 1 (1 - 1 / 2000000))) => have q14 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000001 3)))
                                                  (Tropic.Lin.ofSmall _ _ true q6 true _ _ q13 q1) 2000000 :);
                                                  (Tropic.Lin.finish q4 ({ base := 16000001, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q6) (Tropic.fork q4 2 (fun h => 1 / 2000000) fun h =>
                                                     1 - 1 / 2000000) }) true q6 true (Tropic.Pack.spot (Nat.pow 16000001 1)) (@Tropic.spot_intro _ _ 1 _ 16000001 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000001 0)) 2000000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000001 1)) 1)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000001 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 16000001 0)) 1)))) 2000000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16000001 3)) (Tropic.Pack.spot (Nat.pow 16000001 2)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000001 1)))) 2000000))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000001 3))) 2000000))
                                                     (Tropic.Lin.plus _ _ _ _ _ q12 _ q14) 1999998 (@Tropic.checked q4 _ _ 16000001 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                exact Classical.byContradiction q16)
  have r : Mix.rate < 1 := by unfold Mix.rate; norm_num
  have g : 1 ≼ 1-Mix.rate := by unfold Mix.rate; (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                  let q5 := Tropic.Step.one q4
                                                  have q6 := Tropic.Op.scaleMul _ _ _ (1 / 2000000) _ _ (Tropic.Op.divRow q4 q5 2000000) (Tropic.Op.oneRow q4)
                                                  have q7 := Tropic.spot_intro q4 ({ base := 20000003, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q5) (Tropic.fork q4 2 (fun h => 1 / 2000000)
                                                    (Tropic.fork q4 3 (fun h => 1 - 1 / 2000000) fun h => 1 - (1 - 1 / 2000000))) }) 2 (1 / 2000000) 20000003 rfl rfl
                                                  have q8 := Tropic.spot_intro q4 ({ base := 20000003, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q5) (Tropic.fork q4 2 (fun h => 1 / 2000000)
                                                    (Tropic.fork q4 3 (fun h => 1 - 1 / 2000000) fun h => 1 - (1 - 1 / 2000000))) }) 0 (Tropic.Op.inv q4 2000000) 20000003 rfl rfl
                                                  have q9 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q6) 2000000
                                                  have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 20000003 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 20000003 rfl rfl) 2000000 1
                                                    (@Tropic.Op.scaleInv _ _ 0 1999999 (@Tropic.Op.castRow _ 2000000))) _ q9
                                                  have q11 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 20000003 rfl rfl) _ _ q7 q5 _
                                                    (@Tropic.spot_intro q4 _ 1 q5 20000003 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) 2000000
                                                  have q12 := Tropic.Lin.rzPlus _ _ _ q11 _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 20000003 rfl rfl) _ _
                                                    (@Tropic.spot_intro q4 _ 3 _ 20000003 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 1 q5 20000003 rfl rfl) (@Tropic.Op.subRow q4 q5 _)) 2000000)
                                                  have q13 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q12)
                                                  have q14 := Tropic.spot_intro q4 ({ base := 20000003, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q5) (Tropic.fork q4 2 (fun h => 1 / 2000000)
                                                    (Tropic.fork q4 3 (fun h => 1 - 1 / 2000000) fun h => 1 - (1 - 1 / 2000000))) }) 4 (1 - (1 - 1 / 2000000)) 20000003 rfl rfl
                                                  have q17 := fun (q1 : @Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ 2 1 (1 - (1 - 1 / 2000000)))) => have q15 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 20000003 4)))
                                                    (Tropic.Lin.ofSmall _ _ true q5 true _ _ q14 q1) 2000000 :);
                                                    (Tropic.Lin.finish q4 ({ base := 20000003, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q5) (Tropic.fork q4 2 (fun h => 1 / 2000000)
                                                       (Tropic.fork q4 3 (fun h => 1 - 1 / 2000000) fun h => 1 - (1 - 1 / 2000000))) }) true q5 true (Tropic.Pack.spot (Nat.pow 20000003 1)) (@Tropic.spot_intro _ _ 1 _ 20000003 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 20000003 0)) 2000000) (Tropic.Pack.swap (Tropic.Pack.times
                                                       (Tropic.Pack.spot (Nat.pow 20000003 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 20000003 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                       (Tropic.Pack.spot (Nat.pow 20000003 0)) 1))) 2000000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 20000003 3))
                                                       (Tropic.Pack.spot (Nat.pow 20000003 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 20000003 1))))) 2000000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 20000003 4)) (Tropic.Pack.spot (Nat.pow 20000003 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 20000003 1)))) 2000000))) (Tropic.Pack.times (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 20000003 4))) 2000000)) (Tropic.Lin.plus _ _ _ _ _ q13 _ q15) 0 (@Tropic.checked q4 _ _ 20000003 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                  exact Classical.byContradiction q17)
  have g1 := decay_mod c p l r g (n:=c.L) (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                               have q5 := Tropic.spot_intro q4 ({ base := 3, env := fun h => hnatCast c.L }) 0 (hnatCast c.L) 3 rfl rfl
                                               let q6 := Tropic.Step.two q4
                                               have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q6 (hnatCast c.L) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                               have q8 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => hnatCast c.L }) q6
                                               have q10 := fun (q1 : @Not (@Grow (Hy ℝ) _ _ 2 (hnatCast c.L) (hnatCast c.L))) => have q9 := (Tropic.Mag.forceOut _ _ _ q6 _ _ q5 _ _ q5 q1 (Tropic.Step.cmp_z _ _ _ _ q7) _ q8
                                                 (@Tropic.checked q4 _ _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q9 :)
                                               exact Classical.byContradiction q10))
  have g2 := decay_gap c p l r g
  unfold factor
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
   let q3 := Scale.res G (Mix.rate ^ c.L)
   let q4 := 32 * q3
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 := q4⁻¹
   have q8 := @Scale.instIsStrictOrderedRingR G
   let q9 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q8 }
   let q10 := Scale.res G (hnatCast (Clock.q c))
   let q11 := Tropic.Step.one q9
   have q13 := Tropic.Op.scaleMul q9 32 q3 q4 1 32 rfl (Tropic.Op.castRow q9 32)
   let q14 := q3⁻¹
   let q15 := Tropic.Step.cost q9 q14
   let q16 := Tropic.Step.cost q9 q10
   let q17 : (Tropic.Basis q9) := { base := 67, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q4) (Tropic.fork q9 2 (fun h => q6) fun h => Tropic.Step.cost q9 q6)) (Tropic.fork q9 5 (Tropic.fork q9 4
     (fun h => q3) fun h => q14) (Tropic.fork q9 6 (fun h => q11) (Tropic.fork q9 7 (fun h => q10) fun h => q16))) }
   have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q17 1 q4 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 4 q3 67 rfl rfl) _ _ q13
   have q20 := Tropic.Lin.ofZero q9 q17 true q3 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 4)) 32))) q18
   have q23 := fun (q12 : ¬Tropic.Promo q9 true q3 q4) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q4 67 rfl rfl) q12 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 1))) q19 :); (Tropic.Lin.finish q9 q17 true q3 true (Tropic.Pack.spot (Nat.pow 67 4)) (@Tropic.spot_intro q9 _ 4 q3 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 1)) 1)
                                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 4)) 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 1)))) q21 31 (@Tropic.checked q9 q17 _ 67 rfl rfl) (@Iff.mp _ _
     (@Tropic.Op.ltNot q9 _ q3) (@And.left _ _ g1)) :)
   have q24 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q23)
   have q25 := @Iff.mpr (0 < q4) (¬Tropic.Good q9 true true q4) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q4) q24
   let q27 := Tropic.Step.two q9
   have q32 := fun (q28 : Tropic.Good q9 false false q3) => have q29 := (Iff.mpr (Tropic.Step.inv_good q9 q3 q14 rfl false false) q28 :); have q30 := (Iff.mp (Tropic.Step.inv_good q9 q3 q14 rfl true true)
     (Tropic.Step.of_zero q9 q14 true q29) :); (@Iff.mp (0 < q3) (¬Tropic.Good q9 true true q3) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q3) (@And.left _ _ g1) q30 :)
   have q33 := @Iff.mp _ (¬Tropic.Cmp q9 q27 q11 q3) (@Iff.refl _) (@And.left _ _ g2)
   have q39 := Tropic.checked q9 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 67 4)) 32)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 4))) 32)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 1))) 1))) 67 rfl rfl
   have q41 := fun (q35 : ¬Tropic.Cmp q9 q27 q4 q3) => have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q17 4 q3 67 rfl rfl) q35 :); have q37 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 4))) q36 32 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q17 _ q4 _ (@Tropic.Lin.rzNeg q9 q17 _ q18)) _ q37 :);
     (Tropic.Lin.finish q9 q17 true q4 true (Tropic.Pack.spot (Nat.pow 67 1)) (Tropic.spot_intro q9 q17 1 q4 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 1)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 4)) 32)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 4))) 32)) q38 0 q39 q24 :)
   have q42 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23)
   have q43 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q4 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 4 q3 67 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_link _ q27 _ _ q42 q32) (Tropic.Mag.rootMark q9 q27)
   have q44 := Tropic.checked q9 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 1)))))) 67 rfl rfl
   have q46 := fun (q26 : Tropic.Cmp q9 q27 q11 q4) => have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 6 q11 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q4 67 rfl rfl) q26 (Tropic.Step.cmp_z _ _ _ _ q33)
     (Tropic.Mag.rootMark q9 q27) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 4 q3 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 6 q11 67 rfl rfl) q33 q32 _ (Tropic.Mag.plus _ _ _ _ q34 _ q43) q44 :);
     (Tropic.Mag.finish _ _ q45 :)
   have q47 := @Iff.mpr _ (¬Tropic.Cmp q9 q27 q11 q4) (Iff.refl (¬Grow 2 1 q4)) q46
   have q49 := Tropic.Mag.weak q9 q17 q10 q10 q11 (Tropic.Pack.spot (Nat.pow 67 6)) (Tropic.spot_intro q9 q17 6 q11 67 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 67 4)) (Tropic.spot_intro q9 q17 4 q3 67 rfl rfl) (And.right (@And.right _ _ g1))
     (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.rootMark q9 q10)
   have q50 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q9 q17 4 q3 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q4 67 rfl rfl) q42 q32 (Tropic.Mag.twoMark q9 q10)
   have q52 := fun (q48 : ¬Tropic.Cmp q9 q10 q11 q4) => have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q4 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 6 q11 67 rfl rfl) q48 (Tropic.Step.cmp_link _ q27 _ _ q42 q32) _
     (Tropic.Mag.plus _ _ _ _ q49 _ q50) (@Tropic.checked q9 q17 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :)
   have q57 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q17 6 q11 67 rfl rfl)
   have q58 := Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q57)
   have q61 := fun (q59 : Tropic.Good q9 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q59)
   have q66 := fun (q56 : Tropic.Cmp q9 q27 q16 q11) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 8 q16 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 6 q11 67 rfl rfl) q56 q61 (Tropic.Mag.rootMark q9 q27) :);
     have q63 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q17 8 q16 67 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q58 _ q62) (@Tropic.checked q9 q17 _ 67 rfl rfl) :); have q64 := (Tropic.Mag.weak q9 q17 q27 q10 q11 (Tropic.Pack.spot
     (Nat.pow 67 6)) (Tropic.spot_intro q9 q17 6 q11 67 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 67 4)) (Tropic.spot_intro q9 q17 4 q3 67 rfl rfl) (And.right (@And.right _ _ g1)) (Tropic.Step.cmp_z _ _ _ _ q33) q63 :);
     have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 4 q3 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 6 q11 67 rfl rfl) q33 q32 _ q64 (@Tropic.checked q9 q17 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :)
   have q67 := Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.cost_ub _ _ q66) q61
   have q68 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q17 1 q4 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q6 67 rfl rfl) rfl (Tropic.Step.cmp_link _ q27 _ _ q42 q32)
   have q69 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q17 3 _ 67 rfl rfl) (Tropic.Mag.rootMark q9 q6)
   have q72 := fun (q70 : Tropic.Good q9 false false q6) => Tropic.Step.cmp_link _ q27 _ _ q42 q32 (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q4 q6 rfl _ _) q70)
   have q73 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q9 q17 2 q6 67 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 3 _ 67 rfl rfl) (Tropic.Step.cost_lb q9 q6) q72 (Tropic.Mag.twoMark q9 q6)
   have q74 := Tropic.Mag.ofUnit _ _ q6 _ q68
   have q75 := Tropic.Mag.plus _ _ _ _ q69 _ q73
   have q76 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q17 4 q3 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 5 q14 67 rfl rfl) rfl q32
   have q77 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q76)
   have q79 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q57)
   have q80 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q9 q17 8 q16 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 7 q10 67 rfl rfl) (Tropic.Step.cost_ub _ _ q66) q61 (Tropic.Mag.twoMark q9 q6)
   have q83 := fun (q81 : Tropic.Good q9 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q81)
   have q90 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q9 q17 7 q10 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 8 q16 67 rfl rfl) (Tropic.Step.cost_lb q9 q10) q67 (Tropic.Mag.twoMark q9 q6)
   have q91 := Tropic.Mag.ofUnit _ _ q6 _ q57
   have q96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q4 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 4 q3 67 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_link _ q27 _ _ q42 q32) (Tropic.Mag.twoMark q9 q6)
   have q102 := fun (q1 : ¬(0 < q4 ∧ Much 2 q4 1 ∧ Grow (Clock.d c) 1 q4 ∧ Grow q6 (Clock.d c) 1)) => have q55 := (fun (q7 : Tropic.Cmp q9 q6 q10 q11) => have q53 := (@And.intro (Grow (Clock.d c) 1 q4) (Grow q6 (Clock.d c) 1)
     (Classical.byContradiction q52) q7 :); have q54 := (And.intro q25 (@And.intro (Much 2 q4 1) _ q47 q53) :); (q1 q54 :) :); have q94 := (fun (q78 : Tropic.Cmp q9 q27 q15 q11) => have q84 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 0 q15 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 6 q11 67 rfl rfl) q78 q83 (Tropic.Mag.twoMark q9 q6) :); have q85 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q15 67 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q79 _ q84) (@Tropic.checked q9 q17 _ 67 rfl rfl) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 7 q10 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 6 q11 67 rfl rfl)
     (@And.right _ _ g2) q67 q85 :); have q87 := (Tropic.Mag.plus _ _ _ _ q79 _ (Tropic.Mag.plus _ _ _ _ q80 _ q86) :); have q88 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q17 8 q16 67 rfl rfl) _ q87
     (@Tropic.checked q9 q17 _ 67 rfl rfl) :); have q89 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q9 q17 8 q16 67 rfl rfl) q88 :); have q92 := (Tropic.Mag.plus _ _ _ _ q89 _ q90 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 6 q11 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 7 q10 67 rfl rfl) q55 (Tropic.Step.cmp_z _ _ _ _ q33) _ (Tropic.Mag.plus _ _ _ _ q91 _ q92) (@Tropic.checked q9 q17 _ 67 rfl rfl) :);
     (Tropic.Mag.finish _ _ q93 :) :); have q95 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q9 q17 0 q15 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 5 q14 67 rfl rfl) (Tropic.Step.cost_ub _ _ q94) q83 (Tropic.Mag.twoMark q9 q6) :);
     have q97 := (Tropic.Mag.plus _ _ _ _ q77 _ (Tropic.Mag.plus _ _ _ _ q95 _ q96) :); have q98 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q75) _ q97 :); have q99 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q9 q17 0 q15 67 rfl rfl) _ q98 (@Tropic.checked q9 q17 _ 67 rfl rfl) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 7 q10 67 rfl rfl) _ _ (Tropic.spot_intro q9 q17 6 q11 67 rfl rfl)
     (@And.right _ _ g2) q67 q99 :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 67 rfl rfl) q55 (Tropic.Step.cmp_z _ _ _ _ q33) _ q100
     (@Tropic.checked q9 q17 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :)
   exact Classical.byContradiction q102)

variable {I J A : NSA.Obj.{0}}
variable [Testable I] [Testable J] [Testable A] [Nonempty I] [Nonempty J] [Nonempty A]

omit [Testable J] [Nonempty J] in
theorem Mix.free {n : ℕˢ} {p : Driver n I J} {j₀ : J}
    {F : I → V.Flag} {Y : ℕˢ → Deck n J → I → V.Flag}
    (m : Mix c j₀ p F Y) (e : n = c.L) (lF : Legal F)
    (f : I → V.Flag → G.R) (lf : Legal f) (h : ∀ i, Elastic c (f i))
    (x : Deck n J)
    (inv : ∀ t, t < n → ∀ i,
      f (p t (Deck.cap j₀ x t) (Deck.get j₀ x t) i) = f i) :
    ravg (fun i => f i (F i)) ≤ₐ[c.d] ravg (fun i => f i (Y n x i)) := by
  have ly : Legal Y := m.lic
  have w := cost m (by rw [e]; (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q3 : (Hy ℝ) := hnatCast c.L
                                let q4 : (Hy ℝ) := hnatCast (Clock.t c)
                                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                let q8 := Tropic.Step.two q7
                                let q9 : (Hy ℝ) := hnatCast c.g
                                let q10 := q3 * q9
                                let q11 := Tropic.Step.one q7
                                let q12 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q4) (Tropic.fork q7 1 (fun h => q3) fun h => q11)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h =>
                                  q10) fun h => Tropic.Op.sub q7 q4 q10)) }
                                have q13 := Tropic.spot_intro q7 q12 5 (Tropic.Op.sub q7 q4 q10) 11 rfl rfl
                                have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q7 q12 4 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 0 q4 11 rfl rfl) (Tropic.Op.subRow q7 q4 q10)
                                have q15 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                have q17 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q4 q10) (@Clock.t_trigger G c))
                                have q20 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q3 q11) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                have q21 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q11) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                have q22 := Tropic.Step.prod_sign q7 q3 q9 q10 rfl false false (trop_hnatCast c.L) (trop_hnatCast c.g)
                                have q24 := fun (q19 : Tropic.Good q7 true true q10) => Tropic.Step.prod_nz q7 q3 q9 q10 rfl (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Step.sign_zero _ _ q22 q19)
                                have q26 := fun (q5 : ¬Tropic.Cmp q7 q8 q10 q4) => have q16 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q12 0 q4 11 rfl rfl) q5 :); have q18 := (Tropic.Lin.plus q7 q12 true q10
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q16 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q13 q17) :);
                                  (Tropic.Lin.finish q7 q12 true q10 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q7 _ 4 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot
                                     (Nat.pow 11 5)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q18) 0 (@Tropic.checked q7 q12 _ 11 rfl rfl) q24 :)
                                have q27 := Tropic.Step.prod_nz q7 q3 q9 q10 rfl (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Step.cmp_z _ _ _ _ q21)
                                have q28 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q27
                                have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q12 2 q11 11 rfl rfl)
                                have q30 := Tropic.Mag.ofUnit _ _ q8 _ (@Tropic.Mag.negUnit q7 q12 _ (@Tropic.Mag.ofMul q7 q12 q3 _ (@Tropic.spot_intro q7 q12 1 q3 11 rfl rfl) q9 _ (@Tropic.spot_intro q7 q12 3 q9 11 rfl rfl) q10 _
                                  (Tropic.spot_intro q7 q12 4 q10 11 rfl rfl) rfl q27))
                                have q31 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q29) _ q30
                                have q34 := fun (q32 : Tropic.Good q7 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q32)
                                have q35 := Tropic.Mag.strong q7 q12 q8 q8 q11 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q7 q12 2 q11 11 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 11 3))
                                  (Tropic.spot_intro q7 q12 3 q9 11 rfl rfl) q21 q34
                                have q36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 4 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 0 q4 11 rfl rfl) (Classical.byContradiction q26) q27 (Tropic.Mag.rootMark q7 q8)
                                have q37 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36)
                                have q38 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 11 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                                have q40 := fun (q1 : ¬Grow 2 q3 q4) => have q39 := (Tropic.Mag.forceOut _ _ _ q8 _ _ (Tropic.spot_intro q7 q12 0 q4 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q3 11 rfl rfl) q1 q28 _ q37 q38 :);
                                  (Tropic.Mag.finish _ _ q39 :)
                                exact Classical.byContradiction q40))
    (fun i X => -f i X) (by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_neg J_1) (Plot.app (Plot.app (lf J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
      (plot_id J_1)))) ‹Plot x_1›))
    (fun i X Z => by linarith only [(h i).mid X Z])
    x (fun _ l _ => by funext; rw [inv _ l])
  have r : ravg (fun i => f i (Y 0 x i)) =ₐ[c.d] ravg (fun i => f i (F i)) := by
    (suffices q0 : ∀ (i : NSA.Obj.El I), AlmostEq (Clock.d c) (f i (Y 0 x i)) (f i (F i)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q1 :); have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Deck n J)) x q1 :);
          (Plot.app (Plot.app (lf q1) q3) (Plot.app (Plot.app (Plot.app (ly q1) q4) q5) q3) :)
        have q8 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i (Y 0 x i)) q7
        have q9 := @instHFiniteOfTestable _ qi1
        let q10 := HDist.measure (HDist.unif I)
        have q11 := @HMeasure.slim_of_testable _ q10 qi1
        have q12 := @instModMassMeasure I G (HDist.unif I)
        have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q10) (fun i => f i (Y 0 x i)) q8
        have q18 := fun (q14 : Probe) (q15 : NSA.Obj.El q14.obj → NSA.Obj.El I) (q16 : Plot q15) => Plot.app (Plot.app (lf q14) q16) (Plot.app (lF q14) q16)
        have q19 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i (F i)) q18
        have q20 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q10) (fun i => f i (F i)) q19
        have q21 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
        have q22 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q12 _ (@instSupportSupp I q10)
        have q23 := @Scale.instIsStrictOrderedRingR G
        have q24 := @instDisplayRElRexpectOfNat _ G _ q11
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay ravg false (Clock.d c)) _ _ _ _ q13 q20 q21 q0)); intro i; exact (h i).near (m.sharp x i e)
  have a t :
      ravg (fun i => -f i (Y t x i)) = -ravg (fun i => f i (Y t x i)) := by
    (suffices q0 : ∀ (i : NSA.Obj.El I), -f i (Y t x i) = -f i (Y t x i) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q1 :); have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Deck n J)) x q1 :);
          have q6 := (Plot.app (Plot.app (lf q1) q3) (Plot.app (Plot.app (Plot.app (ly q1) q4) q5) q3) :); (Plot.app (@Scale.legal_neg G q1) q6 :)
        have q8 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => -f i (Y t x i)) q7
        have q9 := @instHFiniteOfTestable _ qi1
        let q10 := HDist.measure (HDist.unif I)
        have q11 := @HMeasure.slim_of_testable _ q10 qi1
        have q12 := @instModMassMeasure I G (HDist.unif I)
        have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q10) (fun i => -f i (Y t x i)) q8
        have q20 := fun (q14 : Probe) (q15 : NSA.Obj.El q14.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q14 :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (Deck n J)) x q14 :); have q19 := (Plot.app (Plot.app (Plot.app (ly q14) q17) q18) q16 :); (Plot.app (Plot.app (lf q14) q16) q19 :)
        have q21 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i (Y t x i)) q20
        have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q10) (fun i => f i (Y t x i)) q21
        have q23 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q12 _ (@instSupportSupp I q10)
        have q24 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q13 (Sums.neg _ q22) True.intro q0)); intro; rfl
  rw [a,a] at w; (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2
                  have q2 := @instHFiniteOfTestable _ qi1
                  let q3 := ravg fun i => f i (Y n x i)
                  have q5 := @Scale.instIsStrictOrderedRingR G
                  let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                  let q7 := (ravg fun i => f i (F i)) - q3
                  let q8 := max q7 0
                  let q9 := Tropic.Step.zero q6
                  let q10 := Tropic.Op.sub q6 q8 q9
                  let q11 := ravg fun i => f i (Y 0 x i)
                  let q12 := q11 - ravg fun i => f i (F i)
                  let q13 := Tropic.Step.one q6
                  let q14 := Tropic.Op.sub q6 q8 q7
                  let q15 := -q3
                  let q16 := Tropic.Op.sub q6 q15 (-q11)
                  let q17 : (Tropic.Basis q6) := { base := 27, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q13) fun h => q8)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4
                                                     (fun h => q7) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => ravg fun i => f i (F i)) (Tropic.fork q6 7 (fun h => q14) fun h => q9)) (Tropic.fork q6 10 (Tropic.fork q6 9
                    (fun h => q11) fun h => q15) (Tropic.fork q6 11 (fun h => -q11) fun h => q16))) }
                  have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 7 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q8 27 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
                  have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 3 q10 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 8 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q8 27 rfl rfl) (Tropic.Op.subRow q6 q8 q9)
                  have q20 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q19)
                  have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q7 _ (@Tropic.spot_intro q6 _ 4 q7 27 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 5 q3 27 rfl rfl) _ _
                    (@Tropic.spot_intro q6 _ 6 _ 27 rfl rfl) (@Tropic.Op.subRow q6 _ q3))) _ q20
                  have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 10 q15 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q3 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 8 q9 27 rfl rfl) (Tropic.Op.negRow q6 q3)
                  have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q12 _ (@Tropic.spot_intro q6 q17 0 q12 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 6 _ 27 rfl rfl) q11 _
                    (@Tropic.spot_intro q6 q17 9 q11 27 rfl rfl) (@Tropic.Op.subRow q6 q11 _))) _ q22
                  have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 12 q16 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 11 (-q11) 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 10 q15 27 rfl rfl) (Tropic.Op.subRow q6 q15 (-q11))
                  have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 11 _ 27 rfl rfl) q11 _ (@Tropic.spot_intro q6 q17 9 q11 27 rfl rfl) q9 _
                    (Tropic.spot_intro q6 q17 8 q9 27 rfl rfl) (@Tropic.Op.negRow q6 q11))) _ q24
                  have q26 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                  have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q9)
                  have q28 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q17 8 q9 27 rfl rfl) q27
                  have q29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q26) (Tropic.Pack.spot (Nat.pow 27 8)) q28
                  let q32 := Tropic.Step.two q6
                  let q34 := Scale.res G (hnatCast (Clock.q c))
                  have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q34 q13 q12) (@Iff.refl _) r
                  have q38 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q17 8 q9 27 rfl rfl) rfl
                  have q42 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))) 27 rfl rfl
                  have q50 := @Iff.mp _ (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 q15 (-q11)) w
                  have q51 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q17 12 q16 27 rfl rfl) q50
                  have q64 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
                  have q66 := fun (q1 : ¬AlmostLE (Clock.d c) (ravg fun i => f i (F i)) q3) => have q35 := (fun (q33 : ¬Tropic.Cmp q6 q34 q13 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q44 := (fun (q31 : ¬Tropic.Cmp q6 q32 q8 q10) => have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                    (Tropic.spot_intro q6 q17 3 q10 27 rfl rfl) q31 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q38 (Tropic.Pack.spot (Nat.pow 27 3)) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _
                    (@Tropic.Lin.ofZero q6 q17 _ q8 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q40 :); (Tropic.Lin.finish q6 q17 false q8 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q6 q17 2 q8 27 rfl rfl) (Tropic.Pack.plus
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) q41 0 q42 q37 :) :); have q46 := (fun (q30 : ¬Tropic.Good q6 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q37
                    (Tropic.Op.maxComp q6 q7 q9 q30) :); have q47 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q46) :); have q48 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q17 7 q14 27 rfl rfl) q47 :);
                    have q57 := (fun (q54 : Tropic.Good q6 true true q10) => have q55 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q6 q7 q9) q54 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q37 q55 :) :);
                    have q59 := (fun (q4 : ¬Tropic.Promo q6 false q10 q12) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q12 27 rfl rfl) q4 :); have q52 := (Tropic.Lin.plus q6 q17 true q10 (Tropic.Pack.spot
                    (Nat.pow 27 0)) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q48 _ q52 :);
                    (Tropic.Lin.finish q6 q17 true q10 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro q6 _ 3 q10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
                    (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                    (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))))) (Tropic.Pack.spot (Nat.pow 27 8)))
                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q53) 0
                    (@Tropic.checked q6 q17 _ 27 rfl rfl) q57 :) :); have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q37 :);
                    have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q13 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q8 27 rfl rfl) (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q36)
                    (Tropic.Mag.rootMark q6 q34) :); have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.plus q6 q17 q34 _ (@Tropic.Mag.weak q6 q17 q34 q32 q8 _ (Tropic.spot_intro q6 q17 2 q8 27 rfl rfl) q10 _
                    (Tropic.spot_intro q6 q17 3 q10 27 rfl rfl) (Classical.byContradiction q44) q37 (@Tropic.Mag.twoMark q6 q34)) _ (@Tropic.Mag.weak q6 q17 q34 q32 q10 _ (Tropic.spot_intro q6 q17 3 q10 27 rfl rfl) q12 _
                    (Tropic.spot_intro q6 q17 0 q12 27 rfl rfl) q60 q61 (@Tropic.Mag.twoMark q6 q34))) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q12 27 rfl rfl) _ _
                    (Tropic.spot_intro q6 q17 1 q13 27 rfl rfl) q36 (Tropic.Step.cmp_link _ q32 _ _ q60 q61) _ q63 q64 :); (Tropic.Mag.finish _ _ q65 :)
                  exact Classical.byContradiction q66)

local notation "Q" => ((2 : ℕˢ)^c.L)

set_option maxHeartbeats 4000000 in
/-- Suppose every child has at most negligible mean mismatch cost P when
tested diagonally on its walk.
Then varying the flag across the walk rewards only a discounted
mismatch penalty, paid against distance to any fixed baseline. -/
theorem transfer
    [c.Fast] [Testable (Trail Q J)] [Testable (SplitDeck c.L J A)]
    (p : Net I J) (ex : Expands c.d V p) (vol : V.dim ≼ₐ[c.d] 1)
    (F : Seed Q I J A → V.Flag) (lF : Legal F) (v : ∀ z, (F z).Within 0 1)
    (S : V.Flag → G.R) (lS : Legal S) (hS : Elastic c S)
    (E P : I → V.Flag → G.R) (lE : Legal E) (lP : Legal P)
    (hP : ∀ i, Elastic c (fun X => -P i X))
    (diag : ∀ s : HFin Q,
      ravg (fun z => P (vertex p (hval s) z) (F z)) ≤ₐ[c.d] 0)
    (weak : ∀ i (X Y : V.Flag), E i X ≤ 8 * X.d Y ^ 2 + 8 * P i Y)
    (b K : G.R) (kn : 0 ≤ K) (km : K ≼ₐ[c.d] 1)
    (bound : ∀ X : V.Flag, X.Within 0 1 →
      (∀ g, (∀ z, Holds g (F z)) → Holds g X) →
      S X ≤ₐ[c.d] b + K * ravg (fun i => E i X))
    (o : V.Flag) :
    ravg (fun z => S (F z)) ≤ₐ[c.d] b + (factor c * K) * ravg (fun z => o.d (F z)^2) := by
  let s : Ticket Q J A := Classical.ofNonempty
  obtain ⟨Y,m⟩ := Mix.run c (by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q3 : (Hy ℝ) := hnatCast c.L
                                 let q4 : (Hy ℝ) := hnatCast (Clock.t c)
                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                 let q8 := Tropic.Step.two q7
                                 let q9 : (Hy ℝ) := hnatCast c.g
                                 let q10 := q3 * q9
                                 let q11 := Tropic.Step.one q7
                                 let q12 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q4) (Tropic.fork q7 1 (fun h => q3) fun h => q11)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h =>
                                   q10) fun h => Tropic.Op.sub q7 q4 q10)) }
                                 have q13 := Tropic.spot_intro q7 q12 5 (Tropic.Op.sub q7 q4 q10) 11 rfl rfl
                                 have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q7 q12 4 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 0 q4 11 rfl rfl) (Tropic.Op.subRow q7 q4 q10)
                                 have q15 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                 have q17 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q4 q10) (@Clock.t_trigger G c))
                                 have q20 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q3 q11) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                 have q21 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q11) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                 have q22 := Tropic.Step.prod_sign q7 q3 q9 q10 rfl false false (trop_hnatCast c.L) (trop_hnatCast c.g)
                                 have q24 := fun (q19 : Tropic.Good q7 true true q10) => Tropic.Step.prod_nz q7 q3 q9 q10 rfl (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Step.sign_zero _ _ q22 q19)
                                 have q26 := fun (q5 : ¬Tropic.Cmp q7 q8 q10 q4) => have q16 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q12 0 q4 11 rfl rfl) q5 :); have q18 := (Tropic.Lin.plus q7 q12 true q10
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q16 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q13 q17) :);
                                   (Tropic.Lin.finish q7 q12 true q10 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q7 _ 4 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                      (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q18) 0 (@Tropic.checked q7 q12 _ 11 rfl rfl) q24 :)
                                 have q27 := Tropic.Step.prod_nz q7 q3 q9 q10 rfl (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Step.cmp_z _ _ _ _ q21)
                                 have q28 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q27
                                 have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q12 2 q11 11 rfl rfl)
                                 have q30 := Tropic.Mag.ofUnit _ _ q8 _ (@Tropic.Mag.negUnit q7 q12 _ (@Tropic.Mag.ofMul q7 q12 q3 _ (@Tropic.spot_intro q7 q12 1 q3 11 rfl rfl) q9 _ (@Tropic.spot_intro q7 q12 3 q9 11 rfl rfl) q10 _
                                   (Tropic.spot_intro q7 q12 4 q10 11 rfl rfl) rfl q27))
                                 have q31 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q29) _ q30
                                 have q34 := fun (q32 : Tropic.Good q7 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q32)
                                 have q35 := Tropic.Mag.strong q7 q12 q8 q8 q11 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q7 q12 2 q11 11 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 11 3))
                                   (Tropic.spot_intro q7 q12 3 q9 11 rfl rfl) q21 q34
                                 have q36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 4 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 0 q4 11 rfl rfl) (Classical.byContradiction q26) q27 (Tropic.Mag.rootMark q7 q8)
                                 have q37 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36)
                                 have q38 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 11 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                                 have q40 := fun (q1 : ¬Grow 2 q3 q4) => have q39 := (Tropic.Mag.forceOut _ _ _ q8 _ _ (Tropic.spot_intro q7 q12 0 q4 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q3 11 rfl rfl) q1 q28 _ q37 q38 :);
                                   (Tropic.Mag.finish _ _ q39 :)
                                 exact Classical.byContradiction q40)) s (drive p c.L) F lF v vol
  have ly : Legal Y := m.lic
  have scatter := Mix.shrink m
    (fun t _ x => by rw [drive_eq]; exact mild p ex _)
    (by (set_option backward.isDefEq.respectTransparency false in
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q3 : (Hy ℝ) := hnatCast c.L
         let q4 : (Hy ℝ) := hnatCast (Clock.t c)
         have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
         let q8 := Tropic.Step.two q7
         let q9 : (Hy ℝ) := hnatCast c.g
         let q10 := q3 * q9
         let q11 := Tropic.Step.one q7
         let q12 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q4) (Tropic.fork q7 1 (fun h => q3) fun h => q11)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q10) fun h =>
           Tropic.Op.sub q7 q4 q10)) }
         have q13 := Tropic.spot_intro q7 q12 5 (Tropic.Op.sub q7 q4 q10) 11 rfl rfl
         have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q7 q12 4 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 0 q4 11 rfl rfl) (Tropic.Op.subRow q7 q4 q10)
         have q15 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzNeg _ _ _ q14)
         have q17 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q4 q10) (@Clock.t_trigger G c))
         have q20 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q3 q11) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
         have q21 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q11) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
         have q22 := Tropic.Step.prod_sign q7 q3 q9 q10 rfl false false (trop_hnatCast c.L) (trop_hnatCast c.g)
         have q24 := fun (q19 : Tropic.Good q7 true true q10) => Tropic.Step.prod_nz q7 q3 q9 q10 rfl (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Step.sign_zero _ _ q22 q19)
         have q26 := fun (q5 : ¬Tropic.Cmp q7 q8 q10 q4) => have q16 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q12 0 q4 11 rfl rfl) q5 :); have q18 := (Tropic.Lin.plus q7 q12 true q10 (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 11 0))) q16 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q13 q17) :);
           (Tropic.Lin.finish q7 q12 true q10 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q7 _ 4 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
              (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 5))))
              (Tropic.Lin.plus _ _ _ _ _ q15 _ q18) 0 (@Tropic.checked q7 q12 _ 11 rfl rfl) q24 :)
         have q27 := Tropic.Step.prod_nz q7 q3 q9 q10 rfl (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Step.cmp_z _ _ _ _ q21)
         have q28 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q27
         have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q12 2 q11 11 rfl rfl)
         have q30 := Tropic.Mag.ofUnit _ _ q8 _ (@Tropic.Mag.negUnit q7 q12 _ (@Tropic.Mag.ofMul q7 q12 q3 _ (@Tropic.spot_intro q7 q12 1 q3 11 rfl rfl) q9 _ (@Tropic.spot_intro q7 q12 3 q9 11 rfl rfl) q10 _
           (Tropic.spot_intro q7 q12 4 q10 11 rfl rfl) rfl q27))
         have q31 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q29) _ q30
         have q34 := fun (q32 : Tropic.Good q7 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q32)
         have q35 := Tropic.Mag.strong q7 q12 q8 q8 q11 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q7 q12 2 q11 11 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q7 q12 3 q9 11 rfl rfl) q21 q34
         have q36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 4 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 0 q4 11 rfl rfl) (Classical.byContradiction q26) q27 (Tropic.Mag.rootMark q7 q8)
         have q37 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36)
         have q38 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
         have q40 := fun (q1 : ¬Grow 2 q3 q4) => have q39 := (Tropic.Mag.forceOut _ _ _ q8 _ _ (Tropic.spot_intro q7 q12 0 q4 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q3 11 rfl rfl) q1 q28 _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :)
         exact Classical.byContradiction q40)) lF vol
  have main (x : SplitDeck c.L J A) :
      ravg (fun z => S (F z)) ≤ₐ[c.d] b + K * (8 * variance (Y c.L x)) := by
    apply (Mix.free m rfl lF (fun _ => S) (by exact fun I_1 => plot_fun fun J_1 r x a => lS J_1) (fun _ => hS) x
      (fun _ _ _ => rfl)).trans
    let a : Seed Q I J A ⟶ᵢ I := vertex p (hval (hit x))
    have ha : Balanced a := balanced ..
    have pay : ravg (fun z => P (a z) (Y c.L x z)) ≤ₐ[c.d] 0 := by
      have u := Mix.free m rfl lF (fun z X => -P (a z) X) (by exact fun I_1 => plot_fun fun J_1 r x a_1 => plot_fun fun J_2 r x_1 a_2 => Plot.app (Scale.legal_neg J_2) (Plot.app (Plot.app (lP J_2) (Plot.app (legal_ieval_const a J_2)
        (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))) ‹Plot x_1›))
        (fun _ => hP _) x (fun t l z => by unfold a; rw [keep _ _ _ l])
      have neg (B : Seed Q I J A → V.Flag) (lB : Legal B) :
          ravg (fun z => -P (a z) (B z)) = -ravg (fun z => P (a z) (B z)) := by
        (suffices q0 : ∀ (i : NSA.Obj.El (Seed (2 ^ c.L) I J A)), -P (ieval a i) (B i) = -P (ieval a i) (B i) from (by
            set_option backward.isDefEq.respectTransparency false in
            rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ qi7 _
            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            let q4 := Seed (2 ^ c.L) I J A
            have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q4) (q5 : Plot q2) => have q6 := (Plot.app (lP q1) (Plot.app (@legal_ieval_const q4 I a q1) q5) :); (Plot.app (@Scale.legal_neg G q1) (Plot.app q6 (Plot.app
              (lB q1) q5)) :)
            have q9 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => -P (ieval a i)
              (B i)) q8
            have q10 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi2) (@instHFiniteFixedOfFinite _ Bool.instFinite)
            have q11 := @instHFiniteArr _ _ (instHFiniteHFin (2 ^ c.L)) q10
            have q12 := @instHFiniteProdObj _ _ q11 (@instHFiniteOfTestable _ qi3)
            have q13 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi1) q12
            have q14 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
            have q15 := @instNonemptyElArr (HFin (2 ^ c.L)) _ (@instNonemptyElProdObj _ _ qi5 q14)
            have q16 := @instNonemptyElProdObj _ _ qi4 (@instNonemptyElProdObj _ _ q15 qi6)
            let q17 := HDist.unif q4
            let q18 := HDist.measure q17
            have q19 := @testable_prod _ _ qi1 (@testable_prod _ _ qi7 qi3)
            have q20 := @HMeasure.slim_of_testable _ q18 q19
            have q21 := @instModMassMeasure q4 G q17
            have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) ravg (instSummatorRElReval q18) (fun i => -P (ieval a i) (B i)) q9
            have q27 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El q4) (q25 : Plot q24) => have q26 := (Plot.app (lP q23) (Plot.app (@legal_ieval_const q4 I a q23) q25) :); (Plot.app q26 (Plot.app (lB q23) q25) :)
            have q28 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => P (ieval a i)
              (B i)) q27
            have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) ravg (instSummatorRElReval q18) (fun i => P (ieval a i) (B i)) q28
            have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q20 q21 _ (@instSupportSupp q4 q18)
            have q31 := @Scale.instIsStrictOrderedRingR G
            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q22 (Sums.neg _ q29) True.intro q0)); intro; rfl
      rw [neg _ lF,neg _ (by exact fun I_1 => Plot.app (Plot.app (ly I_1) (legal_auto c.L I_1)) (legal_auto x I_1))] at u
      have h : ravg (fun z => P (a z) (F z)) ≤ₐ[c.d] 0 := diag _
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ _ _
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q3 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi2) (@instHFiniteFixedOfFinite _ Bool.instFinite)
       have q4 := @instHFiniteArr _ _ (instHFiniteHFin (2 ^ c.L)) q3
       have q5 := @instHFiniteProdObj _ _ q4 (@instHFiniteOfTestable _ qi3)
       have q6 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi1) q5
       have q7 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
       have q8 := @instNonemptyElArr (HFin (2 ^ c.L)) _ (@instNonemptyElProdObj _ _ qi5 q7)
       have q9 := @instNonemptyElProdObj _ _ qi4 (@instNonemptyElProdObj _ _ q8 qi6)
       let q10 := ravg fun z => P (ieval a z) (Y c.L x z)
       have q12 := @Scale.instIsStrictOrderedRingR G
       let q13 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q12 }
       let q14 := q10 - 0
       let q15 := max q14 0
       let q16 := Tropic.Step.zero q13
       let q17 := Tropic.Op.sub q13 q15 q16
       let q18 := ravg fun z => P (ieval a z) (F z)
       let q19 := max (q18 - 0) 0
       let q20 := Tropic.Step.one q13
       let q21 := max (-q18 - -q10) 0
       let q22 : (Tropic.Basis q13) := { base := 35, env := Tropic.fork q13 7 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q19) fun h => q20) (Tropic.fork q13 2 (fun h => q15) fun h => q17)) (Tropic.fork q13 5
                                           (Tropic.fork q13 4 (fun h => q14) fun h => q16) (Tropic.fork q13 6 (fun h => q10) fun h => Tropic.Op.sub q13 q15 q14))) (Tropic.fork q13 11 (Tropic.fork q13 9 (Tropic.fork q13 8 (fun h => -q18)
         fun h => q18) (Tropic.fork q13 10 (fun h => -q10) fun h => -q18 - -q10)) (Tropic.fork q13 13 (Tropic.fork q13 12 (fun h => Tropic.Op.sub q13 q21 (-q18 - -q10)) fun h => q21) (Tropic.fork q13 14 (fun h => q18 - 0) fun h =>
         Tropic.Op.sub q13 q19 (q18 - 0)))) }
       have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q22 4 q14 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 5 q16 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 6 q10 35 rfl rfl) (Tropic.Op.subRow q13 q10 q16)
       have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q13 q22 7 _ 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 4 q14 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 2 q15 35 rfl rfl) (Tropic.Op.subRow q13 q15 q14)
       have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q24
       have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q22 8 (-q18) 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 9 q18 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 5 q16 35 rfl rfl) (Tropic.Op.negRow q13 q18)
       have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q22 _ (@Tropic.Lin.radd q13 q22 q17 _ (@Tropic.spot_intro q13 q22 3 q17 35 rfl rfl) q16 _ (Tropic.spot_intro q13 q22 5 q16 35 rfl rfl) q15 _
         (Tropic.spot_intro q13 q22 2 q15 35 rfl rfl) (@Tropic.Op.subRow q13 q15 q16))) _ q26
       have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q22 _ (@Tropic.Lin.radd q13 q22 _ _ (@Tropic.spot_intro q13 q22 10 _ 35 rfl rfl) q10 _ (Tropic.spot_intro q13 q22 6 q10 35 rfl rfl) q16 _
         (Tropic.spot_intro q13 q22 5 q16 35 rfl rfl) (@Tropic.Op.negRow q13 q10))) _ (@Tropic.Lin.radd q13 q22 _ _ (@Tropic.spot_intro q13 q22 11 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q22 10 _ 35 rfl rfl) _ _
         (Tropic.spot_intro q13 q22 8 (-q18) 35 rfl rfl) (@Tropic.Op.subRow q13 _ _))
       have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q22 _ _ (@Tropic.spot_intro q13 q22 14 _ 35 rfl rfl) q16 _ (Tropic.spot_intro q13 q22 5 q16 35 rfl rfl) q18 _ (Tropic.spot_intro q13 q22 9 q18 35 rfl rfl)
         (@Tropic.Op.subRow q13 q18 q16)) _ (@Tropic.Lin.rzNeg q13 q22 _ (@Tropic.Lin.radd q13 q22 _ _ (@Tropic.spot_intro q13 q22 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q22 14 _ 35 rfl rfl) q19 _
         (@Tropic.spot_intro q13 q22 0 q19 35 rfl rfl) (@Tropic.Op.subRow q13 q19 _)))
       have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q22 _ (@Tropic.Lin.radd q13 q22 _ _ (@Tropic.spot_intro q13 q22 12 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q22 11 _ 35 rfl rfl) q21 _
         (@Tropic.spot_intro q13 q22 13 q21 35 rfl rfl) (@Tropic.Op.subRow q13 q21 _))) _ q29
       have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27) _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30)
       have q32 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q16)
       have q33 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q13 q22 5 q16 35 rfl rfl) q32
       let q36 := Tropic.Step.two q13
       have q37 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q13 q22 _ (@Tropic.Lin.radd q13 q22 q17 _ (@Tropic.spot_intro q13 q22 3 q17 35 rfl rfl) q16 _ (Tropic.spot_intro q13 q22 5 q16 35 rfl rfl) q15 _
         (Tropic.spot_intro q13 q22 2 q15 35 rfl rfl) (@Tropic.Op.subRow q13 q15 q16)))
       have q38 := Tropic.Lin.ofGood _ _ false q15 false _ _ (Tropic.spot_intro q13 q22 5 q16 35 rfl rfl) rfl
       let q42 := Scale.res G (hnatCast (Clock.q c))
       have q44 := @Iff.mp _ (¬Tropic.Cmp q13 q42 q20 q19) (@Iff.refl _) h
       have q59 := @Iff.mp _ (¬Tropic.Cmp q13 q42 q20 q21) (@Iff.refl _) u
       have q60 := Tropic.checked q13 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) 35 rfl rfl
       have q64 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q13 q22 12 _ 35 rfl rfl) (@Tropic.Op.maxX q13 _ q16)
       have q67 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q13 q22 15 _ 35 rfl rfl) (@Tropic.Op.maxX q13 _ q16)
       have q78 := Tropic.checked q13 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) 35 rfl rfl
       have q80 := fun (q1 : ¬AlmostLE (Clock.d c) q10 0) => have q43 := (fun (q41 : ¬Tropic.Cmp q13 q42 q20 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43)
         (Tropic.Step.cmp_z _ _ _ _ q44) :); have q47 := (fun (q35 : ¬Tropic.Cmp q13 q36 q15 q17) => have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q22 3 q17 35 rfl rfl) q35 :);
         have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 5)) q38 (Tropic.Pack.spot (Nat.pow 35 3)) q39 :); (Tropic.Lin.finish q13 q22 false q15 false (Tropic.Pack.spot (Nat.pow 35 2))
         (Tropic.spot_intro q13 q22 2 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q13 q22 _ 35 rfl rfl) q45 :) :); have q49 := (fun
         (q34 : ¬Tropic.Good q13 false false (Tropic.Op.sub q13 q15 q14)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 (Tropic.Op.maxComp q13 q14 q16 q34) :); have q50 := (Tropic.Step.of_zero _ _ true
         (Classical.byContradiction q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q13 q22 7 _ 35 rfl rfl) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 5)) q33 (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 35 7))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q31) _ q52 :); have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 :);
         have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q22 1 q20 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 2 q15 35 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q44)
         (Tropic.Mag.rootMark q13 q42) :); have q62 := (fun (q54 : Tropic.Promo q13 true q17 q21) => have q56 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q54) q55 :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _
         (@Tropic.Mag.plus q13 q22 q42 _ (@Tropic.Mag.weak q13 q22 q42 q36 q15 _ (Tropic.spot_intro q13 q22 2 q15 35 rfl rfl) q17 _ (Tropic.spot_intro q13 q22 3 q17 35 rfl rfl) (Classical.byContradiction q47) q45
         (@Tropic.Mag.twoMark q13 q42)) _ (@Tropic.Mag.weak q13 q22 q42 q36 q17 _ (Tropic.spot_intro q13 q22 3 q17 35 rfl rfl) q21 _ (Tropic.spot_intro q13 q22 13 q21 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q55
         (@Tropic.Mag.twoMark q13 q42))) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q22 13 q21 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 1 q20 35 rfl rfl) q59 q56 _ q58 q60 :); (Tropic.Mag.finish _ _ q61 :) :);
         have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q22 13 q21 35 rfl rfl) q62 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q63 (Tropic.Pack.spot
         (Nat.pow 35 12)) q64 :); have q73 := (fun (q70 : Tropic.Good q13 true true q17) => have q71 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.maxY q13 q14 q16) q70 :); (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q47) q45 q71 :) :); have q75 := (fun (q11 : ¬Tropic.Promo q13 true q17 q19) => have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q22 0 q19 35 rfl rfl) q11 :);
         have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q66 (Tropic.Pack.spot (Nat.pow 35 15)) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ q53 _ (Tropic.Lin.plus _ _ _ _ _ q65 _ q68) :);
         (Tropic.Lin.finish q13 q22 true q17 true (Tropic.Pack.spot (Nat.pow 35 3)) (@Tropic.spot_intro q13 _ 3 q17 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
         (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 5)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 14)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot (Nat.pow 35 15))))) q69 0
         (@Tropic.checked q13 q22 _ 35 rfl rfl) q73 :) :); have q76 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75) :); have q77 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q13 q22 q42 _
         (@Tropic.Mag.weak q13 q22 q42 q36 q15 _ (Tropic.spot_intro q13 q22 2 q15 35 rfl rfl) q17 _ (Tropic.spot_intro q13 q22 3 q17 35 rfl rfl) (Classical.byContradiction q47) q45 (@Tropic.Mag.twoMark q13 q42)) _
         (@Tropic.Mag.weak q13 q22 q42 q36 q17 _ (Tropic.spot_intro q13 q22 3 q17 35 rfl rfl) q19 _ (Tropic.spot_intro q13 q22 0 q19 35 rfl rfl) q76 q55 (@Tropic.Mag.twoMark q13 q42))) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q13 q22 0 q19 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 1 q20 35 rfl rfl) q44 (Tropic.Step.cmp_link _ q36 _ _ q76 q55) _ q77 q78 :); (Tropic.Mag.finish _ _ q79 :)
       exact Classical.byContradiction q80)
    unfold variance
    (suffices q0 : ∀ (i : NSA.Obj.El (Seed (2 ^ c.L) I J A)), @AlmostLE (Scale.R G) _ _ (Clock.d c) (S (Y c.L x i)) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ b (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) _ K (@HMul.hMul
       (Scale.R G) (Scale.R G) (Scale.R G) _ 8 (@ravg G (Seed (2 ^ c.L) I J A) instHFiniteOfTestable _ (fun i' => Flag.d (Y c.L x i) (Y c.L x i') ^ 2))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ qi2 qi3 qi4 qi5 _ qi6 _
        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q4 := Seed (2 ^ c.L) I J A
        have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q4) (q5 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) c.L q1 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (SplitDeck c.L J A)) x q1 :); (Plot.app (lS q1) (Plot.app (Plot.app (Plot.app (ly q1) q6) q7) q5) :)
        let q10 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q11 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => S (Y c.L x i)) q9
        have q12 := @testable_prod _ _ qi1 (@testable_prod _ _ qi6 qi2)
        have q13 := @instHFiniteOfTestable _ q12
        have q14 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
        have q15 := @instNonemptyElArr (HFin (2 ^ c.L)) _ (@instNonemptyElProdObj _ _ qi4 q14)
        have q16 := @instNonemptyElProdObj _ _ qi3 (@instNonemptyElProdObj _ _ q15 qi5)
        let q17 := HDist.unif q4
        let q18 := HDist.measure q17
        have q19 := @HMeasure.slim_of_testable _ q18 q12
        have q20 := @instModMassMeasure q4 G q17
        have q21 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) ravg (instSummatorRElReval q18) (fun i => S (Y c.L x i)) q11
        have q45 := fun (q22 : Probe) (q23 : NSA.Obj.El q22.obj → NSA.Obj.El q4) (q24 : Plot q23) => have q25 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q4 q22 :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (@legal_ravg.{0} G q22) q25) (fun (q26 : NSA.Obj.El q22.obj) => q12) (@plot_proof q22 _ (fun (q26 : NSA.Obj.El q22.obj) => q12)) :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ q27 (fun (q28 : NSA.Obj.El q22.obj) => q13)
          (@plot_proof q22 _ (fun (q28 : NSA.Obj.El q22.obj) => q13)) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q29 (fun (q30 : NSA.Obj.El q22.obj) => q16) (@plot_proof q22 _ (fun (q30 : NSA.Obj.El q22.obj) => q16)) :); have q43 := (fun
          (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q22.obj)) (q34 : NSA.Obj.El q32.obj → NSA.Obj.El q4) (q35 : Plot q34) => have q36 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q32 :); have q37 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed ℕ)) c.L q32 :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (SplitDeck c.L J A)) x q32 :); have q39 := (Plot.app (@legal_ieval_const q32.obj q22.obj q33 q32) (plot_id q32) :);
          have q40 := (Plot.app (Plot.app (Plot.app (ly q32) q37) q38) (Plot.app (Plot.asLegal q24 q32) q39) :); have q41 := (Plot.app (Plot.app (@Flag.legal_d G kx C q32) q36) q40 :); have q42 := (Plot.app q41 (@Plot.app q32 _ _ _ _ _ _ _
          (Plot.app (Plot.app (ly q32) q37) q38) _ q35) :); (Plot.app (@Scale.legal_pow G 2 q32) q42 :) :); have q44 := (@plot_fun q22 (fun i => NSA.Obj.El q4) (fun i x => Scale.R G) (internalSpace Dyn) q10 (fun i =>
          instLawElInternalSpaceDyn q4) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (Y c.L x (q23 i)) (Y c.L x i') ^ 2) q43 :); (Plot.app q31 q44 :)
        have q46 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (Y c.L x i) (Y c.L x i') ^ 2) q45
        have q47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) ravg (instSummatorRElReval q18) (fun i => ravg fun i' => Flag.d (Y c.L x i) (Y c.L x i') ^ 2) q46
        have q48 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
        have q49 := Sums.add _ (@Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat q4 G q17 q19) b rfl) (Sums.mul_left _ K (Sums.mul_left _ 8 q47))
        have q50 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
        have q51 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q19 q20 _ (@instSupportSupp q4 q18)
        have q52 := @Scale.instIsStrictOrderedRingR G
        have q53 := @instDisplayRElRexpectOfNat _ G _ q19
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ q21 q49 q50 q0)); intro z
    apply (bound _ (m.within _ x z) (fun _ h => m.holds h _ _ _)).trans
    have e : ravg (fun i => E i (Y c.L x z)) ≤ₐ[c.d]
        8 * ravg (fun t => (Y c.L x z).d (Y c.L x t)^2) := by
      rw [←ha.reindex (hf := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (lE J) ‹Plot x_1›) (legal_auto (Y c.L x z) J)) _]
      have h :
          ravg (fun t => E (a t) (Y c.L x z)) ≤
          8 * ravg (fun t => (Y c.L x z).d (Y c.L x t)^2) +
          8 * ravg (fun t => P (a t) (Y c.L x t)) := by
        (suffices q0 : ∀ (i : NSA.Obj.El (Seed (2 ^ c.L) I J A)), E (ieval a i) (Y c.L x z) ≤ 8 * Flag.d (Y c.L x z) (Y c.L x i) ^ 2 + 8 * P (ieval a i) (Y c.L x i) from (by
            set_option backward.isDefEq.respectTransparency false in
            rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ qi7 _
            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            let q4 := Seed (2 ^ c.L) I J A
            have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q4) (q5 : Plot q2) => have q6 := (Plot.app (lE q1) (Plot.app (@legal_ieval_const q4 I a q1) q5) :); have q7 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V)
              (Y c.L x z) q1 :); (Plot.app q6 q7 :)
            let q9 : (Space.{1}) := Space.witness (internalSpace Dyn)
            have q10 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => E (ieval a i) (Y c.L x z)) q8
            have q11 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi2) (@instHFiniteFixedOfFinite _ Bool.instFinite)
            have q12 := @instHFiniteArr _ _ (instHFiniteHFin (2 ^ c.L)) q11
            have q13 := @instHFiniteProdObj _ _ q12 (@instHFiniteOfTestable _ qi3)
            have q14 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi1) q13
            have q15 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
            have q16 := @instNonemptyElArr (HFin (2 ^ c.L)) _ (@instNonemptyElProdObj _ _ qi5 q15)
            have q17 := @instNonemptyElProdObj _ _ qi4 (@instNonemptyElProdObj _ _ q16 qi6)
            let q18 := HDist.unif q4
            let q19 := HDist.measure q18
            have q20 := @testable_prod _ _ qi1 (@testable_prod _ _ qi7 qi3)
            have q21 := @HMeasure.slim_of_testable _ q19 q20
            have q22 := @instModMassMeasure q4 G q18
            have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) ravg (instSummatorRElReval q19) (fun i => E (ieval a i) (Y c.L x z)) q10
            have q34 := fun (q24 : Probe) (q25 : NSA.Obj.El q24.obj → NSA.Obj.El q4) (q26 : Plot q25) => have q27 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q24 :); have q28 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V)
              (Y c.L x z) q24 :); have q29 := (Plot.app (Plot.app (@Flag.legal_d G kx C q24) q27) q28 :); have q30 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) c.L q24 :); have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl
              (SplitDeck c.L J A)) x q24 :); have q32 := (Plot.app (Plot.app (Plot.app (ly q24) q30) q31) q26 :); (Plot.app (@Scale.legal_pow G 2 q24) (Plot.app q29 q32) :)
            have q35 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (Y c.L x z) (Y c.L x i) ^ 2) q34
            have q36 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) ravg (instSummatorRElReval q19) (fun i => Flag.d (Y c.L x z) (Y c.L x i) ^ 2) q35
            have q37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
            have q45 := fun (q38 : Probe) (q39 : NSA.Obj.El q38.obj → NSA.Obj.El q4) (q40 : Plot q39) => have q41 := (Plot.app (lP q38) (Plot.app (@legal_ieval_const q4 I a q38) q40) :); have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl
              (fixed ℕ)) c.L q38 :); have q43 := (@legal_auto _ _ _ (NSA.instAllLegalEl (SplitDeck c.L J A)) x q38 :); have q44 := (Plot.app (Plot.app (Plot.app (ly q38) q42) q43) q40 :); (Plot.app q41 q44 :)
            have q46 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => P (ieval a i) (Y c.L x i)) q45
            have q47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) ravg (instSummatorRElReval q19) (fun i => P (ieval a i) (Y c.L x i)) q46
            have q48 := Sums.add _ (Sums.mul_left _ 8 q36) (Sums.mul_left _ 8 q47)
            have q49 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q21 q22 _ (@instSupportSupp q4 q19)
            have q50 := @Scale.instIsStrictOrderedRingR G
            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q23 q48 True.intro q0)); intro; exact weak ..
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ qi7 _
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q3 := @testable_prod _ _ qi1 (@testable_prod _ _ qi7 qi3)
       have q4 := @instHFiniteOfTestable _ q3
       have q5 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
       have q6 := @instNonemptyElArr (HFin (2 ^ c.L)) _ (@instNonemptyElProdObj _ _ qi5 q5)
       have q7 := @instNonemptyElProdObj _ _ qi4 (@instNonemptyElProdObj _ _ q6 qi6)
       let q8 := ravg fun i => E (ieval a i) (Y c.L x z)
       have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
       have q10 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi2) (@instHFiniteFixedOfFinite _ Bool.instFinite)
       have q11 := @instHFiniteArr _ _ (instHFiniteHFin (2 ^ c.L)) q10
       have q12 := @instHFiniteProdObj _ _ q11 (@instHFiniteOfTestable _ qi3)
       have q13 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi1) q12
       let q14 := 8 * ravg fun t => Flag.d (Y c.L x z) (Y c.L x t) ^ 2
       have q16 := @Scale.instIsStrictOrderedRingR G
       let q17 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q16 }
       let q18 := q8 - q14
       let q19 := max q18 0
       let q20 := Tropic.Step.zero q17
       let q21 := Tropic.Op.sub q17 q19 q20
       let q22 := max ((ravg fun z => P (ieval a z) (Y c.L x z)) - 0) 0
       let q23 := Tropic.Step.one q17
       let q24 := Tropic.Op.sub q17 q8 (q14 + 8 * ravg fun t => P (ieval a t) (Y c.L x t))
       let q25 : (Tropic.Basis q17) := { base := 99, env := Tropic.fork q17 6 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q22) (Tropic.fork q17 1 (fun h => q23) fun h => q19)) (Tropic.fork q17 4 (Tropic.fork q17 3 (fun h => q21)
                                           fun h => q18) (Tropic.fork q17 5 (fun h => q14) fun h => q8))) (Tropic.fork q17 10 (Tropic.fork q17 8 (Tropic.fork q17 7 (fun h => Tropic.Op.sub q17 q19 q18) fun h => q20) (Tropic.fork q17 9
         (fun h => 8 * ravg fun t => P (ieval a t) (Y c.L x t)) fun h => ravg fun t => P (ieval a t) (Y c.L x t))) (Tropic.fork q17 12 (Tropic.fork q17 11 (fun h => q14 + 8 * ravg fun t => P (ieval a t) (Y c.L x t)) fun h => q24)
         (Tropic.fork q17 13 (fun h => (ravg fun z => P (ieval a z) (Y c.L x z)) - 0) fun h => Tropic.Op.sub q17 q22 ((ravg fun z => P (ieval a z) (Y c.L x z)) - 0)))) }
       have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q17 q25 4 q18 99 rfl rfl) _ _ (Tropic.spot_intro q17 q25 5 q14 99 rfl rfl) _ _ (Tropic.spot_intro q17 q25 6 q8 99 rfl rfl) (Tropic.Op.subRow q17 q8 q14)
       have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q17 q25 7 _ 99 rfl rfl) _ _ (Tropic.spot_intro q17 q25 4 q18 99 rfl rfl) _ _ (Tropic.spot_intro q17 q25 2 q19 99 rfl rfl) (Tropic.Op.subRow q17 q19 q18)
       have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ q27
       have q29 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q17 q25 _ _ (@Tropic.spot_intro q17 q25 9 _ 99 rfl rfl) _ _ (@Tropic.spot_intro q17 q25 10 _ 99 rfl rfl) 1 8 (@Tropic.Op.scaleMul q17 _ _ _ 1 8 rfl (@Tropic.Op.castRow q17 8)))
       have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q17 q25 _ (@Tropic.Lin.radd q17 q25 q21 _ (@Tropic.spot_intro q17 q25 3 q21 99 rfl rfl) q20 _ (@Tropic.spot_intro q17 q25 8 q20 99 rfl rfl) q19 _
         (Tropic.spot_intro q17 q25 2 q19 99 rfl rfl) (@Tropic.Op.subRow q17 q19 q20))) _ q29
       have q31 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q17 q25 _ (@Tropic.Lin.radd q17 q25 _ _ (@Tropic.spot_intro q17 q25 14 _ 99 rfl rfl) _ _ (@Tropic.spot_intro q17 q25 13 _ 99 rfl rfl) q22 _
         (@Tropic.spot_intro q17 q25 0 q22 99 rfl rfl) (@Tropic.Op.subRow q17 q22 _))) 8
       have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q17 q25 _ (@Tropic.Lin.radd q17 q25 _ _ (@Tropic.spot_intro q17 q25 13 _ 99 rfl rfl) q20 _ (@Tropic.spot_intro q17 q25 8 q20 99 rfl rfl) _ _
         (@Tropic.spot_intro q17 q25 10 _ 99 rfl rfl) (@Tropic.Op.subRow q17 _ q20)) 8) _ q31
       have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q17 q25 _ (@Tropic.Lin.radd q17 q25 q14 _ (Tropic.spot_intro q17 q25 5 q14 99 rfl rfl) _ _ (@Tropic.spot_intro q17 q25 9 _ 99 rfl rfl) _ _
         (@Tropic.spot_intro q17 q25 11 _ 99 rfl rfl) rfl) _ (@Tropic.Lin.radd q17 q25 q24 _ (@Tropic.spot_intro q17 q25 12 q24 99 rfl rfl) _ _ (@Tropic.spot_intro q17 q25 11 _ 99 rfl rfl) q8 _ (Tropic.spot_intro q17 q25 6 q8 99 rfl rfl)
         (@Tropic.Op.subRow q17 q8 _))) _ q32
       have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30) _ q33
       have q35 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q20)
       have q36 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q17 q25 8 q20 99 rfl rfl) q35
       have q37 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 8))) q36 7
       let q40 := Tropic.Step.two q17
       have q41 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q17 q25 _ (@Tropic.Lin.radd q17 q25 q21 _ (@Tropic.spot_intro q17 q25 3 q21 99 rfl rfl) q20 _ (Tropic.spot_intro q17 q25 8 q20 99 rfl rfl) q19 _
         (Tropic.spot_intro q17 q25 2 q19 99 rfl rfl) (@Tropic.Op.subRow q17 q19 q20)))
       have q42 := Tropic.Lin.ofGood _ _ false q19 false _ _ (Tropic.spot_intro q17 q25 8 q20 99 rfl rfl) rfl
       let q46 := Scale.res G (hnatCast (Clock.q c))
       have q48 := @Iff.mp _ (¬Tropic.Cmp q17 q46 q23 q22) (@Iff.refl _) pay
       have q58 := @Iff.mp _ (Tropic.Good q17 true true q24) (@Tropic.Op.leSub q17 q8 _) h
       have q59 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q17 q25 12 q24 99 rfl rfl) q58
       have q62 := Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro q17 q25 14 _ 99 rfl rfl) (@Tropic.Op.maxX q17 _ q20)
       have q63 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 14)) q62 8
       have q75 := Tropic.checked q17 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 0))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 3))))))) 99 rfl rfl
       have q77 := fun (q1 : ¬AlmostLE (Clock.d c) q8 q14) => have q47 := (fun (q45 : ¬Tropic.Cmp q17 q46 q23 q19) => q1 (@Iff.mpr _ _ (@Iff.refl _) q45) :); have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47)
         (Tropic.Step.cmp_z _ _ _ _ q48) :); have q51 := (fun (q39 : ¬Tropic.Cmp q17 q40 q19 q21) => have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q17 q25 3 q21 99 rfl rfl) q39 :);
         have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 8)) q42 (Tropic.Pack.spot (Nat.pow 99 3)) q43 :); (Tropic.Lin.finish q17 q25 false q19 false (Tropic.Pack.spot (Nat.pow 99 2))
         (Tropic.spot_intro q17 q25 2 q19 99 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 3)) (Tropic.Pack.spot (Nat.pow 99 8))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 99 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 8)) (Tropic.Pack.spot (Nat.pow 99 3)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 0 (@Tropic.checked q17 q25 _ 99 rfl rfl) q49 :) :); have q53 := (fun
         (q38 : ¬Tropic.Good q17 false false (Tropic.Op.sub q17 q19 q18)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q49 (Tropic.Op.maxComp q17 q18 q20 q38) :); have q54 := (Tropic.Step.of_zero _ _ true
         (Classical.byContradiction q53) :); have q55 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q17 q25 7 _ 99 rfl rfl) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ _ q37 (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 99 7))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q34) _ q56 :); have q68 := (fun (q65 : Tropic.Good q17 true true q21) => have q66 := (Tropic.Step.sign_zero _ q21
         (Tropic.Op.maxY q17 q18 q20) q65 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q49 q66 :) :); have q70 := (fun (q15 : ¬Tropic.Promo q17 true q21 q22) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q17 q25 0 q22 99 rfl rfl) q15 :); have q61 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 0))) q60 8 :); have q64 := (Tropic.Lin.plus q17 q25 true q21 (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 99 12))) q59 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 0))) 8) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 14)) 8))
         (Tropic.Lin.plus _ _ _ _ _ q61 _ q63) :); (Tropic.Lin.finish q17 q25 true q21 true (Tropic.Pack.spot (Nat.pow 99 3)) (@Tropic.spot_intro q17 _ 3 q21 99 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 4)) (Tropic.Pack.spot (Nat.pow 99 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 6))))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 7)) (Tropic.Pack.spot (Nat.pow 99 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 99 3)) (Tropic.Pack.spot (Nat.pow 99 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 9)) 1) (Tropic.Pack.swap
         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 10)) 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 5)) (Tropic.Pack.spot (Nat.pow 99 9))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 99 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 12)) (Tropic.Pack.spot (Nat.pow 99 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 6))))) (Tropic.Pack.plus
         (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 13)) (Tropic.Pack.spot (Nat.pow 99 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 10)))) 8) (Tropic.Pack.times (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 14)) (Tropic.Pack.spot (Nat.pow 99 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 0))))) 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 99 8))) 7) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 12))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 99 0))) 8) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 99 14)) 8)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q64) 0 (@Tropic.checked q17 q25 _ 99 rfl rfl) q68 :) :); have q71 := (Tropic.Step.promo_cmp _ _ _ _
         (Classical.byContradiction q70) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q49 :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q25 1 q23 99 rfl rfl) _ _
         (Tropic.spot_intro q17 q25 2 q19 99 rfl rfl) (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.rootMark q17 q46) :); have q74 := (Tropic.Mag.plus _ _ _ _ q73 _ (@Tropic.Mag.plus q17 q25 q46 _
         (@Tropic.Mag.weak q17 q25 q46 q40 q19 _ (Tropic.spot_intro q17 q25 2 q19 99 rfl rfl) q21 _ (Tropic.spot_intro q17 q25 3 q21 99 rfl rfl) (Classical.byContradiction q51) q49 (@Tropic.Mag.twoMark q17 q46)) _
         (@Tropic.Mag.weak q17 q25 q46 q40 q21 _ (Tropic.spot_intro q17 q25 3 q21 99 rfl rfl) q22 _ (Tropic.spot_intro q17 q25 0 q22 99 rfl rfl) q71 q72 (@Tropic.Mag.twoMark q17 q46))) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q17 q25 0 q22 99 rfl rfl) _ _ (Tropic.spot_intro q17 q25 1 q23 99 rfl rfl) q48 (Tropic.Step.cmp_link _ q40 _ _ q71 q72) _ q74 q75 :); (Tropic.Mag.finish _ _ q76 :)
       exact Classical.byContradiction q77)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ qi7 _
     have q2 := @instHFiniteOfTestable _ qi1
     let q3 := b + K * ravg fun i => E i (Y c.L x z)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q6 := @testable_prod _ _ qi1 (@testable_prod _ _ qi7 qi3)
     have q7 := @instHFiniteOfTestable _ q6
     have q8 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
     have q9 := @instNonemptyElArr (HFin (2 ^ c.L)) _ (@instNonemptyElProdObj _ _ qi5 q8)
     have q10 := @instNonemptyElProdObj _ _ qi4 (@instNonemptyElProdObj _ _ q9 qi6)
     let q11 := K * (8 * ravg fun i' => Flag.d (Y c.L x z) (Y c.L x i') ^ 2)
     let q12 := b + q11
     have q14 := @Scale.instIsStrictOrderedRingR G
     let q15 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q14 }
     let q16 := q3 - q12
     let q17 := max q16 0
     let q18 := Tropic.Step.zero q15
     let q19 := Tropic.Op.sub q15 q17 q18
     have q20 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi2) (@instHFiniteFixedOfFinite _ Bool.instFinite)
     have q21 := @instHFiniteArr _ _ (instHFiniteHFin (2 ^ c.L)) q20
     have q22 := @instHFiniteProdObj _ _ q21 (@instHFiniteOfTestable _ qi3)
     have q23 := @instHFiniteProdObj _ _ q2 q22
     let q24 := max ((K * ravg fun i => E i (Y c.L x z)) - K * (8 * ravg fun t => Flag.d (Y c.L x z) (Y c.L x t) ^ 2)) 0
     let q25 := Tropic.Step.one q15
     let q26 : (Tropic.Basis q15) := { base := 27, env := Tropic.fork q15 6 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q24) (Tropic.fork q15 1 (fun h => q25) fun h => q17)) (Tropic.fork q15 4 (Tropic.fork q15 3 (fun h => q19) fun h =>
                                         b) (Tropic.fork q15 5 (fun h => K * ravg fun i => E i (Y c.L x z)) fun h => q3))) (Tropic.fork q15 9 (Tropic.fork q15 7 (fun h => q11) (Tropic.fork q15 8 (fun h => q12) fun h => q16))
       (Tropic.fork q15 11 (Tropic.fork q15 10 (fun h => Tropic.Op.sub q15 q17 q16) fun h => q18) (Tropic.fork q15 12 (fun h => (K * ravg fun i => E i (Y c.L x z)) - K * (8 * ravg fun t => Flag.d (Y c.L x z) (Y c.L x t) ^ 2)) fun h =>
       Tropic.Op.sub q15 q24 ((K * ravg fun i => E i (Y c.L x z)) - K * (8 * ravg fun t => Flag.d (Y c.L x z) (Y c.L x t) ^ 2))))) }
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q26 4 b 27 rfl rfl) _ _ (Tropic.spot_intro q15 q26 7 q11 27 rfl rfl) _ _ (Tropic.spot_intro q15 q26 8 q12 27 rfl rfl) (@Eq.refl (Scale.R G) q12)
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q26 9 q16 27 rfl rfl) _ _ (Tropic.spot_intro q15 q26 8 q12 27 rfl rfl) _ _ (Tropic.spot_intro q15 q26 6 q3 27 rfl rfl) (Tropic.Op.subRow q15 q3 q12)
     have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ (Tropic.Lin.rzNeg _ _ _ q28)
     have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q15 _ b _ (@Tropic.spot_intro q15 _ 4 b 27 rfl rfl) _ _ (@Tropic.spot_intro q15 _ 5 _ 27 rfl rfl) q3 _ (@Tropic.spot_intro q15 _ 6 q3 27 rfl rfl) rfl) _ q29
     have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q15 q26 _ _ (@Tropic.spot_intro q15 q26 10 _ 27 rfl rfl) q16 _ (Tropic.spot_intro q15 q26 9 q16 27 rfl rfl) q17 _ (@Tropic.spot_intro q15 q26 2 q17 27 rfl rfl)
       (@Tropic.Op.subRow q15 q17 q16)) _ (@Tropic.Lin.rzNeg q15 q26 _ (@Tropic.Lin.radd q15 q26 q19 _ (@Tropic.spot_intro q15 q26 3 q19 27 rfl rfl) q18 _ (@Tropic.spot_intro q15 q26 11 q18 27 rfl rfl) q17 _
       (@Tropic.spot_intro q15 q26 2 q17 27 rfl rfl) (@Tropic.Op.subRow q15 q17 q18)))
     have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q15 q26 _ _ (@Tropic.spot_intro q15 q26 12 _ 27 rfl rfl) q11 _ (Tropic.spot_intro q15 q26 7 q11 27 rfl rfl) _ _ (@Tropic.spot_intro q15 q26 5 _ 27 rfl rfl)
       (@Tropic.Op.subRow q15 _ q11)) _ (@Tropic.Lin.rzNeg q15 q26 _ (@Tropic.Lin.radd q15 q26 _ _ (@Tropic.spot_intro q15 q26 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q15 q26 12 _ 27 rfl rfl) q24 _
       (@Tropic.spot_intro q15 q26 0 q24 27 rfl rfl) (@Tropic.Op.subRow q15 q24 _)))
     have q33 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q32)
     have q34 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q18)
     have q35 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q15 q26 11 q18 27 rfl rfl) q34
     have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q33) (Tropic.Pack.spot (Nat.pow 27 11)) q35
     let q39 := Tropic.Step.two q15
     have q40 := Tropic.Lin.ofZero _ _ false q17 _ (@Tropic.Lin.rzNeg q15 q26 _ (@Tropic.Lin.radd q15 q26 q19 _ (@Tropic.spot_intro q15 q26 3 q19 27 rfl rfl) q18 _ (Tropic.spot_intro q15 q26 11 q18 27 rfl rfl) q17 _
       (Tropic.spot_intro q15 q26 2 q17 27 rfl rfl) (@Tropic.Op.subRow q15 q17 q18)))
     have q41 := Tropic.Lin.ofGood _ _ false q17 false _ _ (Tropic.spot_intro q15 q26 11 q18 27 rfl rfl) rfl
     let q45 := Scale.res G (hnatCast (Clock.q c))
     have q47 := @Iff.mp _ (¬Tropic.Cmp q15 q45 q25 q24) (@Iff.refl _) (@AlmostLE.mul_left_nonneg _ _ _ q14 _ _ _ K e kn km)
     have q56 := Tropic.Lin.ofGood _ _ true q19 false _ _ (@Tropic.spot_intro q15 q26 13 _ 27 rfl rfl) (@Tropic.Op.maxX q15 _ q18)
     have q69 := Tropic.checked q15 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
     have q71 := fun (q1 : ¬AlmostLE (Clock.d c) q3 q12) => have q46 := (fun (q44 : ¬Tropic.Cmp q15 q45 q25 q17) => q1 (@Iff.mpr _ _ (@Iff.refl _) q44) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46)
       (Tropic.Step.cmp_z _ _ _ _ q47) :); have q50 := (fun (q38 : ¬Tropic.Cmp q15 q39 q17 q19) => have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q26 3 q19 27 rfl rfl) q38 :);
       have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 11)) q41 (Tropic.Pack.spot (Nat.pow 27 3)) q42 :); (Tropic.Lin.finish q15 q26 false q17 false (Tropic.Pack.spot (Nat.pow 27 2))
       (Tropic.spot_intro q15 q26 2 q17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q43) 0 (@Tropic.checked q15 q26 _ 27 rfl rfl) q48 :) :); have q52 := (fun
       (q37 : ¬Tropic.Good q15 false false (Tropic.Op.sub q15 q17 q16)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q48 (Tropic.Op.maxComp q15 q16 q18 q37) :); have q53 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q52) :); have q54 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q15 q26 10 _ 27 rfl rfl) q53 :); have q62 := (fun (q59 : Tropic.Good q15 true true q19) =>
       have q60 := (Tropic.Step.sign_zero _ q19 (Tropic.Op.maxY q15 q16 q18) q59 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q48 q60 :) :); have q64 := (fun (q13 : ¬Tropic.Promo q15 true q19 q24) =>
       have q55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q26 0 q24 27 rfl rfl) q13 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q55 (Tropic.Pack.spot
       (Nat.pow 27 13)) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q54 _ q57 :); (Tropic.Lin.finish q15 q26 true q19 true (Tropic.Pack.spot (Nat.pow 27 3))
       (@Tropic.spot_intro q15 _ 3 q19 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot
       (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 0)))))))) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot
       (Nat.pow 27 13))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q58) 0 (@Tropic.checked q15 q26 _ 27 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :); have q66 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q50) q48 :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q26 1 q25 27 rfl rfl) _ _ (Tropic.spot_intro q15 q26 2 q17 27 rfl rfl) (Classical.byContradiction q46)
       (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.rootMark q15 q45) :); have q68 := (Tropic.Mag.plus _ _ _ _ q67 _ (@Tropic.Mag.plus q15 q26 q45 _ (@Tropic.Mag.weak q15 q26 q45 q39 q17 _ (Tropic.spot_intro q15 q26 2 q17 27 rfl rfl) q19 _
       (Tropic.spot_intro q15 q26 3 q19 27 rfl rfl) (Classical.byContradiction q50) q48 (@Tropic.Mag.twoMark q15 q45)) _ (@Tropic.Mag.weak q15 q26 q45 q39 q19 _ (Tropic.spot_intro q15 q26 3 q19 27 rfl rfl) q24 _
       (Tropic.spot_intro q15 q26 0 q24 27 rfl rfl) q65 q66 (@Tropic.Mag.twoMark q15 q45))) :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q26 0 q24 27 rfl rfl) _ _ (Tropic.spot_intro q15 q26 1 q25 27 rfl rfl) q47
       (Tropic.Step.cmp_link _ q39 _ _ q65 q66) _ q68 q69 :); (Tropic.Mag.finish _ _ q70 :)
     exact Classical.byContradiction q71)
  have v0 : variance F ≤ 4 * ravg (fun z => o.d (F z)^2) := by
    have u z : ravg (fun t => (F z).d (F t) ^ 2) ≤
        2 * o.d (F z) ^ 2 + 2 * ravg (fun t => o.d (F t)^2) := by
      (suffices q0 : ∀ (i : NSA.Obj.El (Seed (2 ^ c.L) I J A)), Flag.d (F z) (F i) ^ 2 ≤ 2 * Flag.d o (F z) ^ 2 + 2 * Flag.d o (F i) ^ 2 from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ qi7 _
          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          let q4 := Seed (2 ^ c.L) I J A
          have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q4) (q5 : Plot q2) => have q6 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q7 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) (F z) q1 :);
            have q8 := (Plot.app (Plot.app (@Flag.legal_d G kx C q1) q6) q7 :); (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q8 (Plot.app (lF q1) q5)) :)
          have q11 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F z)
            (F i) ^ 2) q10
          have q12 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi2) (@instHFiniteFixedOfFinite _ Bool.instFinite)
          have q13 := @instHFiniteArr _ _ (instHFiniteHFin (2 ^ c.L)) q12
          have q14 := @instHFiniteProdObj _ _ q13 (@instHFiniteOfTestable _ qi3)
          have q15 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi1) q14
          have q16 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
          have q17 := @instNonemptyElArr (HFin (2 ^ c.L)) _ (@instNonemptyElProdObj _ _ qi5 q16)
          have q18 := @instNonemptyElProdObj _ _ qi4 (@instNonemptyElProdObj _ _ q17 qi6)
          let q19 := HDist.unif q4
          let q20 := HDist.measure q19
          have q21 := @testable_prod _ _ qi1 (@testable_prod _ _ qi7 qi3)
          have q22 := @HMeasure.slim_of_testable _ q20 q21
          have q23 := @instModMassMeasure q4 G q19
          have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) ravg (instSummatorRElReval q20) (fun i => Flag.d (F z) (F i) ^ 2) q11
          have q32 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El q4) (q27 : Plot q26) => have q28 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q25 :); have q29 := (@legal_auto _ _ _
            (@Flag.instAllLegal G kx C V) o q25 :); have q30 := (Plot.app (Plot.app (@Flag.legal_d G kx C q25) q28) q29 :); (Plot.app (@Scale.legal_pow G 2 q25) (Plot.app q30 (Plot.app (lF q25) q27)) :)
          have q33 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d o
            (F i) ^ 2) q32
          have q34 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) ravg (instSummatorRElReval q20) (fun i => Flag.d o (F i) ^ 2) q33
          have q35 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q22) (2 * Flag.d o (F z) ^ 2) rfl
          have q36 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q22 q23 _ (@instSupportSupp q4 q20)
          have q37 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q24 (Sums.add _ q35 (Sums.mul_left _ 2 q34)) True.intro q0)); intro; rw [o.d_comm (F z)]; exact d_sq_tri ..
    have v : variance F ≤ ravg (fun z =>
        2 * o.d (F z) ^ 2 + 2 * ravg (fun t => o.d (F t)^2)) := by
      unfold variance; (suffices q0 : ∀ (i : NSA.Obj.El (Seed (2 ^ c.L) I J A)), @LE.le (Scale.R G) _ (@ravg G (Seed (2 ^ c.L) I J A) instHFiniteOfTestable _ (fun i' => Flag.d (F i) (F i') ^ 2)) (2 * Flag.d o (F i) ^ 2 + 2 * ravg fun t =>
                          Flag.d o (F t) ^ 2) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ qi7 _
                           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q4 := Seed (2 ^ c.L) I J A
                           have q8 := @testable_prod _ _ qi1 (@testable_prod _ _ qi7 qi3)
                           have q14 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
                           have q15 := @instNonemptyElArr (HFin (2 ^ c.L)) _ (@instNonemptyElProdObj _ _ qi5 q14)
                           have q16 := @instNonemptyElProdObj _ _ qi4 (@instNonemptyElProdObj _ _ q15 qi6)
                           let q28 : (Space.{1}) := Space.witness (internalSpace Dyn)
                           have q30 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q4) (q5 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q4 q1 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _
                             (Plot.app (@legal_ravg.{0} G q1) q6) (fun (q7 : NSA.Obj.El q1.obj) => q8) (@plot_proof q1 _ (fun (q7 : NSA.Obj.El q1.obj) => q8)) :); have q11 := (fun (q10 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ q8 :);
                             have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 q11 (@plot_proof q1 _ q11) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun (q13 : NSA.Obj.El q1.obj) => q16) (@plot_proof q1 _ (fun (q13 : NSA.Obj.El q1.obj) =>
                             q16)) :); have q27 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q1.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El q4) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q18 :);
                             have q23 := (Plot.app (@legal_ieval_const q18.obj q1.obj q19 q18) (plot_id q18) :); have q24 := (Plot.app (lF q18) (Plot.app (Plot.asLegal q5 q18) q23) :); have q25 := (Plot.app (Plot.app
                             (@Flag.legal_d G kx C q18) q22) q24 :); have q26 := (Plot.app q25 (@Plot.app q18 _ _ _ _ _ _ _ (lF q18) _ q21) :); (Plot.app (@Scale.legal_pow G 2 q18) q26 :) :); have q29 := (@plot_fun q1 (fun i =>
                             NSA.Obj.El q4) (fun i x => Scale.R G) (internalSpace Dyn) q28 (fun i => instLawElInternalSpaceDyn q4) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (F (q2 i)) (F i') ^ 2) q27 :);
                             (Plot.app q17 q29 :)
                           have q31 := @instHFiniteOfTestable _ q8
                           have q32 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) q28 (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (F i)
                             (F i') ^ 2) q30
                           let q33 := HDist.unif q4
                           let q34 := HDist.measure q33
                           have q35 := @HMeasure.slim_of_testable _ q34 q8
                           have q36 := @instModMassMeasure q4 G q33
                           have q37 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) ravg (instSummatorRElReval q34) (fun i => ravg fun i' => Flag.d (F i) (F i') ^ 2) q32
                           have q47 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi2) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                           have q48 := @instHFiniteArr _ _ (instHFiniteHFin (2 ^ c.L)) q47
                           have q49 := @instHFiniteProdObj _ _ q48 (@instHFiniteOfTestable _ qi3)
                           have q50 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi1) q49
                           have q52 := fun (q38 : Probe) (q39 : NSA.Obj.El q38.obj → NSA.Obj.El q4) (q40 : Plot q39) => have q41 := (Plot.app (@Scale.legal_mul G q38) (@legal_auto _ _ _ (Scale.instAllLegalR G) 2 q38) :);
                             have q42 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q38 :); have q43 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) o q38 :); have q44 := (Plot.app (Plot.app (@Flag.legal_d G kx C q38) q42) q43 :);
                             have q45 := (Plot.app (@Scale.legal_pow G 2 q38) (Plot.app q44 (Plot.app (lF q38) q40)) :); have q46 := (Plot.app (@Scale.legal_add G q38) (Plot.app q41 q45) :); have q51 := (@legal_auto _ _ _
                             (Scale.instAllLegalR G) (2 * ravg fun t => Flag.d o (F t) ^ 2) q38 :); (Plot.app q46 q51 :)
                           have q53 := @legal_fun (NSA.Obj.El q4) (fun x => Scale.R G) (internalSpace Dyn) q28 (instLawElInternalSpaceDyn q4) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => 2 * Flag.d o (F i) ^ 2 + 2 * ravg
                             fun t => Flag.d o (F t) ^ 2) q52
                           have q54 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q4) ravg (instSummatorRElReval q34) (fun i => 2 * Flag.d o (F i) ^ 2 + 2 * ravg fun t => Flag.d o (F t) ^ 2) q53
                           have q55 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q35 q36 _ (@instSupportSupp q4 q34)
                           have q56 := @Scale.instIsStrictOrderedRingR G
                           exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q37 q54 True.intro q0)); intro; exact u _
    rw [ravg_add (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Scale.legal_mul J_1) (legal_auto 2 J_1)) (Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1))
      (legal_auto o J_1)) (Plot.app (lF J_1) ‹Plot x›)))) (by exact fun I_1 => plot_fun fun J_1 r x a => legal_auto (2 * ravg fun t => Flag.d o (F t) ^ 2) J_1),ravg_const,ravg_mul _
      (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (legal_auto o J_1)) (Plot.app (lF J_1) ‹Plot x›)))] at v
    linarith only [v]

  have a :
      ravg (fun z => S (F z)) ≤ₐ[c.d]
      b + K * (8 * ravg (fun x => variance (Y c.L x))) := by
    rw [←ravg_const (I:=SplitDeck c.L J A) (ravg (fun z => S (F z)))]
    (suffices q0 : ∀ (i : NSA.Obj.El (SplitDeck c.L J A)), AlmostLE (Clock.d c) (ravg fun z => S (F z)) (b + K * (8 * variance (Y c.L i))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ qi7 qi8
        let q3 := SplitDeck c.L J A
        have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q6 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi2) (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q7 := @instHFiniteArr _ _ (instHFiniteHFin (2 ^ c.L)) q6
        have q8 := @instHFiniteProdObj _ _ q7 (@instHFiniteOfTestable _ qi3)
        have q9 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi1) q8
        have q10 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
        have q11 := @instNonemptyElArr (HFin (2 ^ c.L)) _ (@instNonemptyElProdObj _ _ qi5 q10)
        have q12 := @instNonemptyElProdObj _ _ qi4 (@instNonemptyElProdObj _ _ q11 qi6)
        have q14 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => @legal_auto _ _ _ (Scale.instAllLegalR G) (ravg fun z => S (F z)) q1
        have q15 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun z => S
          (F z)) q14
        have q16 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (@instHFiniteFixedOfFinite _ Bool.instFinite)
        have q17 := @instHFiniteArr _ _ (instHFiniteHFin (2 ^ c.L)) q6
        have q18 := @instHFiniteProdObj _ _ q17 (@instHFiniteOfTestable _ qi3)
        have q19 := @instHFiniteArr _ _ (instHFiniteHFin c.L) (@instHFiniteProdObj _ _ q16 q18)
        have q20 := @instNonemptyElArr (HFin (2 ^ c.L)) _ (@instNonemptyElProdObj _ _ qi5 q10)
        have q21 := @instNonemptyElProdObj _ _ (@instNonemptyElProdObj _ _ q10 q10) (@instNonemptyElProdObj _ _ q20 qi6)
        have q22 := @instNonemptyElArr (HFin c.L) _ q21
        let q23 := HDist.measure (HDist.unif q3)
        have q24 := @HMeasure.slim_of_testable _ q23 qi8
        have q25 := @instModMassMeasure q3 G (HDist.unif q3)
        have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q23) (fun i => ravg fun z => S (F z)) q15
        have q27 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q24) b rfl
        have q35 := @testable_prod _ _ qi1 (@testable_prod _ _ qi7 qi3)
        have q41 := fun (q28 : Probe) (q29 : NSA.Obj.El q28.obj → NSA.Obj.El q3) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q28 :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) (Seed (2 ^ c.L) I J A) q28 :); have q33 := (Plot.app (Plot.app (@legal_variance G kx C q28) q31) q32 :); have q36 := (@Plot.app _ _ _ _ _ _ _ _ q33 (fun (q34 : NSA.Obj.El q28.obj) => q35)
          (@plot_proof q28 _ (fun (q34 : NSA.Obj.El q28.obj) => q35)) :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ q36 (fun (q37 : NSA.Obj.El q28.obj) => q12) (@plot_proof q28 _ (fun (q37 : NSA.Obj.El q28.obj) => q12)) :);
          have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) c.L q28 :); (Plot.app q38 (Plot.app (Plot.app (ly q28) q39) q30) :)
        have q42 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance (Y c.L i)) q41
        have q43 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q23) (fun i => variance (Y c.L i)) q42
        have q44 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
        have q45 := Sums.add _ q27 (Sums.mul_left _ K (Sums.mul_left _ 8 q43))
        have q46 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
        have q47 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q24 q25 _ (@instSupportSupp q3 q23)
        have q48 := @Scale.instIsStrictOrderedRingR G
        have q49 := @instDisplayRElRexpectOfNat _ G _ q24
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ q26 q45 q46 q0)); intro; exact main _
  have pos := (factor_props c).1
  unfold factor at *
  have v1 := mul_le_mul_of_nonneg_left v0
    (show 0 ≤ G.res (Mix.rate^c.L) by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := Scale.res G (Mix.rate ^ c.L)
                                       have q3 := @Scale.instIsStrictOrderedRingR G
                                       let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                       let q6 := 32 * q2
                                       have q7 := Tropic.spot_intro q4 ({ base := 67, env := Tropic.fork q4 0 (fun h => q6) fun h => q2 }) 0 q6 67 rfl rfl
                                       have q8 := Tropic.spot_intro q4 ({ base := 67, env := Tropic.fork q4 0 (fun h => q6) fun h => q2 }) 1 q2 67 rfl rfl
                                       have q9 := Tropic.Op.scaleMul q4 32 q2 q6 1 32 rfl (Tropic.Op.castRow q4 32)
                                       have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q9)
                                       have q13 := fun (q11 : ¬Tropic.Good q4 true false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q6) pos (Tropic.Step.sign_cover _ _ q11)
                                       have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q7 (Classical.byContradiction q13)
                                       have q15 := Tropic.Lin.ofZero _ _ true q2 _ q10
                                       have q16 := Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.spot (Nat.pow 67 0)) q14
                                       have q17 := Tropic.checked q4 ({ base := 67, env := Tropic.fork q4 0 (fun h => q6) fun h => q2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.spot (Nat.pow 67 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 1)) 32)))) (Tropic.Pack.spot (Nat.pow 67 0))) (Tropic.Pack.swap (Tropic.Pack.times
                                         (Tropic.Pack.spot (Nat.pow 67 1)) 32))) 67 rfl rfl
                                       have q19 := fun (q1 : ¬0 ≤ q2) => Tropic.Lin.finish q4 ({ base := 67, env := Tropic.fork q4 0 (fun h => q6) fun h => q2 }) true q2 false (Tropic.Pack.spot (Nat.pow 67 1)) q8 (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 1)) 32)))) (Tropic.Pack.spot
                                         (Nat.pow 67 0))) q16 31 q17 q1
                                       exact Classical.byContradiction q19))
  have l := (scatter.trans (AlmostLE.of_le v1)).mul_left_nonneg kn km
  rw [mul_left_comm K] at a
  rw [show (32 * G.res (Mix.rate^c.L) * K) * ravg (fun z => o.d (F z)^2) =
    8 * (K * (G.res (Mix.rate^c.L) * (4 * ravg (fun z => o.d (F z)^2)))) by ring]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 qi6 _ qi7 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi2) (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q4 := @instHFiniteArr _ _ (instHFiniteHFin (2 ^ c.L)) q3
   have q5 := @instHFiniteProdObj _ _ q4 (@instHFiniteOfTestable _ qi3)
   have q6 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi1) q5
   have q7 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
   have q8 := @instNonemptyElArr (HFin (2 ^ c.L)) _ (@instNonemptyElProdObj _ _ qi5 q7)
   have q9 := @instNonemptyElProdObj _ _ qi4 (@instNonemptyElProdObj _ _ q8 qi6)
   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q12 := K * (Scale.res G (Mix.rate ^ c.L) * (4 * ravg fun z => Flag.d o (F z) ^ 2))
   let q13 := 8 * q12
   let q14 := b + q13
   have q16 := @Scale.instIsStrictOrderedRingR G
   let q17 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q16 }
   let q18 := (ravg fun z => S (F z)) - q14
   let q19 := max q18 0
   let q20 := Tropic.Step.zero q17
   let q21 := Tropic.Op.sub q17 q19 q20
   have q22 := @Scale.instSmallFixedOfFinite ⊥ _ Bool.instFinite
   have q23 := @testable_prod _ _ (@Scale.instTestableOfSmallBot _ q22) (@Scale.instTestableOfSmallBot _ q22)
   have q24 := @testable_prod _ _ q23 (@testable_prod _ _ qi7 qi3)
   have q25 := @instHFiniteArr _ _ (instHFiniteHFin c.L) (@instHFiniteOfTestable _ q24)
   have q26 := @instNonemptyElProdObj _ _ (@instNonemptyElProdObj _ _ q7 q7) (@instNonemptyElProdObj _ _ q8 qi6)
   have q27 := @instNonemptyElArr (HFin c.L) _ q26
   have q28 := @testable_prod _ _ qi1 (@testable_prod _ _ qi7 qi3)
   let q29 := max ((K * ravg fun x => variance (Y c.L x)) - q12) 0
   have q30 := Tropic.Op.scaleMul q17 8 q12 q13 1 8 rfl (Tropic.Op.castRow q17 8)
   let q31 := Tropic.Step.one q17
   have q32 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q33 := @instHFiniteArr _ _ (instHFiniteHFin c.L) (@instHFiniteProdObj _ _ q32 q5)
   let q34 := max ((ravg fun z => S (F z)) - (b + 8 * (K * ravg fun x => variance (Y c.L x)))) 0
   let q35 : (Tropic.Basis q17) := { base := 109, env := Tropic.fork q17 9 (Tropic.fork q17 4 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => q29) fun h => q31) (Tropic.fork q17 2 (fun h => q19) (Tropic.fork q17 3 (fun h => q21) fun h =>
                                       q13))) (Tropic.fork q17 6 (Tropic.fork q17 5 (fun h => q12) fun h => b) (Tropic.fork q17 7 (fun h => q14) (Tropic.fork q17 8 (fun h => q18) fun h => ravg fun z => S (F z))))) (Tropic.fork q17 14
     (Tropic.fork q17 11 (Tropic.fork q17 10 (fun h => Tropic.Op.sub q17 q19 q18) fun h => q20) (Tropic.fork q17 12 (fun h => 8 * (K * ravg fun x => variance (Y c.L x))) (Tropic.fork q17 13 (fun h => K * ravg fun x => variance (Y c.L x))
     fun h => b + 8 * (K * ravg fun x => variance (Y c.L x))))) (Tropic.fork q17 16 (Tropic.fork q17 15 (fun h => (ravg fun z => S (F z)) - (b + 8 * (K * ravg fun x => variance (Y c.L x)))) fun h => Tropic.Op.sub q17 q34 ((ravg fun z => S
     (F z)) - (b + 8 * (K * ravg fun x => variance (Y c.L x))))) (Tropic.fork q17 17 (fun h => q34) (Tropic.fork q17 18 (fun h => (K * ravg fun x => variance (Y c.L x)) - q12) fun h => Tropic.Op.sub q17 q29 ((K * ravg fun x => variance
     (Y c.L x)) - q12))))) }
   have q36 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q17 q35 4 q13 109 rfl rfl) _ _ (Tropic.spot_intro q17 q35 5 q12 109 rfl rfl) _ _ q30
   have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q17 q35 6 b 109 rfl rfl) _ _ (Tropic.spot_intro q17 q35 4 q13 109 rfl rfl) _ _ (Tropic.spot_intro q17 q35 7 q14 109 rfl rfl) rfl
   have q38 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzNeg _ _ _ q37)
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q17 q35 _ _ (@Tropic.spot_intro q17 q35 10 _ 109 rfl rfl) q18 _ (@Tropic.spot_intro q17 q35 8 q18 109 rfl rfl) q19 _ (@Tropic.spot_intro q17 q35 2 q19 109 rfl rfl)
     (@Tropic.Op.subRow q17 q19 q18)) _ (@Tropic.Lin.rzNeg q17 q35 _ (@Tropic.Lin.radd q17 q35 q21 _ (@Tropic.spot_intro q17 q35 3 q21 109 rfl rfl) q20 _ (@Tropic.spot_intro q17 q35 11 q20 109 rfl rfl) q19 _
     (@Tropic.spot_intro q17 q35 2 q19 109 rfl rfl) (@Tropic.Op.subRow q17 q19 q20)))
   have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q17 q35 _ (@Tropic.Lin.radd q17 q35 q18 _ (@Tropic.spot_intro q17 q35 8 q18 109 rfl rfl) q14 _ (Tropic.spot_intro q17 q35 7 q14 109 rfl rfl) _ _
     (@Tropic.spot_intro q17 q35 9 _ 109 rfl rfl) (@Tropic.Op.subRow q17 _ q14))) _ q39
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q17 q35 _ (@Tropic.Lin.rscale q17 q35 _ _ (@Tropic.spot_intro q17 q35 12 _ 109 rfl rfl) _ _ (@Tropic.spot_intro q17 q35 13 _ 109 rfl rfl) 1 8 (@Tropic.Op.scaleMul q17 _ _ _ 1 8 rfl
     (Tropic.Op.castRow q17 8)))) _ (@Tropic.Lin.rzPlus q17 q35 _ (@Tropic.Lin.radd q17 q35 b _ (Tropic.spot_intro q17 q35 6 b 109 rfl rfl) _ _ (@Tropic.spot_intro q17 q35 12 _ 109 rfl rfl) _ _
     (@Tropic.spot_intro q17 q35 14 _ 109 rfl rfl) rfl) _ (@Tropic.Lin.radd q17 q35 _ _ (@Tropic.spot_intro q17 q35 15 _ 109 rfl rfl) _ _ (@Tropic.spot_intro q17 q35 14 _ 109 rfl rfl) _ _ (@Tropic.spot_intro q17 q35 9 _ 109 rfl rfl)
     (@Tropic.Op.subRow q17 _ _)))
   have q42 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q17 q35 _ (@Tropic.Lin.radd q17 q35 _ _ (@Tropic.spot_intro q17 q35 19 _ 109 rfl rfl) _ _ (@Tropic.spot_intro q17 q35 18 _ 109 rfl rfl) q29 _
     (@Tropic.spot_intro q17 q35 0 q29 109 rfl rfl) (@Tropic.Op.subRow q17 q29 _))) 8
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q17 q35 _ (@Tropic.Lin.radd q17 q35 _ _ (@Tropic.spot_intro q17 q35 18 _ 109 rfl rfl) q12 _ (Tropic.spot_intro q17 q35 5 q12 109 rfl rfl) _ _
     (@Tropic.spot_intro q17 q35 13 _ 109 rfl rfl) (@Tropic.Op.subRow q17 _ q12)) 8) _ q42
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q17 q35 _ (@Tropic.Lin.radd q17 q35 _ _ (@Tropic.spot_intro q17 q35 16 _ 109 rfl rfl) _ _ (@Tropic.spot_intro q17 q35 15 _ 109 rfl rfl) q34 _
     (@Tropic.spot_intro q17 q35 17 q34 109 rfl rfl) (@Tropic.Op.subRow q17 q34 _))) _ q43
   have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q38 _ q40) _ (Tropic.Lin.rzPlus _ _ _ q41 _ q44)
   have q46 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q20)
   have q47 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q17 q35 11 q20 109 rfl rfl) q46
   let q50 := Tropic.Step.two q17
   have q51 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q17 q35 _ (@Tropic.Lin.radd q17 q35 q21 _ (@Tropic.spot_intro q17 q35 3 q21 109 rfl rfl) q20 _ (Tropic.spot_intro q17 q35 11 q20 109 rfl rfl) q19 _
     (Tropic.spot_intro q17 q35 2 q19 109 rfl rfl) (@Tropic.Op.subRow q17 q19 q20)))
   have q52 := Tropic.Lin.ofGood _ _ false q19 false _ _ (Tropic.spot_intro q17 q35 11 q20 109 rfl rfl) rfl
   let q56 := Scale.res G (hnatCast (Clock.q c))
   have q58 := @Iff.mp _ (¬Tropic.Cmp q17 q56 q31 q29) (@Iff.refl _) l
   have q73 := @Iff.mp _ (¬Tropic.Cmp q17 q56 q31 q34) (@Iff.refl _) a
   have q74 := Tropic.checked q17 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 17))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 3))))))) 109 rfl rfl
   have q78 := Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro q17 q35 16 _ 109 rfl rfl) (@Tropic.Op.maxX q17 _ q20)
   have q82 := Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro q17 q35 19 _ 109 rfl rfl) (@Tropic.Op.maxX q17 _ q20)
   have q83 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 109 19)) q82 8
   have q93 := Tropic.checked q17 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 3))))))) 109 rfl rfl
   have q95 := fun (q1 : ¬AlmostLE (Clock.d c) (ravg fun z => S (F z)) q14) => have q57 := (fun (q55 : ¬Tropic.Cmp q17 q56 q31 q19) => q1 (@Iff.mpr _ _ (@Iff.refl _) q55) :); have q59 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q58) :); have q61 := (fun (q49 : ¬Tropic.Cmp q17 q50 q19 q21) => have q53 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q17 q35 3 q21 109 rfl rfl) q49 :);
     have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 109 11)) q52 (Tropic.Pack.spot (Nat.pow 109 3)) q53 :); (Tropic.Lin.finish q17 q35 false q19 false (Tropic.Pack.spot (Nat.pow 109 2))
     (Tropic.spot_intro q17 q35 2 q19 109 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 3)) (Tropic.Pack.spot (Nat.pow 109 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 109 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 11)) (Tropic.Pack.spot (Nat.pow 109 3)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q54) 0 (@Tropic.checked q17 q35 _ 109 rfl rfl) q59 :) :); have q63 := (fun
     (q48 : ¬Tropic.Good q17 false false (Tropic.Op.sub q17 q19 q18)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q59 (Tropic.Op.maxComp q17 q18 q20 q48) :); have q64 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q63) :); have q65 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q17 q35 10 _ 109 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 109 11)) q47 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 109 10))) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q45) _ q66 :); have q69 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q59 :);
     have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q35 1 q31 109 rfl rfl) _ _ (Tropic.spot_intro q17 q35 2 q19 109 rfl rfl) (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.rootMark q17 q56) :);
     have q76 := (fun (q68 : Tropic.Promo q17 true q21 q34) => have q70 := (Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) q69 :); have q72 := (Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.plus q17 q35 q56 _
     (@Tropic.Mag.weak q17 q35 q56 q50 q19 _ (Tropic.spot_intro q17 q35 2 q19 109 rfl rfl) q21 _ (Tropic.spot_intro q17 q35 3 q21 109 rfl rfl) (Classical.byContradiction q61) q59 (@Tropic.Mag.twoMark q17 q56)) _
     (@Tropic.Mag.weak q17 q35 q56 q50 q21 _ (Tropic.spot_intro q17 q35 3 q21 109 rfl rfl) q34 _ (Tropic.spot_intro q17 q35 17 q34 109 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q68) q69 (@Tropic.Mag.twoMark q17 q56))) :);
     have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q35 17 q34 109 rfl rfl) _ _ (Tropic.spot_intro q17 q35 1 q31 109 rfl rfl) q73 q70 _ q72 q74 :); (Tropic.Mag.finish _ _ q75 :) :);
     have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q35 17 q34 109 rfl rfl) q76 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 17))) q77 (Tropic.Pack.spot
     (Nat.pow 109 16)) q78 :); have q88 := (fun (q85 : Tropic.Good q17 true true q21) => have q86 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxY q17 q18 q20) q85 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q61) q59 q86 :) :); have q90 := (fun (q15 : ¬Tropic.Promo q17 true q21 q29) => have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q17 q35 0 q29 109 rfl rfl) q15 :);
     have q81 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 0))) q80 8 :); have q84 := (Tropic.Lin.plus _ _ _ _ _ q79 _ (Tropic.Lin.plus _ _ _ _ _ q81 _ q83) :); (Tropic.Lin.finish q17 q35 true q21 true
     (Tropic.Pack.spot (Nat.pow 109 3)) (@Tropic.spot_intro q17 _ 3 q21 109 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 109 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 109 5)) 8))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 6)) (Tropic.Pack.spot (Nat.pow 109 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 8)) (Tropic.Pack.spot (Nat.pow 109 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 109 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 10)) (Tropic.Pack.spot (Nat.pow 109 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 2)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 3)) (Tropic.Pack.spot (Nat.pow 109 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 2)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 109 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 109 13)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 109 6)) (Tropic.Pack.spot (Nat.pow 109 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 15)) (Tropic.Pack.spot (Nat.pow 109 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 16)) (Tropic.Pack.spot (Nat.pow 109 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 109 17))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 18)) (Tropic.Pack.spot (Nat.pow 109 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 109 13)))) 8) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 19)) (Tropic.Pack.spot (Nat.pow 109 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 0))))) 8)))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 109 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 17))) (Tropic.Pack.spot
     (Nat.pow 109 16))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 109 0))) 8) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 109 19)) 8)))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q84) 0
     (@Tropic.checked q17 q35 _ 109 rfl rfl) q88 :) :); have q91 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90) :); have q92 := (Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.plus q17 q35 q56 _
     (@Tropic.Mag.weak q17 q35 q56 q50 q19 _ (Tropic.spot_intro q17 q35 2 q19 109 rfl rfl) q21 _ (Tropic.spot_intro q17 q35 3 q21 109 rfl rfl) (Classical.byContradiction q61) q59 (@Tropic.Mag.twoMark q17 q56)) _
     (@Tropic.Mag.weak q17 q35 q56 q50 q21 _ (Tropic.spot_intro q17 q35 3 q21 109 rfl rfl) q29 _ (Tropic.spot_intro q17 q35 0 q29 109 rfl rfl) q91 q69 (@Tropic.Mag.twoMark q17 q56))) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q17 q35 0 q29 109 rfl rfl) _ _ (Tropic.spot_intro q17 q35 1 q31 109 rfl rfl) q58 (Tropic.Step.cmp_link _ q50 _ _ q91 q69) _ q92 q93 :); (Tropic.Mag.finish _ _ q94 :)
   exact Classical.byContradiction q95)

end OAI.NumberTheory.EllipticRank.SAM
