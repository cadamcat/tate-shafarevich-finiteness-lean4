-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Portal
public import OAI.NumberTheory.EllipticRank.Low.Amounts
public import OAI.NumberTheory.RankCircuits.HX.Join

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X : C.Obj} {x : D.Obj}
variable {t : Tune G L}
variable {I : NSA.Obj.{0}} [G.Small I] [L.Small I]

namespace Tune

theorem fix_sum_bridge (t : Tune G L) {F : I → G.R} {f : I → L.R} {g : I → ℝˢ}
    (hg : Legal g) (h : ∀ i, g i =ₐ[G.v] (F i).val) (k : ∀ i, g i =ₐ[L.v] (f i).val) :
    t.Fix (Scale.sum F) (Scale.sum f) := by
  have := L.small_hFinite I
  unfold Fix
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := Scale.R.val (Scale.sum F) - Scale.R.val (Scale.sum f)
   have q7 := Tropic.Op.subRow q4 (hsum g) (Scale.R.val (Scale.sum F))
   let q8 := Tropic.Step.one q4
   let q9 := Tropic.Step.cost q4 (Scale.v L)
   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q11 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hsum g - Scale.R.val (Scale.sum f)) fun h => q8) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => Scale.R.val
                                      (Scale.sum f)) fun h => Scale.R.val (Scale.sum F)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => hsum g - Scale.R.val (Scale.sum F)) (Tropic.fork q4 6 (fun h => hsum g) fun h => q9)) (Tropic.fork q4 8
     (fun h => Scale.v L) (Tropic.fork q4 9 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v L)))) }
   have q12 := Tropic.spot_intro q4 q11 5 (hsum g - Scale.R.val (Scale.sum F)) 13 rfl rfl
   have q13 := Tropic.spot_intro q4 q11 4 (Scale.R.val (Scale.sum F)) 13 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ (Tropic.spot_intro q4 q11 6 (hsum g) 13 rfl rfl) q7
   have q15 := Tropic.spot_intro q4 q11 0 (hsum g - Scale.R.val (Scale.sum f)) 13 rfl rfl
   have q16 := Tropic.spot_intro q4 q11 3 (Scale.R.val (Scale.sum f)) 13 rfl rfl
   have q17 := Tropic.Op.subRow q4 (hsum g) (Scale.R.val (Scale.sum f))
   have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ (Tropic.spot_intro q4 q11 6 (hsum g) 13 rfl rfl) q17
   have q19 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q18)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ q19
   have q24 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) q8 (hsum g - Scale.R.val (Scale.sum f))) (@Iff.refl _) (@Scale.sum_approx _ _ qi2 _ this _ hg k)
   have q26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl)
   have q27 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q26)
   have q28 := Tropic.spot_intro q4 q11 8 (Scale.v L) 13 rfl rfl
   have q32 := fun (q30 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q30)
   have q41 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.rscale q4 q11 _ _ (@Tropic.spot_intro q4 q11 9 _ 13 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
     (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 10 _ 13 rfl rfl) _ _ q28 _ _ (@Tropic.spot_intro q4 q11 9 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q42 := Tropic.spot_intro q4 q11 10 (Tropic.Op.sub q4 2 (Scale.v L)) 13 rfl rfl
   have q43 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v L))) (Tropic.Op.leSub q4 2 (Scale.v L)) (Scale.two_le L)
   have q46 := fun (q40 : ¬Tropic.Promo q4 true q8 (Scale.v L)) => have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q28 q40) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 10))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q42 q43) :); (Tropic.Lin.finish q4 q11 true q8 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 1
                                                                         (@Tropic.checked q4 q11 _ 13 rfl rfl) (Tropic.Step.pos_one q4) :)
   have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
   have q48 := Tropic.Step.cmp_link _ q5 _ _ q47 (Tropic.Step.cmp_z _ _ _ _ q24)
   have q49 := Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) (@le G L t) q48 (Tropic.Mag.rootMark q4 (Scale.v G))
   have q62 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q64 := fun (q1 : ¬AlmostEq (Scale.v L) (Scale.R.val (Scale.sum F)) (Scale.R.val (Scale.sum f))) => have q23 := (fun (q22 : ¬Tropic.Cmp q4 (Scale.v L) q8 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :);
     have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) :); have q54 := (fun (q21 : Tropic.Cmp q4 q5 q6 (hsum g - Scale.R.val (Scale.sum F))) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl) _ _ q12 q21 q25 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q38 := (fun (q29 : Tropic.Cmp q4 q5 q9 q8) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) q29 q32 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q34 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q27 _ q33) (@Tropic.checked q4 q11 _ 13 rfl rfl) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl)
     (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) q34 :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Scale.sum_approx I G qi1 F this g hg h)) (Tropic.Step.cmp_link _ _ _ _ q21 q25) _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) (@Tropic.checked q4 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :) :);
     have q39 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ _ q28 (Tropic.Step.cost_ub _ _ q38) q32 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q50 := (Tropic.Mag.plus _ _ _ _ q27 _
     (Tropic.Mag.plus _ _ _ _ q39 _ q49) :); have q51 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ q50 (@Tropic.checked q4 q11 _ 13 rfl rfl) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) q51 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _
     (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Scale.sum_approx I G qi1 F this g hg h)) (Tropic.Step.cmp_link _ _ _ _ q21 q25) _ (Tropic.Mag.plus _ _ _ _ q52 _ q36) (@Tropic.checked q4 q11 _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ q53 :) :); have q58 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (hsum g - Scale.R.val (Scale.sum f))) => have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q12 q54) (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q2) :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q20) _ q55 :);
     (Tropic.Lin.finish q4 q11 false q6 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q56 0 (@Tropic.checked q4 q11 _ 13 rfl rfl) q25 :) :); have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q25 :);
     have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q4 (Scale.v L)) :);
     have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl) _ _ q15 (Classical.byContradiction q58) q25 (Tropic.Mag.twoMark q4 (Scale.v L)) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _
     (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) q24 q59 _ (Tropic.Mag.plus _ _ _ _ q60 _ q61) q62 :); (Tropic.Mag.finish _ _ q63 :)
   exact Classical.byContradiction q64)

theorem fix_sum_res (t : Tune G L) {g : I → ℝˢ}
    (hg : Legal g) (h : ∀ i, L.Mod (g i)) :
    t.Fix (Scale.sum (fun i => G.res (g i))) (Scale.sum (fun i => L.res (g i))) :=
  t.fix_sum_bridge hg (fun i => by (set_option backward.isDefEq.respectTransparency false in
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    let q5 := Tropic.Step.one q4
                                    let q9 := Tropic.Step.cost q4 (Scale.v L)
                                    have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q11 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v L)) (Tropic.fork q4 3 (fun h => g i)
                                      (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v L))) }) 1 q5 11 rfl rfl
                                    have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
                                    let q14 := Tropic.Step.two q4
                                    have q17 := fun (q15 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q15)
                                    have q19 := Tropic.Mag.ofUnit q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v L)) (Tropic.fork q4 3 (fun h => g i)
                                      (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v L))) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q12
                                    have q24 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v L)) (Tropic.fork q4 3 (fun h => g i)
                                      (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v L))) }) 0 q9 11 rfl rfl
                                    have q25 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v L)) (Tropic.fork q4 3 (fun h => g i)
                                      (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v L))) }) 2 (Scale.v L) 11 rfl rfl
                                    have q28 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q5 _ q11 1 2 (@Tropic.Op.castRow q4 2)) _
                                      (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ q25 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                    have q29 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v L)) (Tropic.fork q4 3 (fun h => g i)
                                      (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v L))) }) 5 (Tropic.Op.sub q4 2 (Scale.v L)) 11 rfl rfl
                                    have q30 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v L))) (Tropic.Op.leSub q4 2 (Scale.v L)) (Scale.two_le L)
                                    have q33 := fun (q27 : ¬Tropic.Promo q4 true q5 (Scale.v L)) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q25 q27)
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q29 q30) :);
                                      (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v L)) (Tropic.fork q4 3 (fun h => g i) (Tropic.fork q4 4
                                         (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v L))) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                         (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                         (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 1 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                    have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33)
                                    have q38 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v L)) (Tropic.fork q4 3 (fun h => g i)
                                      (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v L))) }) 3 (g i) 11 rfl rfl
                                    have q41 := fun (q1 : ¬AlmostEq (Scale.v G) (g i) (Scale.R.val (Scale.res G (g i)))) => have q7 := (fun (q2 : Tropic.Cmp q4 (Scale.v G) (g i) q5) => q1 (@Tropic.Op.impApp _ _
                                      (@Scale.res_approx G _) q2) :); have q8 := (Tropic.Step.cmp_link q4 (Scale.v L) (g i) q5 (h i) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q23 := (fun (q13 : Tropic.Cmp q4 q14 q9 q5) =>
                                      have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q9 11 rfl rfl) _ _ q11 q13 q17 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q20 := (Tropic.Mag.forceMark _ _ _ _ _
                                      (@Tropic.spot_intro q4 _ 0 q9 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q19 _ q18) (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q11 (h i) (Tropic.Step.cmp_z _ _ _ _ q7) q20 :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) q7 q8 _ q21
                                      (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :) :); have q26 := (Tropic.Mag.weak _ _ _ q14 _ _ q24 _ _ q25 (Tropic.Step.cost_ub _ _ q23) q17 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                      have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ q11 (@le G L t) (Tropic.Step.cmp_link _ q14 _ _ q34 q8) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q36 := (Tropic.Mag.plus _ _ _ _ q26 _ q35 :);
                                      have q37 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q19 _ q36) (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                                      have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ q11 (h i) (Tropic.Step.cmp_z _ _ _ _ q7) q37 :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _
                                      (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) q7 q8 _ q39 (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :)
                                    exact Classical.byContradiction q41)) (fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                                                        have q2 := Tropic.Op.impApp _ _ (@Scale.res_approx L (g i)) (h i)
                                                                                        have q3 := fun (q1 : ¬AlmostEq (Scale.v L) (g i) (Scale.R.val (Scale.res L (g i)))) => q1 q2
                                                                                        exact Classical.byContradiction q3))

theorem fix_sum {F : I → G.R} {f : I → L.R} (hF : Legal F)
    (h : ∀ i, t.Fix (F i) (f i)) : t.Fix (Scale.sum F) (Scale.sum f) := by
  obtain ⟨g,hg,k⟩ := Legal.liftRes hF
  unfold Fix at h
  subst F
  exact t.fix_sum_bridge (g := fun i => g i) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_ieval_const g J) a)
    (fun i => by (set_option backward.isDefEq.respectTransparency false in
                  have q2 := Tropic.Op.impApp _ _ (@Scale.res_approx G (ieval g i)) (hg i)
                  have q3 := fun (q1 : ¬AlmostEq (Scale.v G) (ieval g i) (Scale.R.val (Scale.res G (ieval g i)))) => q1 q2
                  exact Classical.byContradiction q3)) (fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := ieval g i
                                                                     have q3 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (hg i)
                                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                     let q6 := Tropic.Step.one q5
                                                                     let q7 := Scale.R.val (Scale.res G q2)
                                                                     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (q2 - q7)) (@Iff.refl _) q3
                                                                     let q10 := Tropic.Step.two q5
                                                                     let q11 := q2 - Scale.R.val (f i)
                                                                     let q12 := Tropic.Step.cost q5 (Scale.v L)
                                                                     have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     let q14 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v L)
                                                                                                        (Tropic.fork q5 3 (fun h => q2 - q7) fun h => q11))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Scale.R.val (f i)) (Tropic.fork q5 6
                                                                       (fun h => q2) fun h => q7 - Scale.R.val (f i))) (Tropic.fork q5 8 (fun h => q7) (Tropic.fork q5 9 (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v L)))) }
                                                                     have q15 := Tropic.spot_intro q5 q14 7 (q7 - Scale.R.val (f i)) 13 rfl rfl
                                                                     have q16 := Tropic.spot_intro q5 q14 5 (Scale.R.val (f i)) 13 rfl rfl
                                                                     have q17 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ (Tropic.spot_intro q5 q14 8 q7 13 rfl rfl) (Tropic.Op.subRow q5 q7 (Scale.R.val (f i)))
                                                                     have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 3 _ 13 rfl rfl) q7 _ (Tropic.spot_intro q5 q14 8 q7 13 rfl rfl) q2 _
                                                                       (@Tropic.spot_intro q5 q14 6 q2 13 rfl rfl) (@Tropic.Op.subRow q5 q2 q7))
                                                                     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                                                                     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ q11 _ (@Tropic.spot_intro q5 _ 4 q11 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 13 rfl rfl) q2 _
                                                                       (@Tropic.spot_intro q5 _ 6 q2 13 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _ q19
                                                                     have q22 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v L) q6 (q7 - Scale.R.val (f i))) (@Iff.refl _) (h i)
                                                                     have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl)
                                                                     have q35 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q34)
                                                                     have q36 := Tropic.spot_intro q5 q14 2 (Scale.v L) 13 rfl rfl
                                                                     have q40 := fun (q38 : Tropic.Good q5 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
                                                                     have q49 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _ (@Tropic.spot_intro q5 q14 9 _ 13 rfl rfl) q6 _
                                                                       (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 10 _ 13 rfl rfl) _ _ q36 _ _
                                                                       (@Tropic.spot_intro q5 q14 9 _ 13 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                                     have q50 := Tropic.spot_intro q5 q14 10 (Tropic.Op.sub q5 2 (Scale.v L)) 13 rfl rfl
                                                                     have q51 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v L))) (Tropic.Op.leSub q5 2 (Scale.v L)) (Scale.two_le L)
                                                                     have q54 := fun (q48 : ¬Tropic.Promo q5 true q6 (Scale.v L)) => have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))
                                                                       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q50 q51) :);
                                                                       (Tropic.Lin.finish q5 q14 true q6 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) 1
                                                                          (@Tropic.checked q5 q14 _ 13 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                                     have q55 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54)
                                                                     have q56 := Tropic.Step.cmp_link _ q10 _ _ q55 (@Tropic.Step.cmp_z q5 _ q6 _ q22)
                                                                     have q57 := Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) (@le G L t) q56 (Tropic.Mag.rootMark q5 (Scale.v G))
                                                                     have q63 := fun (q1 : ¬AlmostEq (Scale.v L) q2 (Scale.R.val (f i))) => have q24 := (fun (q23 : ¬Tropic.Cmp q5 (Scale.v L) q6 q11) => q1 (@Iff.mpr _ _
                                                                       (@Iff.refl _) q23) :); have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (@Tropic.Step.cmp_z q5 _ q6 _ q22) :); have q27 := (fun
                                                                       (q21 : Tropic.Cmp q5 q10 q11 (q7 - Scale.R.val (f i))) => have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) q22
                                                                       (Tropic.Step.cmp_link _ _ _ _ q21 q25) _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ _ q6 _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) q11 _
                                                                       (@Tropic.spot_intro q5 q14 4 q11 13 rfl rfl) (Classical.byContradiction q24) (@Tropic.Step.cmp_z q5 _ q6 _ q22) (@Tropic.Mag.rootMark q5 _)) _
                                                                       (@Tropic.Mag.weak q5 q14 _ q10 q11 _ (@Tropic.spot_intro q5 q14 4 q11 13 rfl rfl) _ _ q15 q21 q25 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q14 _ 13 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ q26 :) :); have q32 := (fun (q9 : ¬Tropic.Cmp q5 q10 q11 (q2 - q7)) => have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                       (@Tropic.spot_intro q5 q14 3 _ 13 rfl rfl) q9 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 7))
                                                                       (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q27) (Tropic.Pack.spot (Nat.pow 13 3)) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _
                                                                       (Tropic.Lin.ofZero _ _ false q11 _ q20) _ q29 :); (Tropic.Lin.finish q5 q14 false q11 false (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro q5 _ 4 q11 13 rfl rfl)
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot
                                                                       (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                                                                       (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot
                                                                       (Nat.pow 13 3)))) q30 0 (@Tropic.checked q5 q14 _ 13 rfl rfl) q25 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q25 :);
                                                                       have q46 := (fun (q37 : Tropic.Cmp q5 q10 q12 q6) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q12 13 rfl rfl) _ _
                                                                       (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) q37 q40 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                       (Tropic.spot_intro q5 q14 0 q12 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q41) (@Tropic.checked q5 q14 _ 13 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q11 13 rfl rfl) (Classical.byContradiction q24) (@Tropic.Step.cmp_z q5 _ q6 _ q22) q42 :);
                                                                       have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.weak q5 q14 _ q10 q11 _ (Tropic.spot_intro q5 q14 4 q11 13 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q5 q14 3 _ 13 rfl rfl) (Classical.byContradiction q32) q25 (Tropic.Mag.twoMark q5 (Scale.v G))) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (@Tropic.spot_intro q5 q14 3 _ 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) q8 q33 _ q44 (@Tropic.checked q5 q14 _ 13 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q14 0 q12 13 rfl rfl) _ _ q36 (Tropic.Step.cost_ub _ _ q46) q40
                                                                       (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q58 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q47 _ q57) :); have q59 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                       (Tropic.spot_intro q5 q14 0 q12 13 rfl rfl) _ q58 (@Tropic.checked q5 q14 _ 13 rfl rfl) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q11 13 rfl rfl) (Classical.byContradiction q24) (@Tropic.Step.cmp_z q5 _ q6 _ q22) q59 :);
                                                                       have q61 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.weak q5 q14 _ q10 q11 _ (Tropic.spot_intro q5 q14 4 q11 13 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q5 q14 3 _ 13 rfl rfl) (Classical.byContradiction q32) q25 (Tropic.Mag.twoMark q5 (Scale.v G))) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q8 q33 _ q61 (@Tropic.checked q5 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :)
                                                                     exact Classical.byContradiction q63))

end Tune

namespace Portal
variable {a : Portal t X x}

theorem meet {U : I → X.Sub} {u : I → x.Sub}
    (h : ∀ i, a.Matches (U i) (u i)) (hU : Legal U) (hu : Legal u) :
    a.Matches (⋀ₕ i, U i) (⋀ₕ i, u i) := by
  have lc : Legal (fun i => t.cell (U i)) := by unfold Tune.cell; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_pi J) (legal_auto t.idx J)) (plot_proof fun i => t.small)) (plot_fun
                                                  fun J_1 r x a => legal_auto X J_1)) (plot_fun fun J_1 r x_1 a_1 => Plot.app (hU J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
  have eqn : t.cell (⋀ₕ i, U i) = ⋀ₕ i, t.cell (U i) := by
    ext p
    rw [HX.Obj.Sub.mem_meet (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (lc J) a)]
    (suffices q0 : (∀ (i : NSA.Obj.El t.idx) (i_1 : NSA.Obj.El I), Obj.Sub.contains (U i_1) (Obj.El.eval p i)) ↔ ∀ (i : NSA.Obj.El I) (i_1 : NSA.Obj.El t.idx), Obj.Sub.contains (U i) (Obj.El.eval p i_1) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El t.idx) (q5 : Plot q4) => @legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q2 :);
          (@plot_fun q1 (fun i => NSA.Obj.El t.idx) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G kx C) (@zoneSpace G kx C))) (fun i =>
             instLawElInternalSpaceDyn t.idx) (fun i x => Obj.instLawProdInternalSpaceDynZoneSpace) (fun i x => X) q7 :)
        have q10 := @_root_.id ((Legal fun (x : NSA.Obj.El t.idx) => X)) q9
        have q19 := fun (q11 : Probe) => have q17 := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q11.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El t.idx) (q15 : Plot q14) => @legal_auto _ _ _ (@Obj.Sub.instAllLegal G kx C X)
          (Obj.Sub.meet fun i => U i) q12 :); (@plot_fun q11 (fun i => NSA.Obj.El t.idx) (fun i x => Obj.Sub X) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn t.idx) (fun i x => Obj.Sub.instLawZoneSpace) (fun i x =>
                                                 Obj.Sub.meet fun i => U i) q17 :)
        have q20 := @_root_.id ((Legal fun (x : NSA.Obj.El t.idx) => Obj.Sub.meet fun (i : NSA.Obj.El I) => U i)) q19
        have q21 := @Obj.Sub.mem_pi _ _ _ _ _ (@Tune.small G L t) _ _ (@Tune.small (Obs.q (G := G) ⊤) L t) p q10 q20
        have q24 := @_root_.id ((Legal U)) (fun (q23 : Probe) => hU q23)
        have q25 := @Tune.small G L t
        have q27 := fun (q22 : NSA.Obj.El t.idx) => have q26 := (@Obj.Sub.mem_meet _ _ _ ⊤ _ qi1 _ _ qi1 (Obj.El.eval p q22) q24 :); (propext q26 :)
        have q28 := @congrArg _ (Prop → Prop) (Obj.Sub.contains (Tune.cell t (Obj.Sub.meet fun i => U i)) p) _ Iff (Eq.trans (propext q21) (forall_congr q27))
        have q41 := fun (q29 : NSA.Obj.El I) => have q38 := (fun (q30 : Probe) => have q36 := (fun (q31 : Probe) (q32 : NSA.Obj.El (Arr q31.obj q30.obj)) (q33 : NSA.Obj.El q31.obj → NSA.Obj.El t.idx) (q34 : Plot q33) => @legal_auto _ _ _
          (@Obj.Sub.instAllLegal G kx C X) (U q29) q31 :); (@plot_fun q30 (fun i => NSA.Obj.El t.idx) (fun i x => Obj.Sub X) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn t.idx) (fun i x => Obj.Sub.instLawZoneSpace)
          (fun i x => U q29) q36 :) :); have q39 := (@_root_.id ((Legal fun (x : NSA.Obj.El t.idx) => U q29)) q38 :); have q40 := (@Obj.Sub.mem_pi _ _ _ _ _ q25 _ _ (@Tune.small (Obs.q (G := G) ⊤) L t) p q10 q39 :); (propext q40 :)
        have q42 := @congr _ _ _ _ (∀ (i : NSA.Obj.El I), Obj.Sub.contains (Tune.cell t (U i)) p) _ q28 (forall_congr q41)
        exact Eq.mpr (_root_.id q42) q0))
    exact forall_comm
  intro p
  rw [eqn, HX.Obj.Sub.mem_meet (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (lc J) a), HX.Obj.Sub.mem_meet (hU := by exact fun I => hu I)]
  exact forall_congr' fun i => h i p

variable {Y : I → C.Obj} {y : I → D.Obj}
variable {b : ∀ i, Portal t (Y i) (y i)}

theorem pi_ker {F : ∀ i, X ⟶ₕ Y i} {f : ∀ i, x ⟶ₕ y i}
    (h : ∀ i, a.Maps (b i) (F i) (f i)) (hY : Legal Y) (hy : Legal y)
    (hF : Legal F) (hf : Legal f) :
    a.Matches (Hom.pi F).ker (Hom.pi f).ker := by
  rw [Hom.ker_pi (hA := by exact fun I => hY I) (hf := by exact fun I => hF I), Hom.ker_pi (hA := by exact fun I => hy I) (hf := by exact fun I => hf I)]
  exact meet (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Hom.legal_ker J) (legal_auto X J)) (Plot.app (hY J) a)) (Plot.app (hF J) a))
    (hu := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Hom.legal_ker J) (legal_auto x J)) (Plot.app (hy J) a)) (Plot.app (hf J) a)) (fun i => (h i).ker)

theorem pi_rank {F : ∀ i, X ⟶ₕ Y i} {f : ∀ i, x ⟶ₕ y i}
    (h : ∀ i, a.Maps (b i) (F i) (f i)) (hY : Legal Y) (hy : Legal y)
    (hF : Legal F) (hf : Legal f) :
    t.Span (Hom.pi F).range.dim (Hom.pi f).range.dim := by
  have e := a.dim.sub (pi_ker (hY := by exact fun I => hY I) (hy := by exact fun I => hy I) (hF := by exact fun I => hF I) (hf := by exact fun I => hf I) h).dim
  rwa [← (Hom.pi F).dim_ker_add_range, ← (Hom.pi f).dim_ker_add_range,
    add_sub_cancel_left, add_sub_cancel_left] at e
