-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.SAM.Ray

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open scoped Clock
variable {c : Clock G} {P : ℝˢ} {I : NSA.Obj.{0}}

structure OK (c : Clock G) (P : ℝˢ) : Prop where
  low : 2 ≤ P
  mod : P ≼ₐ[(c.q : ℝˢ)] 1

theorem OK.modG (v : OK c P) : G.Mod P := by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                              let q4 := Tropic.Step.one q3
                                              have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (Clock.q c)) (Scale.v G) q4) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                              have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                P) }) 1 (Scale.v G) 7 rfl rfl
                                              have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                P) }) 2 (Tropic.Step.cost q3 (Scale.v G)) 7 rfl rfl
                                              have q9 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (hnatCast (Clock.q c)) (Scale.v G))
                                              have q10 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q7 _ _ q8 (Tropic.Step.cost_lb q3 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q6) q9
                                              have q11 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ (@Tropic.Mag.rootMark q3 _))) _ q10
                                              have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl))) _ q11
                                              have q13 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                P) }) 0 q4 7 rfl rfl
                                              have q14 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                P) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                              have q16 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                P) }) 3 P 7 rfl rfl
                                              have q17 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (hnatCast (Clock.q c)) (Scale.v G))
                                              have q19 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                P) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                              have q22 := fun (q1 : ¬Scale.Mod G P) => have q5 := (Tropic.Step.cmp_link q3 (hnatCast (Clock.q c)) P q4 (mod v) (Tropic.Step.cmp_z q3 (Scale.v G) P q4 q1) :);
                                                have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q7 q6 q5 _ q12 q14 :); have q18 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q13 (mod v) (Tropic.Step.cmp_z q3 (Scale.v G) P q4 q1)
                                                (Tropic.Mag.leftMark _ _ _ _ q17) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q16 q1 q5 _ q18 q19 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q15 q20) :)
                                              exact Classical.byContradiction q22)

theorem OK.res (v : OK c P) : 2 ≤ G.res P ∧ G.res P ≼ₐ[c.d] 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast (Clock.q c)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q10 := fun (q8 : Tropic.Good q6 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q8)
   have q11 := Tropic.Step.cmp_link q6 (Scale.v G) 2 q7 (@Scale.R.mod G 2) q10
   have q12 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (Scale.v G) q7) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
   let q13 := Tropic.Step.two q6
   let q14 := Scale.R.val (Scale.res G q3)
   let q15 := q3 - q14
   let q16 := Scale.R.val (Scale.res G P)
   let q17 := Tropic.Op.sub q6 2 q16
   let q18 := P - q16
   let q19 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => Tropic.Step.cost q6 q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3)
                                      fun h => Scale.v G) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => q14))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 8 (fun h => q16)
     fun h => P)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q17) fun h => 2) (Tropic.fork q6 12 (fun h => Tropic.Op.sub q6 2 P) fun h => q18))) }
   have q20 := Tropic.spot_intro q6 q19 4 (Scale.v G) 15 rfl rfl
   have q21 := Tropic.spot_intro q6 q19 5 (Tropic.Step.cost q6 (Scale.v G)) 15 rfl rfl
   have q22 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q3 (Scale.v G))
   have q23 := Tropic.Mag.weak _ _ _ q13 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q12) q22
   have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 15 rfl rfl) (@Tropic.Mag.rightMark q6 _ q3 _ (@Tropic.Mag.rootMark q6 _))) _ q23
   have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 15 rfl rfl))) _ q24
   have q26 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) 15 rfl rfl
   have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _ q20 q12 q11 _ q25 q26
   have q28 := Tropic.spot_intro q6 q19 2 (Tropic.Step.cost q6 q3) 15 rfl rfl
   have q29 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q3 q7) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
   have q30 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q6 q19 3 q3 15 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q29) q22
   have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q19 _ q3 _ (@Tropic.spot_intro q6 q19 2 _ 15 rfl rfl) (@Tropic.Mag.leftMark q6 _ q3 _ (@Tropic.Mag.rootMark q6 _))) _ q30
   have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.ofOne q6 q19 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl))) _ q31
   have q35 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 3 q3 15 rfl rfl) q4 q11 _ q32
     (@Tropic.checked q6 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q33) :)
   have q36 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q35)
   have q37 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q36
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q17 _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 11 _ 15 rfl rfl)
     (@Tropic.Op.subRow q6 _ q16))) _ (@Tropic.Lin.rzPlus q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 12 _ 15 rfl rfl) P _ (@Tropic.spot_intro q6 q19 9 P 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 11 _ 15 rfl rfl)
     (@Tropic.Op.subRow q6 _ P)) _ (@Tropic.Lin.radd q6 q19 q18 _ (@Tropic.spot_intro q6 q19 13 q18 15 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) P _ (@Tropic.spot_intro q6 q19 9 P 15 rfl rfl) (@Tropic.Op.subRow q6 P q16)))
   have q43 := Tropic.spot_intro q6 q19 12 (Tropic.Op.sub q6 2 P) 15 rfl rfl
   have q44 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 P)) (Tropic.Op.leSub q6 2 P) (low v)
   have q48 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 11 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) 1 2 (Tropic.Op.castRow q6 2)) _
     (@Tropic.Lin.radd q6 q19 _ _ q43 P _ (Tropic.spot_intro q6 q19 9 P 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 11 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ P)))
   have q52 := fun (q47 : ¬Tropic.Promo q6 true q7 P) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 9 P 15 rfl rfl) q47 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 9))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q43 q44) :);
     (Tropic.Lin.finish q6 q19 true q7 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 11)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q50) 1 (@Tropic.checked q6 q19 _ 15 rfl rfl)
        (Tropic.Step.pos_one q6) :)
   have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
   have q54 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q3 (Scale.v G))
   have q55 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 9 P 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) (mod v) (Tropic.Step.cmp_link _ q13 _ _ q53 q11) (Tropic.Mag.leftMark _ _ _ _ q54)
   have q58 := fun (q46 : ¬Tropic.Cmp q6 (Scale.v G) P q7) => have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 9 P 15 rfl rfl) q46 q11 _ q55
     (@Tropic.checked q6 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q56) :)
   have q59 := Tropic.Op.impApp _ _ (@Scale.res_approx G P) (Classical.byContradiction q58)
   have q60 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q18) (@Iff.refl _) q59
   let q63 := @Scale.R.val G 2
   have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 11 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) 1 2 (Tropic.Op.castRow q6 2))) _
     (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q17 _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 11 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q16)))
   have q76 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 11 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) 1 2 (Tropic.Op.castRow q6 2)) _
     (@Tropic.Lin.radd q6 q19 q17 _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 11 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q16)))
   have q100 := fun (q78 : Tropic.Promo q6 true q7 q17) => have q81 := (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.promo_cmp _ _ _ _ q78) q11 :); have q86 := (fun (q84 : q63 = q16) => Tropic.Step.cmp_link _ q13 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q78) q11 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q16) q84) :); have q87 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 2 (Scale.res G P)) (Iff.mpr (Iff.refl (¬q63 = q16)) q86) :); have q89 := (fun
     (q83 : ¬Tropic.Cmp q6 (Scale.v G) q7 q17) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q63 - q16)) (@Iff.refl _) q87 (@Iff.mpr _ _ (@Iff.refl _) q83) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _
     (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) (Classical.byContradiction q89) q11 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q93 := (fun (q80 : Tropic.Promo q6 true q17 q18) => have q82 := (Tropic.Step.cmp_link _ q13 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q80) q81 :); have q91 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 13 q18 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q80) q81
     (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 13 q18 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q60 q82 _ (Tropic.Mag.plus _ _ _ _ q90 _ q91)
     (@Tropic.checked q6 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 13 q18 15 rfl rfl) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q43 q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q42) _ q95 :);
     have q98 := (fun (q79 : ¬Tropic.Good q6 true true q17) => Tropic.Lin.finish q6 q19 true q17 true (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) q96 0 (@Tropic.checked q6 q19 _ 15 rfl rfl) q79 :);
     (Tropic.Step.promo_sign _ _ _ _ q78 (Classical.byContradiction q98) :)
   have q101 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) q100
   have q104 := fun (q75 : ¬Tropic.Promo q6 true q7 q16) => have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) q75 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 8))) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q101 :); (Tropic.Lin.finish q6 q19 true q7 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 15 10))))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q102) 1 (@Tropic.checked q6 q19 _ 15 rfl rfl) (Tropic.Step.pos_one q6) :)
   have q105 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q104)
   have q108 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q104)
   have q146 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q19 7 _ 15 rfl rfl) (Tropic.Mag.rootMark q6 q14)
   have q149 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl)
   have q150 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q149)
   have q151 := Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q29)
   have q168 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q19 11 2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
   have q169 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 11 2 15 rfl rfl) (Tropic.Op.subRow q6 2 q16)
   have q170 := Tropic.Lin.rzPlus _ _ _ q169 _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q18 _ (Tropic.spot_intro q6 q19 13 q18 15 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) P _
     (Tropic.spot_intro q6 q19 9 P 15 rfl rfl) (@Tropic.Op.subRow q6 P q16)))
   have q171 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q168 _ q170)
   have q174 := fun (q172 : ¬Tropic.Good q6 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q172)
   have q175 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) (Classical.byContradiction q174)
   have q176 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q175 2
   have q208 := fun (q206 : Tropic.Good q6 true true q3) => have q207 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (Clock.q c)) q206 :); (Tropic.Step.cmp_z _ _ _ _ q29 q207 :)
   have q214 := fun (q1 : ¬(2 ≤ Scale.res G P ∧ Grow (Clock.d c) (Scale.res G P) 1)) => have q111 := (fun (q61 : Tropic.Good q6 false false q17) => have q64 := (@Iff.mpr (q63 ≤ q16) (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 2 q16)
     (Tropic.Step.of_zero _ _ true q61) :); have q67 := (fun (q62 : Tropic.Cmp q6 q14 q16 q7) => have q65 := (@Iff.mpr _ (Tropic.Cmp q6 q14 q16 q7) (@RTrop.grow G (Clock.d c) (Scale.res G P) 1) q62 :); have q66 := (And.intro (Iff.mpr
     (@RTrop.le G 2 (Scale.res G P)) q64) q65 :); (q1 q66 :) :); have q72 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) (Tropic.Step.of_zero _ _ false q61) :); have q107 := (fun
     (q68 : ¬Tropic.Cmp q6 q13 q16 q7) => have q70 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q68 :); have q71 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 1))) q70 2 :); have q73 := (Tropic.Lin.plus _ _ _ _ _ q71 (Tropic.Pack.spot (Nat.pow 15 10)) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q69) _ q73 :);
     (Tropic.Lin.finish q6 q19 true q16 true (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 15 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 10)))) q74 0
     (@Tropic.checked q6 q19 _ 15 rfl rfl) q105 :) :); have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) (Classical.byContradiction q107)
     (Tropic.Step.cmp_link _ q13 _ _ q108 q11) (Tropic.Mag.twoMark q6 q14) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) q67 q11 _ q109
     (@Tropic.checked q6 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :) :); have q130 := (fun (q114 : q63 = q16) => have q116 := (@Iff.mp (q63 = q16) (Tropic.Good q6 false false q17) (Tropic.Op.eqSub q6 2 q16) q114 :);
     have q117 := (@Iff.mpr (q63 ≤ q16) (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 2 q16) (Tropic.Step.of_zero _ _ true q116) :); have q119 := (fun (q115 : Tropic.Cmp q6 q14 q16 q7) => have q118 := (And.intro (Iff.mpr (@RTrop.le G 2
     (Scale.res G P)) q117) (@Iff.mpr _ _ (@RTrop.grow G (Clock.d c) (Scale.res G P) 1) q115) :); (q1 q118 :) :); have q123 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl)
     (Tropic.Step.of_zero _ _ false q116) :); have q127 := (fun (q120 : ¬Tropic.Cmp q6 q13 q16 q7) => have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q120 :);
     have q122 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q121 2 :); have q124 := (Tropic.Lin.plus _ _ _ _ _ q122 (Tropic.Pack.spot (Nat.pow 15 10)) q123 :); have q125 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q16 _ q69) _ q124 :); (Tropic.Lin.finish q6 q19 true q16 true (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot
     (Nat.pow 15 10)))) q125 0 (@Tropic.checked q6 q19 _ 15 rfl rfl) q105 :) :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl)
     (Classical.byContradiction q127) (Tropic.Step.cmp_link _ q13 _ _ q108 q11) (Tropic.Mag.twoMark q6 q14) :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _
     (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) q119 q11 _ q128 (@Tropic.checked q6 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q129 :) :); have q131 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 2 (Scale.res G P)) (Iff.mpr (Iff.refl
     (¬q63 = q16)) q130) :); have q133 := (fun (q113 : ¬Tropic.Cmp q6 (Scale.v G) q7 q17) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q63 - q16)) (@Iff.refl _) q131 (@Iff.mpr _ _ (@Iff.refl _) q113) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) (Classical.byContradiction q133) q11 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q137 := (fun (q45 : Tropic.Promo q6 true q17 q18) =>
     have q112 := (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45) q111 :); have q135 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 13 q18 15 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q45) q111 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 13 q18 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q60 q112 _
     (Tropic.Mag.plus _ _ _ _ q134 _ q135) (@Tropic.checked q6 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q136 :) :); have q138 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 13 q18 15 rfl rfl) q137 :);
     have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q43 q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q138 :);
     have q140 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q42) _ q139 :); have q142 := (fun (q41 : ¬Tropic.Good q6 true true q17) => Tropic.Lin.finish q6 q19 true q17 true (Tropic.Pack.spot (Nat.pow 15 10))
     (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 13))))) q140 0 (@Tropic.checked q6 q19 _ 15 rfl rfl) q41 :); have q143 := (@Iff.mpr (q63 ≤ q16) (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 2 q16) (Classical.byContradiction q142) :);
     have q145 := (fun (q40 : Tropic.Cmp q6 q14 q16 q7) => have q144 := (And.intro (Iff.mpr (@RTrop.le G 2 (Scale.res G P)) q143) (@Iff.mpr _ _ (@RTrop.grow G (Clock.d c) (Scale.res G P) 1) q40) :); (q1 q144 :) :); have q158 := (fun
     (q156 : Tropic.Cmp q6 q13 q16 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q19 q14 q14 q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) q145 q11 _
     (@Tropic.Mag.weak q6 q19 q14 q13 q16 _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q156 (Tropic.Step.cmp_link _ q13 _ _ q108 q11) (Tropic.Mag.twoMark q6 q14))
     (@Tropic.checked q6 q19 _ 15 rfl rfl)) :); have q159 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q158 :); have q160 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 1))) q159 2 :); have q165 := (fun (q155 : ¬Tropic.Cmp q6 q13 q16 q17) => have q161 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) q155 :);
     have q162 := (Tropic.Lin.plus _ _ _ _ _ q160 (Tropic.Pack.spot (Nat.pow 15 10)) q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q69) _ q162 :); (Tropic.Lin.finish q6 q19 true q16 true
     (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 11)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 11)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 10)))) q163 0 (@Tropic.checked q6 q19 _ 15 rfl rfl) q105 :) :);
     have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) (Classical.byContradiction q165) (Tropic.Step.cmp_link _ q13 _ _ q108 q11)
     (Tropic.Mag.twoMark q6 q14) :); have q181 := (fun (q178 : Tropic.Promo q6 false q17 q18) => have q179 := (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.promo_cmp _ _ _ _ q178) q111 :); have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q19 13 q18 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q60 q179 _ (@Tropic.Mag.plus q6 q19 _ _ q134 _ (@Tropic.Mag.weak q6 q19 _ q13 q17 _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) q18 _
     (Tropic.spot_intro q6 q19 13 q18 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q178) q111 (Tropic.Mag.twoMark q6 (Scale.v G)))) (@Tropic.checked q6 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q180 :) :);
     have q182 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 13 q18 15 rfl rfl) q181 :); have q187 := (fun (q185 : Tropic.Good q6 true false q17) => Tropic.Lin.finish q6 q19 true q16 true (Tropic.Pack.spot (Nat.pow 15 8))
     (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 10)))) (@Tropic.Lin.plus q6 q19 _ q16 _ (Tropic.Lin.ofZero _ _ true q16 _ q69) _ (@Tropic.Lin.plus q6 q19 _ q16 _ q160 _
     (@Tropic.Lin.ofGood q6 q19 _ q16 _ q17 _ (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) q185))) 0 (@Tropic.checked q6 q19 _ 15 rfl rfl) q105 :); have q189 := (fun (q167 : ¬Tropic.Cmp q6 q13 q17 P) =>
     have q177 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 9 P 15 rfl rfl) q167 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q177 (Tropic.Pack.spot
     (Nat.pow 15 13)) q182 :); have q184 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q171 _ q176) _ q183 :); (Tropic.Lin.finish q6 q19 true q17 false (Tropic.Pack.spot (Nat.pow 15 10))
     (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.spot (Nat.pow 15 13)))) q184 0 (@Tropic.checked q6 q19 _ 15 rfl rfl) q187 :) :); have q190 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q19 10 q17 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 9 P 15 rfl rfl) (Classical.byContradiction q189) q111 (Tropic.Mag.twoMark q6 q14) :); have q193 := (fun (q148 : Tropic.Cmp q6 q13
     (Tropic.Step.cost q6 q3) q7) => have q152 := (Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q148 q151 (Tropic.Mag.twoMark q6 q14) :); have q153 := (Tropic.Mag.forceMark _ _ _ _ _ q28 _
     (Tropic.Mag.plus _ _ _ _ q150 _ q152) (@Tropic.checked q6 q19 _ 15 rfl rfl) :); have q154 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 9 P 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) (mod v)
     (Tropic.Step.cmp_link _ q13 _ _ q53 q11) q153 :); have q191 := (Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q166 _ q190) :); have q192 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _
     (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) q145 q11 _ q191 (@Tropic.checked q6 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q192 :) :); have q194 := (Tropic.Mag.weak _ _ _ q13 _ _ q28 _ _ (Tropic.spot_intro q6 q19 3 q3 15 rfl rfl)
     (Tropic.Step.cost_ub _ _ q193) q151 (Tropic.Mag.twoMark q6 q14) :); have q201 := (fun (q39 : Tropic.Promo q6 true q3 q14) => have q147 := (Tropic.Mag.plus _ _ _ _ q146 _ (@Tropic.Mag.weak q6 q19 q14 q13 q14 _
     (Tropic.spot_intro q6 q19 6 q14 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 7 _ 15 rfl rfl) (@Tropic.Step.cost_lb q6 q14) (@Tropic.Step.cmp_link q6 q13 q3 q14 (@Tropic.Step.promo_cmp q6 q3 q14 _ q39) (Tropic.Step.cmp_z _ _ _ _ q29))
     (Tropic.Mag.twoMark q6 q14)) :); have q195 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q6 q19 3 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 6 q14 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q39) (Tropic.Step.cmp_z _ _ _ _ q29)
     (Tropic.Mag.twoMark q6 q14) :); have q196 := (Tropic.Mag.plus _ _ _ _ q147 _ (Tropic.Mag.plus _ _ _ _ q194 _ q195) :); have q197 := (Tropic.Mag.forceMark _ _ _ _ _ q28 _ q196 (@Tropic.checked q6 q19 _ 15 rfl rfl) :);
     have q198 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 9 P 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) (mod v) (Tropic.Step.cmp_link _ q13 _ _ q53 q11) q197 :); have q199 := (Tropic.Mag.plus _ _ _ _ q198 _
     (Tropic.Mag.plus _ _ _ _ q166 _ q190) :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 8 q16 15 rfl rfl) q145 q11 _ q199
     (@Tropic.checked q6 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q200 :) :); have q202 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 6 q14 15 rfl rfl) q201 :); have q210 := (fun (q38 : ¬Tropic.Promo q6 true q3 q15) =>
     have q203 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q15 15 rfl rfl) q38 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q202 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 0))) q203 :); have q205 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q3 _ (@Tropic.Lin.radd q6 q19 q15 _ (@Tropic.spot_intro q6 q19 0 q15 15 rfl rfl) q14 _ (@Tropic.spot_intro q6 q19 6 q14 15 rfl rfl) q3 _
     (Tropic.spot_intro q6 q19 3 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q14))) _ q204 :); (Tropic.Lin.finish q6 q19 true q3 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q6 q19 3 q3 15 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q205 0 (@Tropic.checked q6 q19 _ 15 rfl rfl) q208 :) :); have q211 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q210) :);
     have q212 := (Tropic.Step.cmp_link _ q13 _ _ q211 (Tropic.Step.cmp_z _ _ _ _ q29) :); have q213 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q37 q212 _
     (@Tropic.Mag.plus q6 q19 _ _ (@Tropic.Mag.plus q6 q19 _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (Tropic.Mag.negUnit _ _ _ q149)) _ (@Tropic.Mag.scaleLB q6 q19 _ q3 _ q28)) _ (@Tropic.Mag.plus q6 q19 _ _
     (@Tropic.Mag.weak q6 q19 _ q13 _ _ q28 q3 _ (Tropic.spot_intro q6 q19 3 q3 15 rfl rfl) (Tropic.Step.cost_ub _ _ q193) q151 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q19 _ q13 q3 _
     (Tropic.spot_intro q6 q19 3 q3 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q19 0 q15 15 rfl rfl) q211 (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q6 (Scale.v G))))) (@Tropic.checked q6 q19 _ 15 rfl rfl) :);
     (Tropic.Mag.finish _ _ q213 :)
   exact Classical.byContradiction q214)

def initial (P : ℝˢ) := 10 * P^2

theorem OK.initial_room (v : OK c P) : Room c (initial P) := by
  refine ⟨?_,by (set_option backward.isDefEq.respectTransparency false in
                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                 let q5 := Tropic.Step.one q4
                 have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                 let q8 := Tropic.Mag.join q4 (hnatCast (Clock.S c)) (hnatCast (Clock.q c))
                 have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                 let q10 := 10 * P ^ 2
                 have q11 := Tropic.spot_intro q4 (({ base := 23, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => P)) (Tropic.fork q4 3 (fun h => P ^ 2) (Tropic.fork q4 4 (fun h => hnatCast
                   (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) } : (Tropic.Basis q4)) :) 0 q5 23 rfl rfl
                 have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
                 let q15 := Tropic.Step.two q4
                 have q16 := Tropic.Op.scaleMul q4 10 (P ^ 2 :) q10 1 10 rfl (Tropic.Op.castRow q4 10)
                 have q17 := Tropic.spot_intro q4 (({ base := 23, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => P)) (Tropic.fork q4 3 (fun h => P ^ 2) (Tropic.fork q4 4 (fun h => hnatCast
                   (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) } : (Tropic.Basis q4)) :) 1 q10 23 rfl rfl
                 have q18 := Tropic.spot_intro q4 (({ base := 23, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => P)) (Tropic.fork q4 3 (fun h => P ^ 2) (Tropic.fork q4 4 (fun h => hnatCast
                   (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) } : (Tropic.Basis q4)) :) 3 (P ^ 2 :) 23 rfl rfl
                 have q19 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q17 _ _ q18 _ _ q16)
                 have q27 := Tropic.spot_intro q4 (({ base := 23, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => P)) (Tropic.fork q4 3 (fun h => P ^ 2) (Tropic.fork q4 4 (fun h => hnatCast
                   (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) } : (Tropic.Basis q4)) :) 2 P 23 rfl rfl
                 have q32 := Tropic.checked q4 (({ base := 23, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => P)) (Tropic.fork q4 3 (fun h => P ^ 2) (Tropic.fork q4 4 (fun h => hnatCast
                   (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))))
                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 23 1))))))) 23 rfl rfl
                 have q34 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (hnatCast (Clock.S c)) q5) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                 have q35 := Tropic.spot_intro q4 (({ base := 23, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => P)) (Tropic.fork q4 3 (fun h => P ^ 2) (Tropic.fork q4 4 (fun h => hnatCast
                   (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) } : (Tropic.Basis q4)) :) 4 (hnatCast (Clock.S c)) 23 rfl rfl
                 have q36 := Tropic.spot_intro q4 (({ base := 23, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => P)) (Tropic.fork q4 3 (fun h => P ^ 2) (Tropic.fork q4 4 (fun h => hnatCast
                   (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) } : (Tropic.Basis q4)) :) 5 (Tropic.Step.cost q4 (hnatCast (Clock.S c))) 23 rfl rfl
                 have q37 := Tropic.Mag.weak _ _ _ q15 _ _ q35 _ _ q36 (Tropic.Step.cost_lb q4 (hnatCast (Clock.S c))) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q4 q8)
                 have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q8 _ _ (@Tropic.spot_intro q4 _ 5 _ 23 rfl rfl) (@Tropic.Mag.leftMark q4 q8 _ _ (@Tropic.Mag.rootMark q4 q8))) _ q37
                 have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q8 _ (Tropic.Mag.ofOne _ _ _ q11)) _ q38
                 have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q4 _ 4 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))) q7 _ q39 (@Tropic.checked q4 _ _ 23 rfl rfl)
                 have q42 := fun (q1 : ¬Grow (hnatCast (Clock.S c)) (initial P) 1) => have q22 := (Tropic.Step.cmp_z q4 (hnatCast (Clock.S c)) q10 q5 q1 :); have q24 := (fun (q14 : (¬Tropic.Cmp q4 q15 q10 (P ^ 2) :)) =>
                   have q20 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q18 q14) 10 :); have q21 := (Tropic.Lin.plus _ _ _ _ _
                   (Tropic.Lin.ofZero _ _ false q10 _ q19) _ q20 :); (Tropic.Lin.finish q4 (({ base := 23, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => P)) (Tropic.fork q4 3 (fun h =>
                   P ^ 2) (Tropic.fork q4 4 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) } : (Tropic.Basis q4)) :) false q10 true (Tropic.Pack.spot (Nat.pow 23 1))
                   (@Tropic.spot_intro q4 _ 1 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                   (Nat.pow 23 3)) 10)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 10)) q21 0 (@Tropic.checked q4 _ _ 23 rfl rfl) q22 :) :); have q26 := (fun (q13 : Tropic.Good q4 false false P) =>
                   Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q22 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 P _ 1 rfl) q13) :); have q28 := (Tropic.Mag.ofPow _ _ _ _ q27 _ _ q18 _ (@Eq.refl (Hy ℝ) (P ^ 2 :)) q26 :);
                   have q29 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q12) _ (Tropic.Mag.ofUnit _ _ q8 _ q28) :); have q30 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q4 _ q8 _ P _ q27 q5 _ q11 (@mod G c P v) q26
                   (@Tropic.Mag.rightMark q4 q8 _ _ (@Tropic.Mag.rootMark q4 q8))) 2 :); have q31 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.weak q4 _ q8 q15 q10 _ q17 _ _ q18 (Classical.byContradiction q24) q22
                   (@Tropic.Mag.twoMark q4 q8)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q17 q1 q7 _ (Tropic.Mag.plus _ _ _ _ q29 _ q31) q32 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q40) :)
                 exact Classical.byContradiction q42)⟩
  unfold initial
  nlinarith only [v.low]

def readout (c : Clock G) (P : ℝˢ) (i : I) (off : ℝˢ) : Meter I :=
  @Transfer.Prog.read ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) × (delta% (delta% (delta% ρ.1).1).2)) × ℝ) (fun ρ => ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → ℝ) → ℕ) (fun
    (ρ : (_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) × (delta% (delta% (delta% ρ.1).1).2)) × ℝ) => fun (x : (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → ℝ) => @Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _
    (@HMul.hMul ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Nat.instAtLeastTwoHAddOfNat _
         (@Nat.instNeZeroSucc 0))))) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Nat.cast (delta% (delta% (delta% ρ.1).1).2))) (x (delta% (delta% ρ.1).2) + (delta% ρ.2)))) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) P) (Clock.M c)) i) off) (Meter I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.M c) q2) => have q28 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 P q4) => have q26 := (fun
         (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 I q6) => have q25 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q6 (q8.run i)) (q10 : Rep q8.stage i q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ I _ (fun i => q6 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q7 q8) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ P _ (fun i => q4 (q8.run i)) q13
         (Rep.reidx q5 q8) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q2 (q8.run i)) q14 (Rep.reidx q3 q8) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.1.1.2) I _ i _ q9 q15 q10 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Page I) _ (fun i => q6 (q8.run i) → ℝ) (@Transfer.Prog.models_empty q8.stage)
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q13 (@Transfer.tr_std q8.stage Type ℝ))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
         (fun i => ℕ) q18 (@Transfer.tr_std q8.stage Type ℕ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q23 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q8.stage off q11) =>
         have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ off _ q11 q16 q12 :); have q22 := (@Transfer.Prog.fits q8.stage ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) × ρ.1.1.2) × ℝ) (fun ρ =>
         (ρ.1.1.1.1.2 → ℝ) → ℕ) (fun ρ x => ⌊2 * ρ.1.1.1.2 * Nat.cast ρ.1.1.2 * (x ρ.1.2 + ρ.2)⌋₊) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) × ρ.1.1.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
         ((_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) (fixed ℝ)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) P) (Clock.M c)) i) off) (Meter I) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q6 (q8.run i)⟩, q4 (q8.run i)⟩, q2 (q8.run i)⟩, q9 i⟩, q11 i⟩) q17 q20 :);
         (Transfer.doneBase q8.stage _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q23 :) :); (Transfer.discharge _ _ _ _ _ q7 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
         (Type 1) Type) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :)
       exact Transfer.doneClose _ _ q32))

/-- Coordinate meter, with offsets to avoid negative values; reading
within 1 (after interpretation, inputs on bounded pages) controls
input coordinate within 1/P. -/
def seedRay (c : Clock G) (P : ℝˢ) : I ⟶ᵢ Ray I :=
  @Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → (((delta% (delta% (delta% ρ.1).1).2) → ℝ) → ℕ) × (((delta% (delta% (delta% ρ.1).1).2) → ℝ) → ℕ)) (fun
    (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) => fun (i : (delta% (delta% (delta% ρ.1).1).2)) => @Prod.mk (((delta% (delta% (delta% ρ.1).1).2) → ℝ) → ℕ) (((delta% (delta% (delta% ρ.1).1).2) → ℝ) → ℕ) (fun
    (x : (delta% (delta% (delta% ρ.1).1).2) → ℝ) => @Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0))))) (delta% (delta% ρ.1).2)) (Nat.cast (delta% ρ.2))) (@HAdd.hAdd ℝ ℝ ℝ _ (x i) (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Nat.instAtLeastTwoHAddOfNat _
         (@Nat.instNeZeroSucc 0))))) (delta% (delta% ρ.1).2))))) (fun (x : (delta% (delta% (delta% ρ.1).1).2) → ℝ) => @Nat.floor ℝ _ _ _ (@HMul.hMul ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Nat.instAtLeastTwoHAddOfNat _
         (@Nat.instNeZeroSucc 0))))) (delta% (delta% ρ.1).2)) (Nat.cast (delta% ρ.2))) (x i + (delta% (delta% ρ.1).2))))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) P) (Clock.M c)) (Arr I (Ray I)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.M c) q2) => have q23 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 P q4) => have q21 := (fun
         (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 I q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _
         (fun ρ => ℝ) (fixed ℝ) _ P _ q4 q8 q5 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ q2 q9 q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Page I) _
         (fun i => q6 i → ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q8 (@Transfer.tr_std q1 Type ℝ))) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q11 (@Transfer.tr_std q1 Type ℕ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q6 i → ℝ) → ℕ) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Meter I) _ (fun i =>
         (q6 i → ℝ) → ℕ) q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Ray I) _ (fun i =>
         ((q6 i → ℝ) → ℕ) × ((q6 i → ℝ) → ℕ)) q8 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q20 := (@Transfer.Prog.fits q1 ((_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) (fun ρ =>
         ρ.1.1.2 → ((ρ.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.2 → ℝ) → ℕ)) (fun ρ i => (fun x => ⌊2 * ρ.1.2 * Nat.cast ρ.2 * (x i + 2 * ρ.1.2)⌋₊, fun x => ⌊2 * ρ.1.2 * Nat.cast ρ.2 * (x i + ρ.1.2)⌋₊)) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) P)
         (Clock.M c)) (Arr I (Ray I)) (fun i => ⟨⟨⟨PUnit.unit, q6 i⟩, q4 i⟩, q2 i⟩) q10 q18 :); (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :)
       exact Transfer.doneClose _ _ q27))

theorem seed_eq (i : I) :
    seedRay c P i = ipair (readout c P i (2*P)) (readout c P i P) := by
  (suffices q0 : ∀ {I : Type} {P : ℝ} (capture : ℕ) (i : I), (fun (i : I) => (fun (x : I → ℝ) => ⌊OfNat.ofNat (nat_lit 2) * P * Nat.cast capture * (x i + OfNat.ofNat (nat_lit 2) * P)⌋₊, fun (x : I → ℝ) => ⌊OfNat.ofNat
     (nat_lit 2) * P * Nat.cast capture * (x i + P)⌋₊)) i = (fun (x : I → ℝ) => ⌊OfNat.ofNat (nat_lit 2) * P * Nat.cast capture * (x i + Nat.cast (nat_lit 2) * P)⌋₊, fun (x : I → ℝ) => ⌊OfNat.ofNat
     (nat_lit 2) * P * Nat.cast capture * (x i + P)⌋₊) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q38 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q46 := fun (q20 : ShelfModel.Stage) => have q44 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q20 (Clock.M c) q21) => have q42 := (fun (q23 : ShelfModel.Sample → ℝ) (q24 : Rep q20 P q23) => have q40 := (fun
        (q25 : ShelfModel.Sample → Type) (q26 : Rep q20 I q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q25 (@Transfer.Prog.models_empty q20) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ P _ q23 q27 q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ q21 q28 q22 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q25 i → ℝ)
        (@Transfer.Prog.models_empty q20) (@Transfer.Prog.rep_readType q20 _ _ _ _ (@Transfer.Prog.models_push q20 _ _ q4 _ _ _ _ q27 (@Transfer.tr_std q20 Type ℝ))) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (fixed ℕ) _ (fun i => ℕ) q30 (@Transfer.tr_std q20 Type ℕ) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i =>
        (q25 i → ℝ) → ℕ) (@Transfer.Prog.models_empty q20) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q25 i → ℝ) → ℕ) q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ray I) _ (fun i => ((q25 i → ℝ) → ℕ) × ((q25 i → ℝ) → ℕ)) q27 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q36 :); have q39 := (@Transfer.Prog.fits q20 ((_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) (fun ρ => ρ.1.1.2 → ((ρ.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.2 → ℝ) → ℕ)) (fun ρ i => (fun x =>
        ⌊2 * ρ.1.2 * Nat.cast ρ.2 * (x i + 2 * ρ.1.2)⌋₊, fun x => ⌊2 * ρ.1.2 * Nat.cast ρ.2 * (x i + ρ.1.2)⌋₊)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) P) (Clock.M c)) (Arr I (Ray I)) (fun i => ⟨⟨⟨PUnit.unit, q25 i⟩, q23 i⟩, q21 i⟩) q29 q37 :); (Transfer.doneBase q20 _ q39 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℝ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℕ) q44 :)
      let q51 := 2 * P
      let q52 := readout c P i q51
      have q53 := @ipair._proof_1 (Meter I) (Meter I) q52 (readout c P i P)
      have q84 := fun (q54 : ShelfModel.Stage) => have q82 := (fun (q55 : ShelfModel.Sample → ℕ) (q56 : Rep q54 (Clock.M c) q55) => have q80 := (fun (q57 : ShelfModel.Sample → ℝ) (q58 : Rep q54 P q57) => have q78 := (fun
        (q59 : ShelfModel.Sample → Type) (q60 : Rep q54 I q59) => have q77 := (fun (q61 : Reidx q54) (q62 : (i : ShelfModel.Sample) → q59 (q61.run i)) (q63 : Rep q61.stage i q62) => have q66 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ I _ (fun i => q59 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q60 q61) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ P _ (fun i => q57 (q61.run i)) q66 (Rep.reidx q58 q61) :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q55 (q61.run i)) q67 (Rep.reidx q56 q61) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q62 q68 q63 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q59 (q61.run i) → ℝ) (@Transfer.Prog.models_empty q61.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q66
        (@Transfer.tr_std q61.stage Type ℝ))) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q71 (@Transfer.tr_std q61.stage Type ℕ) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q72 :); have q75 := (fun (q64 : ShelfModel.Sample → ℝ) (q65 : Rep q61.stage q51 q64) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q51 _ q64 q69 q65 :);
        have q74 := (@Transfer.Prog.fits q61.stage ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) × ρ.1.1.2) × ℝ) (fun ρ => (ρ.1.1.1.1.2 → ℝ) → ℕ) (fun ρ x => ⌊2 * ρ.1.1.1.2 * Nat.cast ρ.1.1.2 * (x ρ.1.2 + ρ.2)⌋₊)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) × ρ.1.1.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) P) (Clock.M c)) i) q51) (Meter I)
        (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q59 (q61.run i)⟩, q57 (q61.run i)⟩, q55 (q61.run i)⟩, q62 i⟩, q64 i⟩) q70 q73 :); (Transfer.doneBase q61.stage _ q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61.stage Type ℝ) q75 :) :);
        (Transfer.discharge _ _ _ _ _ q60 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 (Type 1) Type) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 Type ℝ) q80 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 Type ℕ) q82 :)
      have q122 := fun (q92 : ShelfModel.Stage) => have q120 := (fun (q93 : ShelfModel.Sample → ℕ) (q94 : Rep q92 (Clock.M c) q93) => have q118 := (fun (q95 : ShelfModel.Sample → ℝ) (q96 : Rep q92 P q95) => have q116 := (fun
        (q97 : ShelfModel.Sample → Type) (q98 : Rep q92 I q97) => have q115 := (fun (q99 : Reidx q92) (q100 : (i : ShelfModel.Sample) → q97 (q99.run i)) (q101 : Rep q99.stage i q100) => have q104 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ I _ (fun i => q97 (q99.run i)) (@Transfer.Prog.models_empty q99.stage) (Rep.reidx q98 q99) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ P _ (fun i => q95 (q99.run i)) q104 (Rep.reidx q96 q99) :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q93 (q99.run i)) q105 (Rep.reidx q94 q99) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q100 q106 q101 :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q97 (q99.run i) → ℝ) (@Transfer.Prog.models_empty q99.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q104 (@Transfer.tr_std q99.stage Type ℝ))) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q109 (@Transfer.tr_std q99.stage Type ℕ) :);
        have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q110 :); have q113 := (fun (q102 : ShelfModel.Sample → ℝ) (q103 : Rep q99.stage P q102) => have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ P _ q102 q107 q103 :); have q112 := (@Transfer.Prog.fits q99.stage ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) × ρ.1.1.2) × ℝ) (fun ρ => (ρ.1.1.1.1.2 → ℝ) → ℕ) (fun ρ x =>
        ⌊2 * ρ.1.1.1.2 * Nat.cast ρ.1.1.2 * (x ρ.1.2 + ρ.2)⌋₊) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) × ρ.1.1.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ)
        (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty I) P) (Clock.M c)) i) P) (Meter I) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q97 (q99.run i)⟩, q95 (q99.run i)⟩, q93 (q99.run i)⟩, q100 i⟩, q102 i⟩) q108 q111 :); (Transfer.doneBase q99.stage _ q112 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q99.stage Type ℝ) q113 :) :); (Transfer.discharge _ _ _ _ _ q98 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 1) Type) q116 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℝ) q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℕ) q120 :)
      have q137 := fun (q1 : ShelfModel.Stage) => have q135 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q133 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 P q5) => have q131 := (fun (q7 : ShelfModel.Sample → ℕ)
        (q8 : Rep q1 (Clock.M c) q7) => have q130 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i)) (q11 : Rep q9.stage i q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2
        (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q2 (q9.run i) → ℝ) (@Transfer.Prog.models_empty q9.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q12 (@Transfer.tr_std _ Type ℝ))) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q13
        (@Transfer.tr_std q9.stage Type ℕ) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q2 (q9.run i) → ℝ) → ℕ)
        (@Transfer.Prog.models_empty q9.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q2 (q9.run i) → ℝ) → ℕ) q16 q15 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ray I) _ (fun i => ((q2 (q9.run i) → ℝ) → ℕ) × ((q2 (q9.run i) → ℝ) → ℕ)) q12 q18 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q46) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ P _ _ q12 (@Rep.reidx q1 _ _ P q5 q6 q9)) (@Rep.reidx q1 _ _ _ q7 q8 q9)) :);
        have q48 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (Ray I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty I) (Ray I)) (seedRay c P) (fun i => ⟨⟨PUnit.unit, q2 (q9.run i)⟩, ((q2 (q9.run i) → ℝ) → ℕ) × ((q2 (q9.run i) → ℝ) → ℕ)⟩) (fun i i_1 => (fun x => ⌊2 * q5 (q9.run i) * Nat.cast (q7
        (q9.run i)) * (x i_1 + 2 * q5 (q9.run i))⌋₊, fun x => ⌊2 * q5 (q9.run i) * Nat.cast (q7 (q9.run i)) * (x i_1 + q5 (q9.run i))⌋₊)) q19 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q10 q48 q11 :);
        have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (Ray I) (seedRay c P) i) _ q49 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ P _ (fun i => q5 (q9.run i)) q12 (Rep.reidx q6 q9) :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q7 (q9.run i)) q85 (Rep.reidx q8 q9) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q10 q86 q11 :);
        have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 P) _ (@Transfer.Prog.models_push _ _ _ _ _ P _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage)
        (@Transfer.tr_std _ ℝ _)) (Rep.reidx q6 q9)) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q51 _ (fun i => Nat.cast 2 * q5 (q9.run i)) q87 q88 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q84) _ q89 :); have q91 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Meter I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Meter I)) (Meter I)) q52 (fun i => ⟨⟨PUnit.unit, (q2 (q9.run i) → ℝ) → ℕ⟩, (q2 (q9.run i) → ℝ) → ℕ⟩) (fun i x => ⌊2 * q5 (q9.run i) * Nat.cast (q7
        (q9.run i)) * (x (q10 i) + Nat.cast 2 * q5 (q9.run i))⌋₊) q17 q90 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q122) _ (@Transfer.Prog.models_push _ _ _ _ _ P _ _ q87 (Rep.reidx q6 q9)) :);
        have q124 := (@Transfer.Prog.models_push q9.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Meter I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Meter I)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Meter I)) (Meter I)) q52) (readout c P i P) (fun i => ⟨⟨⟨PUnit.unit, (q2 (q9.run i) → ℝ) → ℕ⟩, (q2
        (q9.run i) → ℝ) → ℕ⟩, fun x => ⌊2 * q5 (q9.run i) * Nat.cast (q7 (q9.run i)) * (x (q10 i) + Nat.cast 2 * q5 (q9.run i))⌋₊⟩) (fun i x => ⌊2 * q5 (q9.run i) * Nat.cast (q7 (q9.run i)) * (x (q10 i) + q5 (q9.run i))⌋₊) q91 q123 :);
        have q125 := (Transfer.tr_eq _ _ (ieval (seedRay c P) i) (ipair q52 (readout c P i P)) _ _ q50 (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q124) :); have q128 := (fun (q126 : ShelfModel.Sample) => @q0 (q2 (q9.run q126)) (q5
        (q9.run q126)) (q7 (q9.run q126)) (q10 q126) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q125 q128) :) :); (Transfer.discharge _ _ _ _ _ q3 q130 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q135 :)
      exact Transfer.doneClose _ _ q137); clear P I seed_eq i; intro I P capture i); rfl

namespace OK
variable (v : OK c P) (i : I) {x y z : Page I} {off : ℝˢ}
include v

theorem bills (hx : fits P x) (l : P ≤ off) (r : off ≤ 2*P) :
    0 ≤ 2*P*c.M * (x i + off) - (readout c P i off x : ℝˢ) ∧
    2*P*c.M * (x i + off) - (readout c P i off x : ℝˢ) ≤ 1 ∧
    (readout c P i off x : ℝˢ) ≤ initial P * c.M := by
  have a := abs_le.mp (fits_iff.mp hx i)
  have p := v.low
  unfold initial
  (suffices q0 : ∀ {P : ℝ}, Nat.cast 2 ≤ P → ∀ {I : Type} {x : I → ℝ} (i : I), -P ≤ x i ∧ x i ≤ P → ∀ {off : ℝ}, P ≤ off → off ≤ Nat.cast 2 * P → ∀ (capture : ℕ), 0 ≤ Nat.cast 2 * P * Nat.cast capture * (x i + off) - Nat.cast ((fun x =>
     ⌊2 * P * Nat.cast capture * (x i + off)⌋₊) x) ∧ Nat.cast 2 * P * Nat.cast capture * (x i + off) - Nat.cast ((fun x => ⌊2 * P * Nat.cast capture * (x i + off)⌋₊) x) ≤ 1 ∧ Nat.cast ((fun x =>
     ⌊2 * P * Nat.cast capture * (x i + off)⌋₊) x) ≤ Nat.cast 10 * P ^ 2 * Nat.cast capture from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q22 := @instNegHy._proof_1 ℝ SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg P
      let q30 := ieval x i
      let q48 := 2 * P
      let q57 : (Hy ℝ) := hnatCast (Clock.M c)
      let q58 := q48 * q57
      let q59 := q58 * (q30 + off)
      let q60 := ieval (readout c P i off) x
      let q61 : (Hy ℝ) := hnatCast q60
      have q62 := @instMulHy._proof_1 ℝ Real.instMul q58 (q30 + off)
      have q65 := @hnatCast._proof_1 ℝ Real.instNatCast (Clock.M c)
      have q80 := @ieval._proof_1 (Page I) (fixed ℕ) (readout c P i off) x
      have q111 := fun (q81 : ShelfModel.Stage) => have q109 := (fun (q82 : ShelfModel.Sample → ℕ) (q83 : Rep q81 (Clock.M c) q82) => have q107 := (fun (q84 : ShelfModel.Sample → ℝ) (q85 : Rep q81 P q84) => have q105 := (fun
        (q86 : ShelfModel.Sample → Type) (q87 : Rep q81 I q86) => have q104 := (fun (q88 : Reidx q81) (q89 : (i : ShelfModel.Sample) → q86 (q88.run i)) (q90 : Rep q88.stage i q89) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q86 (q88.run i)) (@Transfer.Prog.models_empty q88.stage) (Rep.reidx q87 q88) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ P _ (fun i => q84 (q88.run i)) q93
        (Rep.reidx q85 q88) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q82 (q88.run i)) q94 (Rep.reidx q83 q88) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ i _ q89 q95 q90 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Page I) _ (fun i => q86 (q88.run i) → ℝ) (@Transfer.Prog.models_empty q88.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ q93 (@Transfer.tr_std q88.stage Type ℝ))) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
        (fun i => ℕ) q98 (@Transfer.tr_std q88.stage Type ℕ) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q99 :); have q102 := (fun (q91 : ShelfModel.Sample → ℝ) (q92 : Rep q88.stage off q91) =>
        have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ off _ q91 q96 q92 :); have q101 := (@Transfer.Prog.fits q88.stage ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) × ρ.1.1.2) × ℝ) (fun ρ => (ρ.1.1.1.1.2 → ℝ) → ℕ)
        (fun ρ x => ⌊2 * ρ.1.1.1.2 * Nat.cast ρ.1.1.2 * (x ρ.1.2 + ρ.2)⌋₊) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ) × ρ.1.1.2) (fun ρ => ℝ) q4 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℝ) × ℕ)
        (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) P) (Clock.M c)) i) off) (Meter I) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q86 (q88.run i)⟩, q84 (q88.run i)⟩, q82 (q88.run i)⟩, q89 i⟩, q91 i⟩) q97 q100 :);
        (Transfer.doneBase q88.stage _ q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q88.stage Type ℝ) q102 :) :); (Transfer.discharge _ _ _ _ _ q87 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81
        (Type 1) Type) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℝ) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℕ) q109 :)
      have q127 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      let q128 := 10 * P ^ 2
      have q130 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 P
      have q165 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q163 := (fun
        (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 P q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ P _ q2 q6 q3 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q162 := (fun
        (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), Nat.cast 2 ≤ q2 (q9.run i)) => have q160 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage I q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) q13 (@Transfer.tr_std q9.stage Type ℝ) :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q159 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q11 (q16.run i) → ℝ) (q18 : Rep q16.stage x q17) => have q157 := (fun
        (q19 : Reidx q16.stage) (q20 : (i : ShelfModel.Sample) → q11 (q16.run (q19.run i))) (q21 : Rep q19.stage i q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ P _ (fun i => q2 (q9.run (q16.run (q19.run i))))
        (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (-P) _ (fun i => -q2 (q9.run (q16.run (q19.run i))))
        (@Transfer.Prog.models_empty q19.stage) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q23) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q11 (q16.run (q19.run i)))
        (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q12 q16) q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) q25 (@Transfer.tr_std q19.stage Type ℝ) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q4) _ x _ (fun i => q17 (q19.run i)) q26 (Rep.reidx q18 q19) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q20 q27 q21 :);
        have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q4 x i) _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q30 _ (fun i => q17 (q19.run i) (q20 i)) q24 q29 :);
        have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q30 _ (fun i => q17 (q19.run i) (q20 i)) (@Transfer.Prog.models_empty q19.stage) q29 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ P _ (fun i => q2 (q9.run (q16.run (q19.run i)))) q33 (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q19) :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q34 :); have q155 := (fun (q36 : Reidx q19.stage) (q37 : ∀ (i : ShelfModel.Sample), -q2 (q9.run (q16.run (q19.run (q36.run i)))) ≤ q17 (q19.run (q36.run i)) (q20 (q36.run i)) ∧ q17 (q19.run (q36.run i)) (q20
        (q36.run i)) ≤ q2 (q9.run (q16.run (q19.run (q36.run i))))) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q19) q36 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ P _ (fun i => q2 (q9.run
        (q16.run (q19.run (q36.run i))))) (@Transfer.Prog.models_empty q36.stage) q40 :); have q153 := (fun (q38 : ShelfModel.Sample → ℝ) (q39 : Rep q36.stage off q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ off _ q38 q41 q39 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q42 :); have q152 := (fun (q44 : Reidx q36.stage) (q45 : ∀ (i : ShelfModel.Sample), q2 (q9.run (q16.run (q19.run (q36.run
        (q44.run i))))) ≤ q38 (q44.run i)) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ off _ (fun i => q38 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q39 q44) :);
        have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 P) _ (@Transfer.Prog.models_push _ _ _ q4 _ P _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q44.stage)
        (@Transfer.tr_std _ ℝ _)) (@Rep.reidx _ q4 _ P _ q40 q44)) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q48 _ (fun i => Nat.cast 2 * q2 (q9.run (q16.run (q19.run (q36.run (q44.run i)))))) q46 q47 :);
        have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q49 :); have q151 : (∀ (q51 : Reidx q44.stage), (∀ (i : ShelfModel.Sample), q38 (q44.run (q51.run i)) ≤ Nat.cast 2 * q2 (q9.run (q16.run (q19.run (q36.run (q44.run
                                                                                      (q51.run i))))))) → Transfer.Need q51.stage (Transfer.charge ShelfModel.Stage.first (std ℕ) (Clock.M c)) (Transfer.Prog.readProp
                                                                                      ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push Unit (fun ρ =>
                                                                                      ℝ) q4 Transfer.Prog.empty 0) (q59 - q61)) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push
                                                                                      ((_ : Unit) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push Unit (fun ρ => ℝ) q4 Transfer.Prog.empty (q59 - q61)) 1) ∧ Transfer.Prog.readProp
                                                                                      ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push Unit (fun ρ =>
                                                                                      ℝ) q4 Transfer.Prog.empty q61) (q128 * q57)))) := (fun (q51 : Reidx q44.stage) (q52 : ∀ (i : ShelfModel.Sample), q38 (q44.run
        (q51.run i)) ≤ Nat.cast 2 * q2 (q9.run (q16.run (q19.run (q36.run (q44.run (q51.run i))))))) => let q53 := (q51.stage :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q53)
        (@Transfer.tr_std q53 ℝ 0) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 P) _ (@Transfer.Prog.models_push q53 _ _ q4 _ P _ _ (@Transfer.Prog.models_push q53 (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q53) (@Transfer.tr_std q53 ℝ _)) (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ q40 q44) q51)) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q48 _ (fun i => Nat.cast 2 * q2 (q9.run
        (q16.run (q19.run (q36.run (q44.run (q51.run i))))))) (@Transfer.Prog.models_empty q53) q63 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q11 (q16.run (q19.run (q36.run
        (q44.run (q51.run i)))))) (@Transfer.Prog.models_empty q53) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q12 q16) q19) q36) q44) q51) :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) q70 (@Transfer.tr_std q53 Type ℝ) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q4) _ x _ (fun i => q17 (q19.run (q36.run (q44.run (q51.run i))))) q71
        (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (Rep.reidx q18 q19) q36) q44) q51) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q20 (q36.run (q44.run (q51.run i)))) q72
        (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i q20 q21 q36) q44) q51) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q4 x i) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ q30 _ (fun i => q17 (q19.run (q36.run (q44.run (q51.run i)))) (q20 (q36.run (q44.run (q51.run i))))) (@Transfer.Prog.models_empty q53) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ off _ (fun i => q38
        (q44.run (q51.run i))) q75 (Rep.reidx (Rep.reidx q39 q44) q51) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q30 off) _ q76 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ P _
        (fun i => q2 (q9.run (q16.run (q19.run (q36.run (q44.run (q51.run i))))))) q70 (@Rep.reidx _ q4 _ P _ (@Rep.reidx _ q4 _ P _ q40 q44) q51) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (Page I) _ (fun i => q11 (q16.run (q19.run (q36.run (q44.run (q51.run i))))) → ℝ) (@Transfer.Prog.models_empty q53) (@Transfer.Prog.rep_readType q53 _ _ _ _ q71) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q117 (@Transfer.tr_std q53 Type ℕ) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 10 _ (fun i => Nat.cast 10) (@Transfer.Prog.models_empty q53)
        (@Transfer.tr_std q53 ℝ (Nat.cast 10)) :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ q130 _ (@Transfer.Prog.models_push q53 (PUnit.{1}) _ q4 _ P _ _ (@Transfer.Prog.models_empty q53) (@Rep.reidx _ q4 _ P _
        (@Rep.reidx _ q4 _ P _ q40 q44) q51)) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (P ^ 2 :) _ (fun i => q2 (q9.run (q16.run (q19.run (q36.run (q44.run (q51.run i)))))) ^ 2 :) q129 q131 :);
        have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 10 (P ^ 2 :)) _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q128 _ (fun i => Nat.cast 10 * q2 (q9.run (q16.run (q19.run
        (q36.run (q44.run (q51.run i)))))) ^ 2 :) (@Transfer.Prog.models_empty q53) q133 :); have q149 := (fun (q54 : ShelfModel.Sample → ℕ) (q55 : Rep q53 (Clock.M c) q54) => have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (Clock.M c) _ q54 (@Transfer.Prog.models_empty q53) q55 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q57 _ (fun i => Nat.cast (q54 i)) q64 (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q66) :);
        have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q48 q57) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q58 _ (fun i => Nat.cast 2 * q2 (q9.run (q16.run (q19.run (q36.run
        (q44.run (q51.run i)))))) * Nat.cast (q54 i)) (@Transfer.Prog.models_empty q53) q68 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q30 + off) _ (fun i => q17 (q19.run (q36.run (q44.run (q51.run i)))) (q20 (q36.run
        (q44.run (q51.run i)))) + q38 (q44.run (q51.run i))) q69 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q59 _ (fun i => Nat.cast 2 * q2 (q9.run (q16.run (q19.run (q36.run (q44.run (q51.run i)))))) * Nat.cast
        (q54 i) * (q17 (q19.run (q36.run (q44.run (q51.run i)))) (q20 (q36.run (q44.run (q51.run i)))) + q38 (q44.run (q51.run i)))) (@Transfer.Prog.models_empty q53) (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q78) :);
        have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ q54 q112 q55 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q20 (q36.run (q44.run (q51.run i)))) q113
        (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i q20 q21 q36) q44) q51) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ off _ (fun i => q38 (q44.run (q51.run i))) q114 (Rep.reidx
        (Rep.reidx q39 q44) q51) :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q111) _ q115 :); have q119 := (@Transfer.Prog.models_push q53 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr
        (Page I) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Page I)) (fixed ℕ))
        (readout c P i off) (fun i => ⟨⟨PUnit.unit, q11 (q16.run (q19.run (q36.run (q44.run (q51.run i))))) → ℝ⟩, ℕ⟩) (fun i x => ⌊2 * q2 (q9.run (q16.run (q19.run (q36.run (q44.run (q51.run i)))))) * Nat.cast (q54 i) * (x (q20 (q36.run
        (q44.run (q51.run i)))) + q38 (q44.run (q51.run i)))⌋₊) q118 q116 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Page I) _ x _ (fun i => q17 (q19.run (q36.run (q44.run (q51.run i))))) q119 (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (Rep.reidx q18 q19) q36) q44) q51) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q60 _ (fun i => ⌊2 * q2 (q9.run (q16.run (q19.run (q36.run (q44.run
        (q51.run i)))))) * Nat.cast (q54 i) * (q17 (q19.run (q36.run (q44.run (q51.run i)))) (q20 (q36.run (q44.run (q51.run i)))) + q38 (q44.run (q51.run i)))⌋₊) (@Transfer.Prog.models_empty q53)
        (Transfer.Prog.rep_read _ _ _ _ _ q80 _ q120) :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q60) _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q61 _ (fun i =>
        Nat.cast ⌊2 * q2 (q9.run (q16.run (q19.run (q36.run (q44.run (q51.run i)))))) * Nat.cast (q54 i) * (q17 (q19.run (q36.run (q44.run (q51.run i)))) (q20 (q36.run (q44.run (q51.run i)))) + q38 (q44.run (q51.run i)))⌋₊) q79 q122 :);
        have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q59 q61) _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q59 - q61) _ (fun i => Nat.cast 2 * q2 (q9.run (q16.run (q19.run
        (q36.run (q44.run (q51.run i)))))) * Nat.cast (q54 i) * (q17 (q19.run (q36.run (q44.run (q51.run i)))) (q20 (q36.run (q44.run (q51.run i)))) + q38 (q44.run (q51.run i))) - Nat.cast ⌊2 * q2 (q9.run (q16.run (q19.run (q36.run (q44.run
        (q51.run i)))))) * Nat.cast (q54 i) * (q17 (q19.run (q36.run (q44.run (q51.run i)))) (q20 (q36.run (q44.run (q51.run i)))) + q38 (q44.run (q51.run i)))⌋₊) q56 q124 :); have q126 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q125 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q57 _ (fun i => Nat.cast (q54 i)) q134 (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q66) :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q128 q57) _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q61 _ (fun i => Nat.cast ⌊2 * q2 (q9.run (q16.run (q19.run (q36.run (q44.run (q51.run i)))))) * Nat.cast
        (q54 i) * (q17 (q19.run (q36.run (q44.run (q51.run i)))) (q20 (q36.run (q44.run (q51.run i)))) + q38 (q44.run (q51.run i)))⌋₊) (@Transfer.Prog.models_empty q53) q122 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
        (q128 * q57) _ (fun i => Nat.cast 10 * q2 (q9.run (q16.run (q19.run (q36.run (q44.run (q51.run i)))))) ^ 2 * Nat.cast (q54 i) :) q137 q136 :); have q139 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q138 :);
        have q140 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q59 - q61) _ (fun i => Nat.cast 2 * q2 (q9.run (q16.run (q19.run (q36.run (q44.run (q51.run i)))))) * Nat.cast (q54 i) * (q17 (q19.run (q36.run (q44.run (q51.run i))))
        (q20 (q36.run (q44.run (q51.run i)))) + q38 (q44.run (q51.run i))) - Nat.cast ⌊2 * q2 (q9.run (q16.run (q19.run (q36.run (q44.run (q51.run i)))))) * Nat.cast (q54 i) * (q17 (q19.run (q36.run (q44.run (q51.run i)))) (q20 (q36.run
        (q44.run (q51.run i)))) + q38 (q44.run (q51.run i)))⌋₊) (@Transfer.Prog.models_empty q53) q124 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q140 (@Transfer.tr_std q53 ℝ 1) :);
        have q142 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q141 :); have q143 := (Transfer.tr_and _ _ _ _ q126 (Transfer.tr_and _ _ _ _ q142 q139) :); have q147 := (fun (q144 : ShelfModel.Sample) => have q145 := (q10
        (q16.run (q19.run (q36.run (q44.run (q51.run q144))))) :); (q0 q145 _ (q37 (q44.run (q51.run q144))) (q45 (q51.run q144)) (q52 q144) (q54 q144) :) :); (Transfer.doneBase q53 _ (Transfer.finish _ _ q143 q147) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 Type ℕ) q149 :) :); (Transfer.dischargeProof _ _ _ r _ q50 q151 :) :); (Transfer.dischargeProof _ _ _ l _ q43 q152 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q36.stage Type ℝ) q153 :) :); (Transfer.dischargeProof _ _ _ a _ (Transfer.tr_and _ _ _ _ q32 q35) q155 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q12 q16) q157 :) :); (Transfer.discharge _ _
        (Page I) _ _ q15 q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q160 :) :); (Transfer.dischargeProof _ _ _ p _ q8 q162 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q163 :)
      exact Transfer.doneClose _ _ q165); clear P I v i x off bills hx l r a p; intro P p I x i a off l r capture)
  dsimp only
  push_cast at *
  have z : 0 ≤ P := by linarith
  have n : 0 ≤ 2*P*capture * (x i + off) :=
    mul_nonneg (by positivity) (by linarith)
  refine ⟨sub_nonneg.mpr (Nat.floor_le n), sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le,
    (Nat.floor_le n).trans ?_⟩
  calc
    _ ≤ 2*P*capture * (5*P) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem pose : Pose c P (initial P) (seedRay c P i) := by
  rw [seed_eq]
  have p := v.low
  have l : P ≤ 2*P := by linarith
  constructor
  · intro x hx; simpa using (v.bills i hx l le_rfl).2.2
  · intro x hx; simpa using (v.bills i hx le_rfl l).2.2
  intro x y z hx hy hz gap
  have e := mul_le_mul_of_nonneg_left (gap i) (show 0 ≤ 2*P*c.M by (set_option backward.isDefEq.respectTransparency false in
                                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                    have q5 := Tropic.Op.scaleMul q4 2 P (2 * P) 1 2 rfl (Tropic.Op.castRow q4 2)
                                                                    let q6 := Tropic.Step.one q4
                                                                    have q7 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q6) (Tropic.fork q4 2 (fun h => 2 * P) (Tropic.fork q4 3
                                                                      (fun h => P) fun h => Tropic.Op.sub q4 2 P)) }) 2 (2 * P) 23 rfl rfl
                                                                    have q8 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q6) (Tropic.fork q4 2 (fun h => 2 * P) (Tropic.fork q4 3
                                                                      (fun h => P) fun h => Tropic.Op.sub q4 2 P)) }) 3 P 23 rfl rfl
                                                                    have q9 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 23 rfl rfl) P _ q8 _ _ (@Tropic.spot_intro q4 _ 0 _ 23 rfl rfl)
                                                                      (@Tropic.Op.subRow q4 _ P)) 2
                                                                    have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q5) _ q9
                                                                    have q11 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q6) (Tropic.fork q4 2 (fun h => 2 * P) (Tropic.fork q4 3
                                                                      (fun h => P) fun h => Tropic.Op.sub q4 2 P)) }) 0 2 23 rfl rfl
                                                                    have q12 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q6) (Tropic.fork q4 2 (fun h => 2 * P) (Tropic.fork q4 3
                                                                      (fun h => P) fun h => Tropic.Op.sub q4 2 P)) }) 1 q6 23 rfl rfl
                                                                    have q13 := Tropic.Lin.rscale _ _ _ _ q11 _ _ q12 _ _ (Tropic.Op.castRow q4 2)
                                                                    have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q13 2) _ q10
                                                                    have q19 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q6) (Tropic.fork q4 2 (fun h => 2 * P) (Tropic.fork q4 3
                                                                      (fun h => P) fun h => Tropic.Op.sub q4 2 P)) }) 4 (Tropic.Op.sub q4 2 P) 23 rfl rfl
                                                                    have q20 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 P)) (Tropic.Op.leSub q4 2 P) p
                                                                    have q21 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q19 q20) 2
                                                                    have q25 := fun (q1 : ¬0 ≤ 2 * P * hnatCast (Clock.M c)) => have q17 := (fun (q15 : Tropic.Good q4 true false (2 * P)) => have q16 := (Tropic.Step.prod_sign q4 (2 * P)
                                                                      (hnatCast (Clock.M c)) (2 * P * hnatCast (Clock.M c)) rfl false false q15 (trop_hnatCast (Clock.M c)) :); (q1 q16 :) :);
                                                                      have q18 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q7 (Tropic.Step.sign_cover _ _ q17) :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 23 2))) q18 _ q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q14) _ q22 :);
                                                                      (Tropic.Lin.finish q4 ({ base := 23, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q6) (Tropic.fork q4 2 (fun h => 2 * P) (Tropic.fork q4 3 (fun h => P)
                                                                         fun h => Tropic.Op.sub q4 2 P)) }) true q6 true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                         (Nat.pow 23 1)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                         (Tropic.Pack.spot (Nat.pow 23 3)) 2))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 4))) 2))) q23 3 (@Tropic.checked q4 _ _ 23 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                    exact Classical.byContradiction q25))
  rw [unit,mul_assoc (2*P) (c.M:ℝˢ) (c.M:ℝˢ)⁻¹,
    mul_inv_cancel₀ (by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (hnatCast (Clock.M c)) 0))
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         have q4 := @Iff.mp _ (¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 } (hnatCast (Clock.S c)) (hnatCast (Clock.M c))
                           (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 })) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                         have q5 := @Iff.mpr _ (¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 } false false (hnatCast (Clock.M c))) q2 (Tropic.Step.cmp_z _ _ _ _ q4)
                         have q6 := fun (q1 : @Not (@Ne (NSA.Obj.El (fixed ℝ)) (hnatCast (Clock.M c)) 0)) => q1 q5
                         exact Classical.byContradiction q6)),mul_one,←abs_of_nonneg (show 0 ≤ 2*P*c.M by (set_option backward.isDefEq.respectTransparency false in
                                                                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                           have q5 := Tropic.Op.scaleMul q4 2 P (2 * P) 1 2 rfl (Tropic.Op.castRow q4 2)
                                                                                                           let q6 := Tropic.Step.one q4
                                                                                                           have q7 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q6) (Tropic.fork q4 2
                                                                                                             (fun h => 2 * P) (Tropic.fork q4 3 (fun h => P) fun h => Tropic.Op.sub q4 2 P)) }) 2 (2 * P) 23 rfl rfl
                                                                                                           have q8 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q6) (Tropic.fork q4 2
                                                                                                             (fun h => 2 * P) (Tropic.fork q4 3 (fun h => P) fun h => Tropic.Op.sub q4 2 P)) }) 3 P 23 rfl rfl
                                                                                                           have q9 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 23 rfl rfl) P _ q8 _ _
                                                                                                             (@Tropic.spot_intro q4 _ 0 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ P)) 2
                                                                                                           have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q5) _ q9
                                                                                                           have q11 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q6) (Tropic.fork q4 2
                                                                                                             (fun h => 2 * P) (Tropic.fork q4 3 (fun h => P) fun h => Tropic.Op.sub q4 2 P)) }) 0 2 23 rfl rfl
                                                                                                           have q12 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q6) (Tropic.fork q4 2
                                                                                                             (fun h => 2 * P) (Tropic.fork q4 3 (fun h => P) fun h => Tropic.Op.sub q4 2 P)) }) 1 q6 23 rfl rfl
                                                                                                           have q13 := Tropic.Lin.rscale _ _ _ _ q11 _ _ q12 _ _ (Tropic.Op.castRow q4 2)
                                                                                                           have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q13 2) _ q10
                                                                                                           have q19 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q6) (Tropic.fork q4 2
                                                                                                             (fun h => 2 * P) (Tropic.fork q4 3 (fun h => P) fun h => Tropic.Op.sub q4 2 P)) }) 4 (Tropic.Op.sub q4 2 P) 23 rfl rfl
                                                                                                           have q20 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 P)) (Tropic.Op.leSub q4 2 P) p
                                                                                                           have q21 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))
                                                                                                             (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q19 q20) 2
                                                                                                           have q25 := fun (q1 : ¬0 ≤ 2 * P * hnatCast (Clock.M c)) => have q17 := (fun (q15 : Tropic.Good q4 true false (2 * P)) =>
                                                                                                             have q16 := (Tropic.Step.prod_sign q4 (2 * P) (hnatCast (Clock.M c)) (2 * P * hnatCast (Clock.M c)) rfl false false q15
                                                                                                             (trop_hnatCast (Clock.M c)) :); (q1 q16 :) :); have q18 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q7
                                                                                                             (Tropic.Step.sign_cover _ _ q17) :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 23 2))) q18 _ q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q14) _ q22 :);
                                                                                                             (Tropic.Lin.finish q4 ({ base := 23, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => q6) (Tropic.fork q4 2
                                                                                                                (fun h => 2 * P) (Tropic.fork q4 3 (fun h => P) fun h => Tropic.Op.sub q4 2 P)) }) true q6 true (Tropic.Pack.spot
                                                                                                                (Nat.pow 23 1)) (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                (Nat.pow 23 1)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 1)
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 2))) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 23 0)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.times
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2))) q23 3 (@Tropic.checked q4 _ _ 23 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                                                           exact Classical.byContradiction q25)),
    ←abs_mul] at e
  have b : 2*P+2 ≤ initial P := by unfold initial; nlinarith only [p]
  simp
  rw [abs_le]; constructor <;> linarith only [abs_le.mp e,b,
    v.bills i hx l le_rfl,v.bills i hy le_rfl l,v.bills i hz le_rfl l]

theorem resolution (hx : fits P x) (hy : fits P y)
    (e : ifst (seedRay c P i) x ≤ ifst (seedRay c P i) y + c.M) :
    x i - y i ≤ P⁻¹ := by
  rw [seed_eq] at e; simp at e
  have r := (hnatCast_le (α:=ℝ)).mpr e
  rw [hnatCast_add] at r
  have p := v.low
  apply (mul_le_mul_iff_right₀ (show 0 < 2*P*c.M by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q3 := 2 * P
                                                     let q4 := q3 * hnatCast (Clock.M c)
                                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                     have q7 := Tropic.Op.scaleMul q6 2 P q3 1 2 rfl (Tropic.Op.castRow q6 2)
                                                     let q8 := Tropic.Step.one q6
                                                     have q9 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => 2) fun h => q8) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => P) fun h =>
                                                       Tropic.Op.sub q6 2 P)) }) 2 q3 23 rfl rfl
                                                     have q10 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => 2) fun h => q8) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => P) fun h =>
                                                       Tropic.Op.sub q6 2 P)) }) 3 P 23 rfl rfl
                                                     have q11 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 23 rfl rfl) P _ q10 _ _ (@Tropic.spot_intro q6 _ 0 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ P)) 2
                                                     have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q9 _ _ q10 _ _ q7) _ q11
                                                     have q13 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => 2) fun h => q8) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => P) fun h =>
                                                       Tropic.Op.sub q6 2 P)) }) 0 2 23 rfl rfl
                                                     have q14 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => 2) fun h => q8) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => P) fun h =>
                                                       Tropic.Op.sub q6 2 P)) }) 1 q8 23 rfl rfl
                                                     have q15 := Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ (Tropic.Op.castRow q6 2)
                                                     have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q15 2) _ q12
                                                     have q21 := fun (q19 : Tropic.Good q6 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q19)
                                                     have q23 := @Iff.mp _ (¬Tropic.Cmp q6 (hnatCast (Clock.S c)) (hnatCast (Clock.M c)) q8) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                                     have q32 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => 2) fun h => q8) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => P) fun h =>
                                                       Tropic.Op.sub q6 2 P)) }) 4 (Tropic.Op.sub q6 2 P) 23 rfl rfl
                                                     have q33 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 P)) (Tropic.Op.leSub q6 2 P) p
                                                     have q34 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q32 q33) 2
                                                     have q38 := fun (q1 : ¬0 < q4) => have q26 := (fun (q25 : ¬Tropic.Good q6 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ q4) q25) :); have q31 := (fun
                                                       (q17 : Tropic.Promo q6 true q8 q3) => have q22 := (Tropic.Step.cmp_link _ (Tropic.Step.two q6) _ _ (Tropic.Step.promo_cmp _ _ _ _ q17) q21 :); have q29 := (fun
                                                       (q18 : Tropic.Good q6 true false q3) => have q24 := (Tropic.Step.prod_sign q6 q3 (hnatCast (Clock.M c)) q4 rfl false false q18 (trop_hnatCast (Clock.M c)) :);
                                                       have q27 := (Tropic.Step.sign_zero _ _ q24 (Classical.byContradiction q26) :); (Tropic.Step.prod_nz q6 q3 (hnatCast (Clock.M c)) q4 rfl q22 (Tropic.Step.cmp_z _ _ _ _ q23) q27 :) :);
                                                       (Tropic.Step.promo_sign _ _ _ _ q17 (Tropic.Step.sign_cover _ _ q29) :) :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))
                                                       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q9 q31) _ q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q16) _ q35 :);
                                                       (Tropic.Lin.finish q6 ({ base := 23, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => 2) fun h => q8) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => P) fun h =>
                                                          Tropic.Op.sub q6 2 P)) }) true q8 true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) 2) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 2))) (Tropic.Pack.times
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) 2))) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2))) q36 3 (@Tropic.checked q6 _ _ 23 rfl rfl)
                                                          (Tropic.Step.pos_one q6) :)
                                                     exact Classical.byContradiction q38))).mp
  rw [mul_right_comm (2*P) _ P⁻¹,mul_assoc 2 P P⁻¹,mul_inv_cancel₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                        let q4 := Tropic.Step.one q3
                                                                        have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                        have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 P)
                                                                          fun h => P) }) 0 2 11 rfl rfl
                                                                        have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 P)
                                                                          fun h => P) }) 1 q4 11 rfl rfl
                                                                        have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                                                                        have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 P 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 P)
                                                                        have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                                        have q15 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 P)
                                                                          fun h => P) }) 3 P 11 rfl rfl
                                                                        have q16 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 P)
                                                                          fun h => P) }) 2 (Tropic.Op.sub q3 2 P) 11 rfl rfl
                                                                        have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 P)) (Tropic.Op.leSub q3 2 P) p
                                                                        have q20 := fun (q1 : ¬P ≠ 0) => have q13 := (fun (q11 : ¬Tropic.Good q3 false false P) => have q12 := (@Iff.mpr _ (¬Tropic.Good q3 false false P) (Iff.refl
                                                                          (¬P = 0)) q11 :); (q1 q12 :) :); have q14 := (Tropic.Step.of_zero q3 P true (Classical.byContradiction q13) :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q14) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                          (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 q17) :);
                                                                          (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 P) fun h =>
                                                                             P) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q18) 1
                                                                             (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                        exact Classical.byContradiction q20))]
  have l : P ≤ 2*P := by linarith
  linarith only [r,v.bills i hx l le_rfl,v.bills i hy l le_rfl,
    show 1 ≤ (c.M : ℝˢ) by (set_option backward.isDefEq.respectTransparency false in
                            let q2 : (Hy ℝ) := hnatCast (Clock.M c)
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Tropic.Step.one q5
                            have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                            have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q6 q2) }) 2 (Tropic.Op.sub q5 q6 q2) 7 rfl rfl
                            have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q6 q2) }) 1 q2 7 rfl rfl
                            have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q6 q2) }) 0 q6 7 rfl rfl
                            have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q5 q6 q2)
                            have q14 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
                            have q22 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.S c)) q2 q6) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                            have q23 := fun (q20 : Tropic.Good q5 true true q2) => have q21 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (Clock.M c)) q20 :); (Tropic.Step.cmp_z _ _ _ _ q22 q21 :)
                            have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q6 q2) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                            have q29 := fun (q1 : ¬1 ≤ q2) => have q17 := (fun (q15 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q6 q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q2) (@Tropic.Step.sign_cover q5 _ q15)) :);
                              have q18 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q10 (Classical.byContradiction q17) :); have q25 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.spot (Nat.pow 7 2)) q18 :); (Tropic.Lin.finish q5
                              ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q6 q2) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.plus
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q23 :) :);
                              have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.twoMark q5 (hnatCast (Clock.S c))) :);
                              have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q11 q22 q8 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                            exact Classical.byContradiction q29)]
end OK
end OAI.NumberTheory.EllipticRank.SAM
