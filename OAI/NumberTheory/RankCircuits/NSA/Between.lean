-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Scale
public import OAI.NumberTheory.RankCircuits.NSA.Saturation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

namespace Scale
open Growth

private theorem dense_aux (G : Scale) (b : ℝˢ) (hp : 0 < b)
    (h : 1 ≺ₐ[G.v] b) (hb : b ≼ₐ[horizonH] 1) :
    ∃ H, G < H ∧ 1 ≺ₐ[H.v] b := by
    have g : 1 < G.v := by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                            let q4 := Tropic.Step.one q3
                            have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q6 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (v G) q4) fun h => q4) (Tropic.fork q3 2 (fun h => v G) (Tropic.fork q3 3 (fun h => 2) fun h =>
                              Tropic.Op.sub q3 2 (v G))) }) 0 (Tropic.Op.sub q3 (v G) q4) 13 rfl rfl
                            have q7 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (v G) q4) fun h => q4) (Tropic.fork q3 2 (fun h => v G) (Tropic.fork q3 3 (fun h => 2) fun h =>
                              Tropic.Op.sub q3 2 (v G))) }) 1 q4 13 rfl rfl
                            have q8 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (v G) q4) fun h => q4) (Tropic.fork q3 2 (fun h => v G) (Tropic.fork q3 3 (fun h => 2) fun h =>
                              Tropic.Op.sub q3 2 (v G))) }) 2 (v G) 13 rfl rfl
                            have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q3 (v G) q4)
                            have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 13 rfl rfl) q4 _ q7 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 _ _ _
                              (@Tropic.spot_intro q3 _ 4 _ 13 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro q3 _ 3 _ 13 rfl rfl) (@Tropic.Op.subRow q3 _ _))
                            have q11 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                            have q15 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (v G) q4) fun h => q4) (Tropic.fork q3 2 (fun h => v G) (Tropic.fork q3 3 (fun h => 2) fun h =>
                              Tropic.Op.sub q3 2 (v G))) }) 4 (Tropic.Op.sub q3 2 (v G)) 13 rfl rfl
                            have q16 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (v G))) (Tropic.Op.leSub q3 2 (v G)) (two_le G)
                            have q19 := fun (q1 : ¬1 < v G) => have q13 := (fun (q12 : ¬Tropic.Op.le q3 (v G) q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 q4 _) q12) :); have q14 := (@Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3
                              (v G) q4)) (Tropic.Op.leSub q3 (v G) q4) (Classical.byContradiction q13) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q6 q14)
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q16) :);
                              (Tropic.Lin.finish q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (v G) q4) fun h => q4) (Tropic.fork q3 2 (fun h => v G) (Tropic.fork q3 3 (fun h => 2) fun h =>
                                 Tropic.Op.sub q3 2 (v G))) }) true q4 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 1)
                                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q17) 0
                                 (@Tropic.checked q3 _ _ 13 rfl rfl) (Tropic.Step.pos_one q3) :)
                            exact Classical.byContradiction q19)
    obtain ⟨t,ht⟩ := saturation
      (fun n t => 2 ≤ t ∧ G.v ^ n < t ∧ t ^ n < b)
      (by intro; (rename_i p4_1; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
                    (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 2) J) ‹Plot x›))) (Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ =>
        ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (v G ^ p4_1)) J) ‹Plot x›))) (Transfer.Prog.plot_readProp
        ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
        ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ p4_1) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›))) (legal_auto b J)))))) (by
        intro n
        refine ⟨G.v ^ (n+1),fun m hm => ⟨?_,pow_lt_pow_right₀ g (by omega),?_⟩⟩
        · exact G.two_le.trans (le_self_pow₀ g.le (by omega))
        · have := ((show G.Mod G.v by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                       have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (v G) b (Tropic.Step.one q3)) (Iff.refl (¬Grow (v G) b 1)) h
                                       have q5 := Tropic.Step.cmp_link q3 horizonH b (Tropic.Step.one q3) hb (Tropic.Step.cmp_z _ _ _ _ q4)
                                       have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => v G) fun h => Tropic.Step.cost q3 (v G)) }) 0
                                         (Tropic.Step.one q3) 7 rfl rfl
                                       have q7 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.ofOne _ _ _ q6)
                                       have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => v G) fun h => Tropic.Step.cost q3 (v G)) }) 2 (Tropic.Step.cost q3
                                         (v G)) 7 rfl rfl
                                       have q9 := Tropic.Mag.marked _ _ _ _ _ q8 (Tropic.Mag.rootMark q3 (v G))
                                       have q13 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => v G) fun h => Tropic.Step.cost q3 (v G)) }) 1 (v G) 7 rfl rfl
                                       have q14 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => v G) fun h => Tropic.Step.cost q3 (v G)) }) (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                       have q16 := fun (q1 : ¬Mod G (v G)) => have q10 := (Tropic.Step.cmp_z q3 (v G) (v G) (Tropic.Step.one q3) q1 :); have q11 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _
                                         (@Tropic.spot_intro q3 _ 1 _ 7 rfl rfl) _ _ q8 (Tropic.Step.cost_lb q3 (v G)) q10 (Tropic.Mag.twoMark q3 (v G)) :); have q12 := (Tropic.Mag.plus _ _ _ _ q7 _ (Tropic.Mag.plus _ _ _ _ q9 _ q11) :);
                                         have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q13 q1 q5 _ q12 q14 :); (Tropic.Mag.finish _ _ q15 :)
                                       exact Classical.byContradiction q16)).pow (n+1)).pow m
          (set_option backward.isDefEq.respectTransparency false in
           let q2 := (v G ^ (n + 1)) ^ m
           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
           have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) b (Tropic.Step.one q4)) (Iff.refl (¬Grow (v G) b 1)) h
           have q6 := Tropic.Step.cmp_link q4 horizonH b (Tropic.Step.one q4) hb (Tropic.Step.cmp_z _ _ _ _ q5)
           have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => b) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 b q2) }) 3
             (Tropic.Op.sub q4 b q2) 7 rfl rfl
           have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => b) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 b q2) }) 2 q2 7 rfl rfl
           have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => b) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 b q2) }) 0
             (Tropic.Step.one q4) 7 rfl rfl
           have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => b) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 b q2) }) 1 b 7 rfl rfl
           have q23 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => b) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 b q2) }) (Tropic.Pack.plus
             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
           have q25 := fun (q1 : ¬q2 < b) => have q9 := (fun (q8 : ¬Tropic.Op.le q4 b q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 q2 b) q8) :); have q10 := (@Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 b q2))
             (Tropic.Op.leSub q4 b q2) (Classical.byContradiction q9) :); have q15 := (fun (q7 : ¬Tropic.Promo q4 true b q2) => have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
             (@Tropic.Lin.ofNotPromo q4 _ b _ q2 _ (@Tropic.spot_intro q4 _ 2 q2 7 rfl rfl) q7) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ b _ _ _ q11 q10) :); have q13 := (Tropic.Lin.plus _ _ _ _ _
             (@Tropic.Lin.ofZero q4 _ _ b _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q4 _ 2 q2 7 rfl rfl) b _ (@Tropic.spot_intro q4 _ 1 b 7 rfl rfl) (@Tropic.Op.subRow q4 b q2))) _ q12 :);
             (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => b) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 b q2) }) true b true (Tropic.Pack.spot
             (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 b 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q13 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _
             (@Tropic.Op.ltNot q4 _ b) hp) :) :); have q16 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q15) :); have q17 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q16 (Tropic.Step.cmp_z _ _ _ _ q5) :);
             have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ q19 this q17 (Tropic.Mag.rootMark q4 (v G)) :); have q21 := (Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.weak q4 _ _ _ b _ (@Tropic.spot_intro q4 _ 1 b 7 rfl rfl) q2 _ q18 q16
             (Tropic.Step.cmp_z _ _ _ _ q5) (@Tropic.Mag.twoMark q4 _)) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q22 q5 q6 _ q21 q23 :); (Tropic.Mag.finish _ _ q24 :)
           exact Classical.byContradiction q25))
    have u : 1 ≺ₐ[t] b := by
      have ht2 := (ht 0).1
      intro ⟨n,h⟩
      apply not_le_of_gt (ht n).2.2
      simpa [abs_of_pos (show 0 < b by (set_option backward.isDefEq.respectTransparency false in
                                        exact Classical.byContradiction (fun (q1 : ¬0 < b) => q1 hp))), abs_of_pos (show 0 < t by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                                   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                                                   let q4 := Tropic.Step.one q3
                                                                                                                                   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                                   have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2
                                                                                                                                     (fun h => Tropic.Op.sub q3 2 t) fun h => t) }) 0 2 11 rfl rfl
                                                                                                                                   have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2
                                                                                                                                     (fun h => Tropic.Op.sub q3 2 t) fun h => t) }) 1 q4 11 rfl rfl
                                                                                                                                   have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                                                                                                                                   have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _
                                                                                                                                     (@Tropic.spot_intro q3 _ 3 t 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 t)
                                                                                                                                   have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                                                                                                   have q13 := Tropic.spot_intro q3
                                                                                                                                     ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2
                                                                                                                                     (fun h => Tropic.Op.sub q3 2 t) fun h => t) }) 3 t 11 rfl rfl
                                                                                                                                   have q15 := Tropic.spot_intro q3
                                                                                                                                     ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2
                                                                                                                                     (fun h => Tropic.Op.sub q3 2 t) fun h => t) }) 2 (Tropic.Op.sub q3 2 t) 11 rfl rfl
                                                                                                                                   have q16 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 t)) (Tropic.Op.leSub q3 2 t) ht2
                                                                                                                                   have q19 := fun (q1 : ¬0 < t) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true t) => q1 (@Iff.mpr _ _
                                                                                                                                     (@Tropic.Op.ltNot q3 _ t) q11) :); have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13
                                                                                                                                     (Classical.byContradiction q12) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 11 3))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                                                                     (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q16) :);
                                                                                                                                     (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2
                                                                                                                                        (fun h => Tropic.Op.sub q3 2 t) fun h => t) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                                                                        (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                                        (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                        (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                        (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q17) 1
                                                                                                                                        (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                                                                                   exact Classical.byContradiction q19)),
        max_eq_right ht2] using h

    refine ⟨of (h := by (set_option backward.isDefEq.respectTransparency false in
               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
               let q4 := Tropic.Step.one q3
               have q5 := @Iff.mp _ (¬Tropic.Cmp q3 t b q4) (Iff.refl (¬Grow t b 1)) u
               have q6 := Tropic.Step.cmp_link q3 horizonH b q4 hb (Tropic.Step.cmp_z _ _ _ _ q5)
               have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 horizonH) fun h => q4) (Tropic.fork q3 2 (fun h => horizonH) fun h => b) }) 1 q4 7 rfl rfl
               have q8 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q7)
               have q12 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) horizonH
               have q14 := fun (q11 : Tropic.Good q3 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q3 true true horizonH) q12 (And.left horizon_inf) (Tropic.Step.of_zero q3 horizonH true q11)
               let q17 := Tropic.Step.two q3
               have q18 := Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.cost_lb q3 horizonH) q14
               have q20 := Tropic.Mag.ofUnit _ _ (v G) _ q8
               have q24 := fun (q16 : Tropic.Cmp q3 q17 (Tropic.Step.cost q3 horizonH) q4) => have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ _ q7 q16 q18 (Tropic.Mag.twoMark q3 (v G)) :);
                 have q21 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q20 _ q19) (@Tropic.checked q3 _ _ 7 rfl rfl) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _
                 (@Tropic.spot_intro q3 _ 3 b 7 rfl rfl) _ _ q7 hb (Tropic.Step.cmp_z _ _ _ _ q5) q21 :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ (@Tropic.spot_intro q3 _ 3 b 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q6 _ q22
                 (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :)
               have q25 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 horizonH) fun h => q4) (Tropic.fork q3 2 (fun h => horizonH) fun h => b) }) 0
                 (Tropic.Step.cost q3 horizonH) 7 rfl rfl
               have q26 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 horizonH) fun h => q4) (Tropic.fork q3 2 (fun h => horizonH) fun h => b) }) 2 horizonH 7 rfl rfl
               have q27 := Tropic.Mag.weak _ _ _ q17 _ _ q25 _ _ q26 (Tropic.Step.cost_ub _ _ q24) q18 (Tropic.Mag.twoMark q3 t)
               have q28 := Tropic.Mag.ofUnit q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 horizonH) fun h => q4) (Tropic.fork q3 2 (fun h => horizonH) fun h => b) }) t (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 7 1))) q8
               have q31 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 horizonH) fun h => q4) (Tropic.fork q3 2 (fun h => horizonH) fun h => b) }) 3 b 7 rfl rfl
               have q33 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 horizonH) fun h => q4) (Tropic.fork q3 2 (fun h => horizonH) fun h => b) }) (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
               have q35 := fun (q1 : ¬BelowHorizon t) => have q10 := (fun (q9 : ¬Tropic.Cmp q3 t horizonH q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) _ _ q7
                 (Classical.byContradiction q10) q14 (Tropic.Mag.rootMark q3 t) :); have q29 := (Tropic.Mag.plus _ _ _ _ q15 _ q27 :); have q30 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _
                 (Tropic.Mag.plus _ _ _ _ q28 _ q29) (@Tropic.checked q3 _ _ 7 rfl rfl) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q7 hb (Tropic.Step.cmp_z _ _ _ _ q5) q30 :);
                 have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q31 q5 q6 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
               exact Classical.byContradiction q35)) t, ?_, by (set_option backward.isDefEq.respectTransparency false in
                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                let q5 := Tropic.Step.one q4
                                                                have q6 := @Iff.mp _ (¬Tropic.Cmp q4 t b q5) (Iff.refl (¬Grow t b 1)) u
                                                                have q7 := Tropic.Step.cmp_link q4 horizonH b q5 hb (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 horizonH) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                  horizonH) fun h => b) }) 1 q5 7 rfl rfl
                                                                have q9 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q8)
                                                                have q13 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) horizonH
                                                                have q15 := fun (q12 : Tropic.Good q4 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q4 true true horizonH) q13 (And.left horizon_inf)
                                                                  (Tropic.Step.of_zero q4 horizonH true q12)
                                                                let q18 := Tropic.Step.two q4
                                                                have q19 := Tropic.Step.cmp_link _ q18 _ _ (Tropic.Step.cost_lb q4 horizonH) q15
                                                                have q21 := Tropic.Mag.ofUnit _ _ (v G) _ q9
                                                                have q25 := fun (q17 : Tropic.Cmp q4 q18 (Tropic.Step.cost q4 horizonH) q5) => have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) _ _ q8 q17 q19
                                                                  (Tropic.Mag.twoMark q4 (v G)) :); have q22 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q21 _ q20)
                                                                  (@Tropic.checked q4 _ _ 7 rfl rfl) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 b 7 rfl rfl) _ _ q8 hb (Tropic.Step.cmp_z _ _ _ _ q6) q22 :);
                                                                  have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 3 b 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q7 _ q23 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                                                  (Tropic.Mag.finish _ _ q24 :)
                                                                have q26 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 horizonH) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                  horizonH) fun h => b) }) 0 (Tropic.Step.cost q4 horizonH) 7 rfl rfl
                                                                have q27 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 horizonH) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                  horizonH) fun h => b) }) 2 horizonH 7 rfl rfl
                                                                have q28 := Tropic.Mag.weak _ _ _ q18 _ _ q26 _ _ q27 (Tropic.Step.cost_ub _ _ q25) q19 (Tropic.Mag.twoMark q4 t)
                                                                have q29 := Tropic.Mag.ofUnit q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 horizonH) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                  horizonH) fun h => b) }) t (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9
                                                                have q32 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 horizonH) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                  horizonH) fun h => b) }) 3 b 7 rfl rfl
                                                                have q34 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 horizonH) fun h => q5) (Tropic.fork q4 2 (fun h => horizonH)
                                                                  fun h => b) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                                have q36 := fun (q2 : ¬BelowHorizon t) => have q11 := (fun (q10 : ¬Tropic.Cmp q4 t horizonH q5) => q2 (@Iff.mpr _ _ (@Iff.refl _) q10) :);
                                                                  have q16 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _ _ q8 (Classical.byContradiction q11) q15 (Tropic.Mag.rootMark q4 t) :);
                                                                  have q30 := (Tropic.Mag.plus _ _ _ _ q16 _ q28 :); have q31 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q29 _ q30)
                                                                  (@Tropic.checked q4 _ _ 7 rfl rfl) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ q8 hb (Tropic.Step.cmp_z _ _ _ _ q6) q31 :);
                                                                  have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q32 q6 q7 _ q33 q34 :); (Tropic.Mag.finish _ _ q35 :)
                                                                have q37 := Classical.byContradiction q36
                                                                let q38 := v (of t q37)
                                                                let q41 := Tropic.Step.cost q4 q38
                                                                have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                have q43 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q41) (Tropic.fork q4 1 (fun h => q5) fun h => q38)) (Tropic.fork q4 3
                                                                  (fun h => b) (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 q38)) }) 1 q5 11 rfl rfl
                                                                have q44 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q43)
                                                                have q48 := fun (q46 : Tropic.Good q4 false false q41) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q46)
                                                                have q55 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q41) (Tropic.fork q4 1 (fun h => q5) fun h => q38)) (Tropic.fork q4 3
                                                                  (fun h => b) (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 q38)) }) 0 q41 11 rfl rfl
                                                                have q56 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q41) (Tropic.fork q4 1 (fun h => q5) fun h => q38)) (Tropic.fork q4 3
                                                                  (fun h => b) (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 q38)) }) 2 q38 11 rfl rfl
                                                                have q59 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q5 _ q43 1 2
                                                                  (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q38 _ q56 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl)
                                                                  (@Tropic.Op.subRow q4 _ q38)))
                                                                have q60 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q41) (Tropic.fork q4 1 (fun h => q5) fun h => q38)) (Tropic.fork q4 3
                                                                  (fun h => b) (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 q38)) }) 5 (Tropic.Op.sub q4 2 q38) 11 rfl rfl
                                                                have q61 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q38)) (Tropic.Op.leSub q4 2 q38) (@two_le _)
                                                                have q64 := fun (q58 : ¬Tropic.Promo q4 true q5 q38) => have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q56 q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q60 q61) :);
                                                                  (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q41) (Tropic.fork q4 1 (fun h => q5) fun h => q38)) (Tropic.fork q4 3 (fun h => b)
                                                                     (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 q38)) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) q43 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q62) 1
                                                                     (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                have q65 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64)
                                                                have q66 := Tropic.Mag.weak _ _ _ _ _ _ q56 _ _ q43 (@And.left _ _ (@v_of t q37)) (Tropic.Step.cmp_link _ q18 _ _ q65 q7) (Tropic.Mag.rootMark q4 t)
                                                                have q67 := Tropic.Mag.ofUnit q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q41) (Tropic.fork q4 1 (fun h => q5) fun h => q38)) (Tropic.fork q4 3
                                                                  (fun h => b) (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 q38)) }) t (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q44
                                                                have q70 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q41) (Tropic.fork q4 1 (fun h => q5) fun h => q38)) (Tropic.fork q4 3
                                                                  (fun h => b) (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 q38)) }) 3 b 11 rfl rfl
                                                                have q73 := fun (q1 : ¬Much q38 1 b) => have q40 := (fun (q39 : ¬Tropic.Cmp q4 q38 b q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q54 := (fun
                                                                  (q45 : Tropic.Cmp q4 q18 q41 q5) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q41 11 rfl rfl) _ _ q43 q45 q48 (Tropic.Mag.twoMark q4 (v G)) :);
                                                                  have q50 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ q44) _ q49 :); have q51 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q41 11 rfl rfl) _ q50
                                                                  (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 b 11 rfl rfl) _ _ q43 (Classical.byContradiction q40)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q6) q51 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ (@Tropic.spot_intro q4 _ 3 b 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q7 _ q52
                                                                  (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :) :); have q57 := (Tropic.Mag.weak _ _ _ q18 _ _ q55 _ _ q56 (Tropic.Step.cost_ub _ _ q54) q48
                                                                  (Tropic.Mag.twoMark q4 t) :); have q68 := (Tropic.Mag.plus _ _ _ _ q57 _ q66 :); have q69 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _
                                                                  (Tropic.Mag.plus _ _ _ _ q67 _ q68) (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ q70 _ _ q43 (Classical.byContradiction q40)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q6) q69 :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q4 _ 3 b 11 rfl rfl) q6 q7 _ q71 (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :)
                                                                exact Classical.byContradiction q73)⟩
    · rw [← not_le, of_le, mod_iff]
      exact fun ⟨n,h⟩ => (not_lt_of_ge h) ((ht n).2.1.trans_le (le_abs_self _))


/-- Between any two scales there is another. -/
instance : DenselyOrdered Scale where
  dense G H h := by
    obtain ⟨K,lo,hi⟩ := dense_aux G H.v (by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                             let q4 := Tropic.Step.one q3
                                             have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v H)) fun h =>
                                               v H) }) 0 2 11 rfl rfl
                                             have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v H)) fun h =>
                                               v H) }) 1 q4 11 rfl rfl
                                             have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                                             have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 (v H))
                                             have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                             have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v H)) fun h => v H) }) 3
                                               (v H) 11 rfl rfl
                                             have q15 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v H)) fun h => v H) }) 2
                                               (Tropic.Op.sub q3 2 (v H)) 11 rfl rfl
                                             have q16 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (v H))) (Tropic.Op.leSub q3 2 (v H)) (two_le H)
                                             have q19 := fun (q1 : ¬0 < v H) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (v H)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q11) :);
                                               have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 (Classical.byContradiction q12) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q14
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q16) :);
                                               (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v H)) fun h => v H) }) true q4 true
                                                  (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1)
                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                  (Tropic.Lin.plus _ _ _ _ _ q10 _ q17) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                             exact Classical.byContradiction q19)) h (by (set_option backward.isDefEq.respectTransparency false in
                                                                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                          have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                          have q8 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) horizonH
                                                                                          have q10 := fun (q7 : Tropic.Good q4 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q4 true true horizonH) q8 (And.left horizon_inf)
                                                                                            (Tropic.Step.of_zero q4 horizonH true q7)
                                                                                          let q11 := Tropic.Step.two q4
                                                                                          have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => horizonH)
                                                                                                                                (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 horizonH) (Tropic.fork q4 3 (fun h => v H) fun h =>
                                                                                            Tropic.Step.cost q4 (v H))) }) 1 horizonH 7 rfl rfl
                                                                                          have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => horizonH)
                                                                                                                                (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 horizonH) (Tropic.fork q4 3 (fun h => v H) fun h =>
                                                                                            Tropic.Step.cost q4 (v H))) }) 2 (Tropic.Step.cost q4 horizonH) 7 rfl rfl
                                                                                          have q14 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (v H) horizonH)
                                                                                          have q15 := Tropic.Mag.weak _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Step.cost_lb q4 horizonH) q10 q14
                                                                                          have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _
                                                                                            (@Tropic.Mag.rootMark q4 _))) _ q15
                                                                                          have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q16
                                                                                          have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => horizonH)
                                                                                                                                (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 horizonH) (Tropic.fork q4 3 (fun h => v H) fun h =>
                                                                                            Tropic.Step.cost q4 (v H))) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                                                          have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (v H) horizonH (Tropic.Step.one q4)) (Iff.refl (¬Grow (v H) horizonH 1)) (below H)
                                                                                          have q20 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => horizonH)
                                                                                                                             (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 horizonH) (Tropic.fork q4 3 (fun h => v H) fun h =>
                                                                                            Tropic.Step.cost q4 (v H))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                                                          have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q12 q19 q6 _ q17 q20
                                                                                          have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) (v H) (Tropic.Step.one q4)) (Iff.refl (¬Grow (v G) (v H) 1)) h
                                                                                          have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => horizonH)
                                                                                                                                (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 horizonH) (Tropic.fork q4 3 (fun h => v H) fun h =>
                                                                                            Tropic.Step.cost q4 (v H))) }) 3 (v H) 7 rfl rfl
                                                                                          have q24 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => horizonH)
                                                                                                                                (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 horizonH) (Tropic.fork q4 3 (fun h => v H) fun h =>
                                                                                            Tropic.Step.cost q4 (v H))) }) 4 (Tropic.Step.cost q4 (v H)) 7 rfl rfl
                                                                                          have q25 := Tropic.Mag.weak _ _ _ q11 _ _ q23 _ _ q24 (Tropic.Step.cost_lb q4 (v H)) (Tropic.Step.cmp_z _ _ _ _ q22) q14
                                                                                          have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _
                                                                                            (@Tropic.Mag.rootMark q4 _))) _ q25
                                                                                          have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q18)) _ q26
                                                                                          have q30 := fun (q1 : ¬Grow horizonH (v H) 1) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _
                                                                                            (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q1 q6 _ q27 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                                                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q28) :)
                                                                                          exact Classical.byContradiction q30))
    exact ⟨K,lo,hi⟩

instance : NoMaxOrder Scale where
  exists_gt G := by
    obtain ⟨K,lo,_⟩ := dense_aux G horizonH (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := fun (q1 : ¬0 < horizonH) => q1 (And.left horizon_inf)
                                                 exact Classical.byContradiction q2)) G.below (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                   have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                                   have q8 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) horizonH
                                                                                                   have q10 := fun (q7 : Tropic.Good q4 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q4 true true horizonH) q8
                                                                                                     (And.left horizon_inf) (Tropic.Step.of_zero q4 horizonH true q7)
                                                                                                   have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => horizonH)
                                                                                                     fun h => Tropic.Step.cost q4 horizonH) }) 1 horizonH 7 rfl rfl
                                                                                                   have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => horizonH)
                                                                                                     fun h => Tropic.Step.cost q4 horizonH) }) 2 (Tropic.Step.cost q4 horizonH) 7 rfl rfl
                                                                                                   have q13 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q11 _ _ q12 (Tropic.Step.cost_lb q4 horizonH) q10 (Tropic.Mag.twoMark q4 horizonH)
                                                                                                   have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rootMark q4 _)) _ q13
                                                                                                   have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q14
                                                                                                   have q16 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => horizonH)
                                                                                                     fun h => Tropic.Step.cost q4 horizonH) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                                                                   have q17 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => horizonH)
                                                                                                     fun h => Tropic.Step.cost q4 horizonH) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                                                                   have q19 := fun (q1 : ¬Grow horizonH horizonH 1) => have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q11 q1 q6 _ q15 q17 :);
                                                                                                     (Tropic.Mag.finish _ _ q18 :)
                                                                                                   exact Classical.byContradiction q19))
    exact ⟨K,lo⟩

def mid (G H : Scale) : Scale := if h : G < H then (exists_between h).choose else G

theorem mid_gap {G H} (h : G < H) :
    (1 ≺ₐ[G.v] (mid G H).v) ∧ (1 ≺ₐ[(mid G H).v] H.v) := by
  unfold mid
  rw [dif_pos h]
  exact (exists_between h).choose_spec

end Scale

end OAI.NumberTheory.RankCircuits.NSA
