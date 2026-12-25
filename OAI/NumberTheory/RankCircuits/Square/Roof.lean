-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Square.HPrime
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

/-- Parameters on a finest HX scale `G`. Asymptotic degree laws at `h`,
rebates at `r`. -/
structure Roof (G : Scale) where
  h : Scale
  r : Scale
  gaps : ⊥ < r ∧ r < h ∧ h < G
  bar : ℝˢ
  bar_bounds : 0 < bar ∧ r.Mod bar
  primes : HFinset hPrimes
  [small : r.Light primes]
  pays : HFinset hPrimes
  only {p} : p ∈ pays → p ∈ primes

namespace Roof

attribute [instance] small

variable {G : Scale} (t : Roof G)


/-- Trigger the gap facts from the occurrence of `t.r.v`. -/
theorem gaps_r :
    1 ≺ t.r.v ∧ 1 ≺ₐ[t.r.v] t.h.v ∧ 1 ≺ₐ[t.h.v] G.v := by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                           have q7 := fun (q3 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q3)
                                                           let q8 := Tropic.Step.one q5
                                                           have q9 := Tropic.Step.cmp_link q5 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 2 q8 (And.right (Scale.v_of _ Scale.instBot._proof_1)) q7
                                                           have q11 := And.intro (And.left (And.right (@gaps G t))) (And.right (And.right (@gaps G t)))
                                                           have q14 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v ⊥) (Scale.v t.r) q8) (@Iff.refl _) (And.left (@gaps G t))
                                                           have q15 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q8) fun h => Scale.v t.r }) 1 (Scale.v t.r) 5 rfl rfl
                                                           have q16 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q8) fun h => Scale.v t.r }) 0 q8 5 rfl rfl
                                                           have q18 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q8) fun h => Scale.v t.r }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                           have q20 := fun (q1 : ¬(Much 2 1 (Scale.v t.r) ∧ Much (Scale.v t.r) 1 (Scale.v t.h) ∧ Much (Scale.v t.h) 1 (Scale.v G))) => have q13 := (fun (q10 : ¬Tropic.Cmp q5
                                                             (Tropic.Step.two q5) (Scale.v t.r) q8) => have q12 := (@And.intro (Much 2 1 (Scale.v t.r)) _ (@Iff.mpr _ _ (@Iff.refl _) q10) q11 :); (q1 q12 :) :);
                                                             have q17 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q16 (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q5 (Scale.v ⊥)) :);
                                                             have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q15 q14 q9 _ q17 q18 :); (Tropic.Mag.finish _ _ q19 :)
                                                           exact Classical.byContradiction q20)

/-- Trigger the gap facts from `t.h.v`. -/
theorem gaps_h :
    1 ≺ₐ[t.h.v] G.v ∧ 1 ≺ₐ[t.r.v] t.h.v ∧ 1 ≺ t.r.v := by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           have q3 := And.intro (@And.left _ _ (@And.right _ _ (@gaps_r G t))) (@And.left _ _ (@gaps_r G t))
                                                           have q4 := And.intro (@And.right _ _ (@And.right _ _ (@gaps_r G t))) q3
                                                           have q5 := fun (q1 : ¬(Much (Scale.v t.h) 1 (Scale.v G) ∧ Much (Scale.v t.r) 1 (Scale.v t.h) ∧ Much 2 1 (Scale.v t.r))) => q1 q4
                                                           exact Classical.byContradiction q5)


instance primes_light : G.Light t.primes :=
  ⟨by (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Hy ℝ) := hnatCast (HFinset.card t.primes)
       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
       let q5 := Tropic.Step.one q4
       have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.v G) fun h => Tropic.Step.cost q4 (Scale.v G))) (Tropic.fork q4 3 (fun h => q2) (Tropic.fork q4 4
         (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4 (Scale.v t.h))) }) 2 (Tropic.Step.cost q4 (Scale.v G)) 7 rfl rfl
       have q8 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v t.h) (Scale.v G)) (Scale.v t.r))
       have q9 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q8)
       have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v t.h) (Scale.v G) q5) (Iff.refl (¬Grow (Scale.v t.h) (Scale.v G) 1)) (@And.left _ _ (@gaps_h G t))
       have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.v G) fun h => Tropic.Step.cost q4 (Scale.v G))) (Tropic.fork q4 3 (fun h => q2)
         (Tropic.fork q4 4 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4 (Scale.v t.h))) }) 1 (Scale.v G) 7 rfl rfl
       have q12 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v t.h) (Scale.v G)) (Scale.v t.r))
       have q13 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q11 _ _ q7 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q10) q12
       have q14 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q7 q9) _ q13
       have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl))) _ q14
       have q16 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.v G) fun h => Tropic.Step.cost q4 (Scale.v G))) (Tropic.fork q4 3 (fun h => q2)
         (Tropic.fork q4 4 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4 (Scale.v t.h))) }) 0 q5 7 rfl rfl
       have q17 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.v G) fun h => Tropic.Step.cost q4 (Scale.v G))) (Tropic.fork q4 3 (fun h => q2) (Tropic.fork q4 4
         (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4 (Scale.v t.h))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
       have q20 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v t.r) (Scale.v t.h) q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_h G t)))
       have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q16)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _
         (Tropic.Mag.leftMark _ _ _ _ q8))) _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) (@Tropic.Step.cost_lb q4 _) (@Tropic.Step.cmp_z q4 _ _ q5 q20) q12))
       have q24 := fun (q1 : ¬Scale.Mod G q2) => have q6 := (Tropic.Step.cmp_link q4 (Scale.v t.r) q2 q5 (@Scale.light_mod _ _ _ (@small G t)) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :);
         have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q11 q10 q6 _ q15 q17 :); have q19 := (Tropic.Mag.joinOut _ _ _ _ q18 (@Tropic.Mag.forceOut q4 _ _ _ q5 _ q16 q2 _ (@Tropic.spot_intro q4 _ 3 q2 7 rfl rfl) q1 q6 _
         (@Tropic.Mag.weak q4 _ _ _ q2 _ (@Tropic.spot_intro q4 _ 3 q2 7 rfl rfl) q5 _ q16 (@Scale.light_mod _ _ _ (@small G t)) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (@Tropic.Mag.rightMark q4 _ _ _ q8))
         (@Tropic.checked q4 _ _ 7 rfl rfl)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) q20 q6 _ q21 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q22) :)
       exact Classical.byContradiction q24)⟩

theorem pays_subset : t.pays ⊆ t.primes := fun _ => t.only

instance pays_small : t.r.Light t.pays := Scale.light_of_subset t.pays_subset
instance pays_light : G.Light t.pays := Scale.light_of_subset t.pays_subset

end Roof
end OAI.NumberTheory.RankCircuits.Square
