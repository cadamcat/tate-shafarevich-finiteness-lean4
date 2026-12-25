-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.RankCircuits.Lens.Cell
public import OAI.NumberTheory.RankCircuits.NSA.CapMesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA.Scale
open Growth

variable (G : Scale)

/-- Mesh for ceilings of nonnegative quantities. -/
def upper (i : MeshIndex) := G.capMesh i + horizonH⁻¹ * G.v

theorem legal_upper : Legal G.upper := by unfold upper; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
  (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_capMesh J) ‹Plot x›)) (legal_auto (horizonH⁻¹ * v G) J))

set_option maxHeartbeats 4000000 in
theorem choice :
    ∃ f : ℝˢ ⟶ᵢ MeshIndex, ∀ x, 0 ≤ x → x ≤ G.v →
      |G.capMesh (f x) - x| ≤ horizonH⁻¹ * G.v := by
  have h : ∀ x, ∃ i, 0 ≤ x → x ≤ G.v → |G.capMesh i - x| ≤ horizonH⁻¹ * G.v := by
    intro x
    by_cases l : 0 ≤ x ∧ x ≤ G.v
    · obtain ⟨i,h⟩ := approx_meshWeight (x := x / G.v) (by (set_option backward.isDefEq.respectTransparency false in
                                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                            have q5 := Tropic.Step.inv_good q4 (v G) (Tropic.Op.inv q4 (v G)) rfl true false
                                                            have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 x (v G)) (Tropic.fork q4 1 (fun h => v G) fun h => x) }) 1 (v G) 7 rfl rfl
                                                            have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 x (v G)) (Tropic.fork q4 1 (fun h => v G) fun h => x) }) 0 (Tropic.Op.sub q4 x
                                                              (v G)) 7 rfl rfl
                                                            have q11 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 x (v G))) (Tropic.Op.leSub q4 x (v G)) (And.right l)
                                                            have q13 := Tropic.Lin.ofZero _ _ true x _ (@Tropic.Lin.radd q4 _ _ _ q10 _ _ q8 x _ (@Tropic.spot_intro q4 _ 2 x 7 rfl rfl) (@Tropic.Op.subRow q4 x _))
                                                            have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 x (v G)) (Tropic.fork q4 1 (fun h => v G) fun h => x) }) 2 x 7 rfl rfl
                                                            have q18 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 x (v G)) (Tropic.fork q4 1 (fun h => v G) fun h => x) }) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 7 2))) 1))) 7 rfl rfl
                                                            have q20 := fun (q1 : ¬0 ≤ x / v G) => have q7 := (fun (q2 : Tropic.Good q4 true false (v G)) => have q6 := (Tropic.Step.prod_sign q4 x (Tropic.Op.inv q4 (v G)) (x / v G)
                                                              (Tropic.Op.divRow q4 x (v G)) false false (And.left l) (Iff.mpr q5 q2) :); (q1 q6 :) :); have q9 := (Tropic.Lin.ofGood _ _ true x true _ _ q8 (Tropic.Step.sign_cover _ _ q7) :);
                                                              have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                              (Tropic.Lin.ofGood _ _ _ x _ _ _ q10 q11) :); have q16 := (fun (q14 : Tropic.Good q4 true true x) => have q15 := (Tropic.Step.prod_sign q4 x (Tropic.Op.inv q4 (v G)) (x / v G)
                                                              (Tropic.Op.divRow q4 x (v G)) true true q14 (@Iff.mpr _ _ (@Tropic.Step.inv_good q4 _ _ rfl _ _) (Tropic.Step.sign_cover _ _ q7)) :); (q1 q15 :) :);
                                                              (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 x (v G)) (Tropic.fork q4 1 (fun h => v G) fun h => x) }) true x true (Tropic.Pack.spot
                                                                 (Nat.pow 7 2)) q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))))
                                                                 (Tropic.Lin.plus _ _ _ _ _ q13 _ q12) 0 q18 q16 :)
                                                            exact Classical.byContradiction q20)) (by rw [div_le_one (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                          let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                                          let q4 := Tropic.Step.one q3
                                                                                                                          have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                          have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2
                                                                                                                            (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 0 2 11 rfl rfl
                                                                                                                          have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2
                                                                                                                            (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 1 q4 11 rfl rfl
                                                                                                                          have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                                                                                                                          have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _
                                                                                                                            (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 (v G))
                                                                                                                          have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                                                                                          have q13 := Tropic.spot_intro q3
                                                                                                                            ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                                            Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 3 (v G) 11 rfl rfl
                                                                                                                          have q15 := Tropic.spot_intro q3
                                                                                                                            ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                                            Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 2 (Tropic.Op.sub q3 2 (v G)) 11 rfl rfl
                                                                                                                          have q16 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (v G))) (Tropic.Op.leSub q3 2 (v G)) (two_le G)
                                                                                                                          have q19 := fun (q1 : ¬0 < v G) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (v G)) => q1 (@Iff.mpr _ _
                                                                                                                            (@Tropic.Op.ltNot q3 _ _) q11) :); have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13
                                                                                                                            (Classical.byContradiction q12) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                            (Nat.pow 11 3))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                                                            (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q16) :);
                                                                                                                            (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2
                                                                                                                               (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                                                               (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                               (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                               (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q17) 1
                                                                                                                               (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                                                                          exact Classical.byContradiction q19))]; 
                                                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                       have q3 := Tropic.Op.leSub ({ K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) x (v G)
                                                                                                       have q4 := @Iff.mpr _ (Tropic.Good { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } true true
                                                                                                         (Tropic.Op.sub { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } x (v G))) q3 (@Iff.mp _ _ q3
                                                                                                         (@And.right _ _ l))
                                                                                                       exact Classical.byContradiction (fun (q1 : ¬x ≤ v G) => q1 q4)))
      refine ⟨i,fun _ _ => ?_⟩
      rw [capMesh, show meshWeight i * G.v - x = (meshWeight i - x/G.v) * G.v by
        rw [sub_mul,div_mul_cancel₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           let q4 := Tropic.Step.one q3
                                           have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h =>
                                             v G) }) 0 2 11 rfl rfl
                                           have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h =>
                                             v G) }) 1 q4 11 rfl rfl
                                           have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                                           have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 (v G))
                                           have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                           let q11 := Tropic.Op.inv q3 (v G)
                                           have q12 := Tropic.Step.inv_good q3 (v G) q11 rfl false false
                                           have q17 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 3
                                             (v G) 11 rfl rfl
                                           have q18 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 2
                                             (Tropic.Op.sub q3 2 (v G)) 11 rfl rfl
                                           have q19 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (v G))) (Tropic.Op.leSub q3 2 (v G)) (two_le G)
                                           have q22 := fun (q1 : ¬v G ≠ 0) => have q14 := (fun (q13 : ¬Tropic.Good q3 false false (v G)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q15 := (Tropic.Step.of_zero _ _ true (Iff.mpr q12
                                             (Classical.byContradiction q14)) :); have q16 := (Iff.mp (Tropic.Step.inv_good q3 (v G) q11 rfl true true) q15 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q17 q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q18 q19) :);
                                             (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) true q4 true
                                                (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1)
                                                (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                (Tropic.Lin.plus _ _ _ _ _ q10 _ q20) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                           exact Classical.byContradiction q22) : G.v ≠ 0)], abs_mul,abs_of_pos (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                                     let q4 := Tropic.Step.one q3
                                                                                                                     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                     have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2
                                                                                                                       (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 0 2 11 rfl rfl
                                                                                                                     have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2
                                                                                                                       (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 1 q4 11 rfl rfl
                                                                                                                     have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                                                                                                                     have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _
                                                                                                                       (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 (v G))
                                                                                                                     have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                                                                                     have q13 := Tropic.spot_intro q3
                                                                                                                       ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                                       Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 3 (v G) 11 rfl rfl
                                                                                                                     have q15 := Tropic.spot_intro q3
                                                                                                                       ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                                       Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 2 (Tropic.Op.sub q3 2 (v G)) 11 rfl rfl
                                                                                                                     have q16 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (v G))) (Tropic.Op.leSub q3 2 (v G)) (two_le G)
                                                                                                                     have q19 := fun (q1 : ¬0 < v G) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (v G)) => q1 (@Iff.mpr _ _
                                                                                                                       (@Tropic.Op.ltNot q3 _ _) q11) :); have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 (Classical.byContradiction q12) :);
                                                                                                                       have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q14 (Tropic.Pack.swap
                                                                                                                       (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q16) :);
                                                                                                                       (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4)
                                                                                                                                                  (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) true q4 true
                                                                                                                          (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                          (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                                          (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus
                                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                                                                                          (Tropic.Lin.plus _ _ _ _ _ q10 _ q17) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                                                                     exact Classical.byContradiction q19) : 0 < G.v)]
      exact mul_le_mul_of_nonneg_right h (by (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 qi2
                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              have q3 := Tropic.spot_intro ({ K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                ({ base := 7, env := Tropic.fork { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                     Tropic.Op.sub { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } x (v G))
                                                     (Tropic.fork { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 1 (fun h => v G) fun h => x) }) 2 x 7 rfl rfl
                                              have q4 := Tropic.Lin.ofGood _ _ true (v G) false _ _ q3 qi1
                                              have q5 := Tropic.spot_intro ({ K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                ({ base := 7, env := Tropic.fork { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                     Tropic.Op.sub { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } x (v G))
                                                     (Tropic.fork { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 1 (fun h => v G) fun h => x) }) 0
                                                (Tropic.Op.sub { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } x (v G)) 7 rfl rfl
                                              have q6 := Tropic.Op.leSub ({ K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) x (v G)
                                              have q7 := @Iff.mp _ (Tropic.Good { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } true true
                                                (Tropic.Op.sub { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } x (v G))) q6 qi2
                                              have q8 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ (v G) _ _ _ q5 q7)
                                              have q9 := Tropic.Op.subRow ({ K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) x (v G)
                                              have q10 := Tropic.Lin.radd _ _ _ _ q5 _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ q3 q9
                                              have q11 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (v G) _ q10) _ q8
                                              have q13 := fun (q1 : ¬0 ≤ v G) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ q11 0 (@Tropic.checked _ _ _ 7 rfl rfl) q1
                                              exact Classical.byContradiction q13))

    · obtain ⟨i,_⟩ := approx_meshWeight (x:=0) le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                           have q5 := fun (q1 : @Not (@LE.le (Obj.El (fixed ℝ)) _ 0 1)) => have q4 := (Tropic.Step.sign_cover q3 (Tropic.Step.one q3) q1 :); (Tropic.Step.pos_one _ q4 :)
                                                           exact Classical.byContradiction q5))
      exact ⟨i,fun a b => (l ⟨a,b⟩).elim⟩
  unfold capMesh meshWeight at *
  (suffices q0 : ∀ (capture : ℕ), ∀ (x4 : ℝ), ∀ (x5 : ℝ), (∀ (x : ℝ), @Exists (Fin capture) (fun (i : Fin capture) => (0 ≤ x) → (x ≤ x4) → @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast
     (R := ℝ) i.val / x5 * x4 - x)) (x5⁻¹ * x4))) → @Exists (ℝ → Fin capture) (fun (f : ℝ → Fin capture) => ∀ (x : ℝ), (0 ≤ x) → (x ≤ x4) → @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast (R := ℝ)
     (f x).val / x5 * x4 - x)) (x5⁻¹ * x4)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed ℝ
      have q52 := @instMulHy._proof_1 ℝ Real.instMul (horizonH⁻¹) (v G)
      have q139 := fun (q1 : ShelfModel.Stage) => have q137 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q135 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 (v G) q4) => have q133 := (fun
        (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q1 horizonH q7) => have q64 := (fun (q9 : Obj.El q6) (q10 : Reidx q1) (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q10.stage q9 q11) =>
        have q60 : (∀ (q13 : Obj.El MeshIndex), ∀ (q14 : Reidx q10.stage), ∀ (q15 : (i : ShelfModel.Sample) → Fin (q2 (q10.run (q14.run i)))), (Rep q14.stage q13 q15) → @Transfer.Tr q14.stage (Transfer.Prog.readProp
          ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q6 (Transfer.Prog.push Unit (fun ρ => ℝ) q6 Transfer.Prog.empty 0) q9) → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ)
          (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q6 (Transfer.Prog.push Unit (fun ρ => ℝ) q6 Transfer.Prog.empty q9) (v G)) → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ =>
          ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q6 (Transfer.Prog.push Unit (fun ρ => ℝ) q6 Transfer.Prog.empty |hnatCast (α := ℝ) (hval q13) / horizonH * v G - q9|) (horizonH⁻¹ * v G))) (fun
          (i : ShelfModel.Sample) => (@LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), 0⟩, q11 (q14.run i)⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), 0⟩, q11 (q14.run i)⟩))) → (@LE.le ℝ _
          (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), q11 (q14.run i)⟩, q4 (q10.run (q14.run i))⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), q11 (q14.run i)⟩, q4 (q10.run
          (q14.run i))⟩))) → @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), |Nat.cast (R := ℝ) (q15 i).val / q7 (q10.run (q14.run i)) * q4 (q10.run (q14.run i)) - q11 (q14.run i)|⟩, (q7 (q10.run
          (q14.run i)))⁻¹ * q4 (q10.run (q14.run i))⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), |Nat.cast (R := ℝ) (q15 i).val / q7 (q10.run (q14.run i)) * q4 (q10.run (q14.run i)) - q11 (q14.run i)|⟩, (q7 (q10.run
          (q14.run i)))⁻¹ * q4 (q10.run (q14.run i))⟩)))) := (fun (q13 : Obj.El MeshIndex) (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → Fin (q2 (q10.run (q14.run i)))) (q16 : Rep q14.stage q13 q15) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage ℝ 0) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q9 _ (fun i => q11
        (q14.run i)) q17 (Rep.reidx q12 q14) :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q9 _ (fun i => q11 (q14.run i))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q12 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (v G) _ (fun i => q4 (q10.run (q14.run i))) q20 (Rep.reidx (Rep.reidx q5 q10) q14) :);
        have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); let q26 := (hnatCast (α := ℝ) (hval q13) / horizonH :); let q27 := (q26 * v G :); let q28 := (q27 - q9 :); have q33 := (fun (q23 : ShelfModel.Stage) =>
        have q31 := (fun (q24 : ShelfModel.Sample → ℝ) (q25 : Rep q23 q28 q24) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q28 _ q24 (@Transfer.Prog.models_empty q23) q25 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ)
        (fun ρ => |ρ.2|) _ q6 _ q29 (@Transfer.tr_std q23 Type ℝ) :); (Transfer.doneBase q23 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type ℝ) q31 :) :);
        have q34 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (α := ℝ) (hval q13)) horizonH :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q2 (q10.run (q14.run i)))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q10) q14) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin horizonN) _ q13 _ q15 q35 q16 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 horizonN q13) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q13) _ (fun i => (q15 i).val) (@Transfer.Prog.models_empty q14.stage) q37 :);
        have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval q13)) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast (α := ℝ) (hval q13)) _ (fun i => Nat.cast (R := ℝ)
        (q15 i).val) (@Transfer.Prog.models_empty q14.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ horizonH _ (fun i => q7 (q10.run (q14.run i))) q40 (Rep.reidx (Rep.reidx q8 q10) q14) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q26 _ (fun i => Nat.cast (R := ℝ) (q15 i).val / q7 (q10.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q41) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (v G) _ (fun i => q4 (q10.run (q14.run i))) q42 (Rep.reidx (Rep.reidx q5 q10) q14) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q26
        (v G)) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q27 _ (fun i => Nat.cast (R := ℝ) (q15 i).val / q7 (q10.run (q14.run i)) * q4 (q10.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) q44 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q9 _ (fun i => q11 (q14.run i)) q45 (Rep.reidx q12 q14) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q27 q9) _ q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q28 _ (fun i => Nat.cast (R := ℝ) (q15 i).val / q7 (q10.run (q14.run i)) * q4 (q10.run (q14.run i)) - q11 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) q47 :);
        have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q48 :); have q50 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (|q28|) _
        (fun i => |Nat.cast (R := ℝ) (q15 i).val / q7 (q10.run (q14.run i)) * q4 (q10.run (q14.run i)) - q11 (q14.run i)|) (@Transfer.Prog.models_empty q14.stage) q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ horizonH _
        (fun i => q7 (q10.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q8 q10) q14) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv horizonH) _ q53 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (horizonH⁻¹) _ (fun i => (q7 (q10.run (q14.run i)))⁻¹) (@Transfer.Prog.models_empty q14.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (v G) _
        (fun i => q4 (q10.run (q14.run i))) q55 (Rep.reidx (Rep.reidx q5 q10) q14) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (horizonH⁻¹ * v G) _ (fun i => (q7 (q10.run (q14.run i)))⁻¹ * q4 (q10.run (q14.run i))) q51
        (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q56) :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q57 :); (Transfer.tr_arrow _ _ _ _ q19 (Transfer.tr_arrow _ _ _ _ q22 q58) :) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q61 :); (@Transfer.tr_ex q10.stage MeshIndex (fun i => Fin (q2 (q10.run i))) (fun i => 0 ≤ q9 → q9 ≤ v G → |hnatCast (α := ℝ) (hval i) / horizonH * v G - q9| ≤ horizonH⁻¹ * v G) (fun i i_1 => 0 ≤ q11 i → q11 i ≤ q4
        (q10.run i) → |Nat.cast (R := ℝ) i_1.val / q7 (q10.run i) * q4 (q10.run i) - q11 i| ≤ (q7 (q10.run i))⁻¹ * q4 (q10.run i)) q62 q60 :) :); have q65 := (Transfer.tr_all _ _ (fun (x : Obj.El q6) => ∃ (i : Obj.El MeshIndex), OfNat.ofNat
        (nat_lit 0) ≤ x → x ≤ v G → |hnatCast (α := ℝ) (hval i) / horizonH * v G - x| ≤ horizonH⁻¹ * v G) (fun (i : ShelfModel.Sample) (x : ℝ) => ∃ (i_1 : Fin (q2 i)), OfNat.ofNat (nat_lit 0) ≤ x → x ≤ q4 i → |Nat.cast
        (R := ℝ) i_1.val / q7 i * q4 i - x| ≤ (q7 i)⁻¹ * q4 i) (@Transfer.tr_std q1 Type ℝ) q64 :); have q132 := (fun (q66 : Reidx q1) (q67 : ∀ (i : ShelfModel.Sample) (x : ℝ), ∃ (i_1 : Fin (q2 (q66.run i))), OfNat.ofNat
        (nat_lit 0) ≤ x → x ≤ q4 (q66.run i) → |Nat.cast (R := ℝ) i_1.val / q7 (q66.run i) * q4 (q66.run i) - x| ≤ (q7 (q66.run i))⁻¹ * q4 (q66.run i)) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q6 _ (fun i => ℝ) (@Transfer.Prog.models_empty q66.stage) (@Transfer.tr_std q66.stage Type ℝ) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ MeshIndex _ (fun i =>
        Fin (q2 (q66.run i))) q68 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx q1 _ _ _ q2 q3 q66))) :);
        have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q69 :); have q127 := (fun (q71 : Obj.El (Arr q6 MeshIndex)) (q72 : Reidx q66.stage) (q73 : (i : ShelfModel.Sample) → ℝ → Fin (q2 (q66.run (q72.run i))))
        (q74 : Rep q72.stage q71 q73) => have q125 : (∀ (q75 : Obj.El q6), ∀ (q76 : Reidx q72.stage), ∀ (q77 : ShelfModel.Sample → ℝ), (Rep q76.stage q75 q77) → @Transfer.Tr q76.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ)
                                           (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q6 (Transfer.Prog.push Unit (fun ρ => ℝ) q6 Transfer.Prog.empty 0) q75) → Transfer.Prog.readProp
                                           ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q6 (Transfer.Prog.push Unit (fun ρ => ℝ) q6 Transfer.Prog.empty q75)
                                           (v G)) → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q6 (Transfer.Prog.push Unit (fun ρ =>
                                           ℝ) q6 Transfer.Prog.empty |hnatCast (α := ℝ) (hval (ieval q71 q75)) / horizonH * v G - q75|) (horizonH⁻¹ * v G))) (fun (i : ShelfModel.Sample) => (@LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ)
                                           (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), 0⟩, q77 i⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), 0⟩, q77 i⟩))) → (@LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst
                                           ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), q77 i⟩, q4 (q66.run (q72.run (q76.run i)))⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), q77 i⟩, q4 (q66.run (q72.run (q76.run i)))⟩))) → @LE.le ℝ _
                                           (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), |Nat.cast (R := ℝ) (q73 (q76.run i) (q77 i)).val / q7 (q66.run (q72.run (q76.run i))) * q4 (q66.run (q72.run
                                           (q76.run i))) - q77 i|⟩, (q7 (q66.run (q72.run (q76.run i))))⁻¹ * q4 (q66.run (q72.run (q76.run i)))⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), |Nat.cast (R := ℝ) (q73 (q76.run i)
                                           (q77 i)).val / q7 (q66.run (q72.run (q76.run i))) * q4 (q66.run (q72.run (q76.run i))) - q77 i|⟩, (q7 (q66.run (q72.run (q76.run i))))⁻¹ * q4 (q66.run (q72.run (q76.run i)))⟩)))) := (fun
        (q75 : Obj.El q6) (q76 : Reidx q72.stage) (q77 : ShelfModel.Sample → ℝ) (q78 : Rep q76.stage q75 q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q76.stage)
        (@Transfer.tr_std q76.stage ℝ 0) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q75 _ q77 q79 q78 :); have q81 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q80 :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q75 _ q77 (@Transfer.Prog.models_empty q76.stage) q78 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (v G) _ (fun i => q4 (q66.run (q72.run
        (q76.run i)))) q82 (Rep.reidx (Rep.reidx (Rep.reidx q5 q66) q72) q76) :); have q84 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q83 :); let q88 := (hnatCast (α := ℝ) (hval (ieval q71 q75)) :);
        let q89 := (q88 / horizonH :); let q90 := (q89 * v G :); let q91 := (q90 - q75 :); have q96 := (fun (q85 : ShelfModel.Stage) => have q94 := (fun (q86 : ShelfModel.Sample → ℝ) (q87 : Rep q85 q91 q86) =>
        have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q91 _ q86 (@Transfer.Prog.models_empty q85) q87 :); have q93 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q6 _ q92 (@Transfer.tr_std q85 Type ℝ) :);
        (Transfer.doneBase q85 _ q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 Type ℝ) q94 :) :); have q97 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q88 horizonH :);
        have q98 := (@hnatCast._proof_1 ℝ Real.instNatCast (hval (ieval q71 q75)) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q2 (q66.run (q72.run (q76.run i))))
        (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q66) q72) q76) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => ℝ)
        (@Transfer.Prog.models_empty q76.stage) (@Transfer.tr_std q76.stage Type ℝ) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ MeshIndex _ (fun i => Fin (q2 (q66.run (q72.run
        (q76.run i))))) q100 (@Transfer.Prog.rep_readType _ _ _ _ _ q99) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 MeshIndex) _ q71 _ (fun i => q73 (q76.run i)) q101 (Rep.reidx q74 q76) :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q6 _ q75 _ q77 q102 q78 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q71 q75) _ q103 :);
        have q105 := (@Transfer.Prog.models_push q76.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin horizonN) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty horizonN) (ieval q71 q75) (fun i => ⟨PUnit.unit, q2
        (q66.run (q72.run (q76.run i)))⟩) (fun i => q73 (q76.run i) (q77 i)) q99 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 horizonN (ieval q71 q75)) _ q105 :); have q107 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (hval (ieval q71 q75)) _ (fun i => (q73 (q76.run i) (q77 i)).val) (@Transfer.Prog.models_empty q76.stage) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q88 _ (fun i => Nat.cast
        (R := ℝ) (q73 (q76.run i) (q77 i)).val) (@Transfer.Prog.models_empty q76.stage) (Transfer.Prog.rep_read _ _ _ _ _ q98 _ q107) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ horizonH _ (fun i => q7 (q66.run (q72.run
        (q76.run i)))) q108 (Rep.reidx (Rep.reidx (Rep.reidx q8 q66) q72) q76) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q89 _ (fun i => Nat.cast (R := ℝ) (q73 (q76.run i) (q77 i)).val / q7 (q66.run (q72.run
        (q76.run i)))) (@Transfer.Prog.models_empty q76.stage) (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q109) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (v G) _ (fun i => q4 (q66.run (q72.run (q76.run i)))) q110
        (Rep.reidx (Rep.reidx (Rep.reidx q5 q66) q72) q76) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q89 (v G)) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q90 _
        (fun i => Nat.cast (R := ℝ) (q73 (q76.run i) (q77 i)).val / q7 (q66.run (q72.run (q76.run i))) * q4 (q66.run (q72.run (q76.run i)))) (@Transfer.Prog.models_empty q76.stage) q112 :); have q114 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q6 _ q75 _ q77 q113 q78 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q90 q75) _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q91 _ (fun i => Nat.cast
        (R := ℝ) (q73 (q76.run i) (q77 i)).val / q7 (q66.run (q72.run (q76.run i))) * q4 (q66.run (q72.run (q76.run i))) - q77 i) (@Transfer.Prog.models_empty q76.stage) q115 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q96) _ q116 :); have q118 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (|q91|) _ (fun i => |Nat.cast (R := ℝ) (q73
        (q76.run i) (q77 i)).val / q7 (q66.run (q72.run (q76.run i))) * q4 (q66.run (q72.run (q76.run i))) - q77 i|) (@Transfer.Prog.models_empty q76.stage) q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (horizonH⁻¹) _
        (fun i => (q7 (q66.run (q72.run (q76.run i))))⁻¹) (@Transfer.Prog.models_empty q76.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (@instInvHy._proof_1 ℝ Real.instInv horizonH) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _
        (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q66) q72) q76))) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (v G) _ (fun i => q4 (q66.run (q72.run (q76.run i)))) q120 (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q66) q72) q76) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (horizonH⁻¹ * v G) _ (fun i => (q7 (q66.run (q72.run (q76.run i))))⁻¹ * q4 (q66.run (q72.run (q76.run i)))) q119
        (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q121) :); have q123 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q122 :); (Transfer.tr_arrow _ _ _ _ q81 (Transfer.tr_arrow _ _ _ _ q84 q123) :) :); (Transfer.tr_all _ _
        (fun x => 0 ≤ x → x ≤ v G → |hnatCast (α := ℝ) (hval (ieval q71 x)) / horizonH * v G - x| ≤ horizonH⁻¹ * v G) (fun i x => 0 ≤ x → x ≤ q4 (q66.run (q72.run i)) → |Nat.cast (R := ℝ) (q73 i x).val / q7 (q66.run (q72.run i)) * q4
        (q66.run (q72.run i)) - x| ≤ (q7 (q66.run (q72.run i)))⁻¹ * q4 (q66.run (q72.run i))) (@Transfer.tr_std q72.stage Type ℝ) q125 :) :); have q128 := (@Transfer.tr_ex q66.stage (Arr q6 MeshIndex) (fun i => ℝ → Fin (q2 (q66.run i)))
        (fun f => ∀ (x : Obj.El q6), 0 ≤ x → x ≤ v G → |hnatCast (α := ℝ) (hval (ieval f x)) / horizonH * v G - x| ≤ horizonH⁻¹ * v G) (fun i f => ∀ (x : ℝ), 0 ≤ x → x ≤ q4 (q66.run i) → |Nat.cast (R := ℝ) (f x).val / q7 (q66.run i) * q4
        (q66.run i) - x| ≤ (q7 (q66.run i))⁻¹ * q4 (q66.run i)) q70 q127 :); have q130 := (fun (q129 : ShelfModel.Sample) => q0 _ _ _ (q67 q129) :); (Transfer.doneBase q66.stage _ (Transfer.finish _ _ q128 q130) :) :);
        (Transfer.dischargeProof _ _ _ h _ q65 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q135 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q137 :)
      exact Transfer.doneClose _ _ q139); clear h; intro capture capture capture h)
  exact Classical.axiomOfChoice h

def roundCap := G.choice.choose

lemma upper_approx {x} (p : 0 ≤ x) (m : x ≤ G.v) :
    x ≤ G.upper (G.roundCap x) ∧ x =ₐ[G.v] G.upper (G.roundCap x) := by
  unfold upper roundCap
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := horizonH⁻¹
   let q3 := q2 * v G
   have q4 := choice G
   let q5 := capMesh G (ieval (Exists.choose q4) x) + q3
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Op.sub q7 x q5
   let q9 := capMesh G (ieval (Exists.choose q4) x) - x
   let q10 := |q9|
   let q11 := Tropic.Step.one q7
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q13 := Tropic.Op.sub q7 2 (v G)
   let q14 := Tropic.Step.zero q7
   let q15 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => capMesh G (ieval (Exists.choose q4) x)) fun h => q3) (Tropic.fork q7 2 (fun h => q5) fun h => q8))
                                      (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => x) fun h => q9) (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q10 q9) (Tropic.fork q7 7 (fun h => q10) fun h => Tropic.Op.sub q7 q10 q3))))
                                      (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q11) fun h => horizonH) (Tropic.fork q7 11 (fun h => q2) (Tropic.fork q7 12 (fun h => v G) fun h => Tropic.Step.cost q7 (v G))))
     (Tropic.fork q7 15 (Tropic.fork q7 14 (fun h => 2) fun h => q13) (Tropic.fork q7 16 (fun h => Tropic.Op.neg q7 q9) (Tropic.fork q7 17 (fun h => q14) fun h => Tropic.Op.sub q7 q10 (Tropic.Op.neg q7 q9))))) }
   have q16 := Tropic.spot_intro q7 q15 6 (Tropic.Op.sub q7 q10 q9) 23 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q7 q15 5 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 7 q10 23 rfl rfl) (Tropic.Op.subRow q7 q10 q9)
   have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q15 8 _ 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 7 q10 23 rfl rfl) (Tropic.Op.subRow q7 q10 q3)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 5 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 x 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 0 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ x)
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 3 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q5 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 x 23 rfl rfl) (Tropic.Op.subRow q7 x q5)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 0 _ 23 rfl rfl) q3 _ (Tropic.spot_intro q7 q15 1 q3 23 rfl rfl) q5 _ (@Tropic.spot_intro q7 q15 2 q5 23 rfl rfl) rfl) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q19)
   let q25 := Tropic.Step.two q7
   have q28 := fun (q26 : Tropic.Good q7 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q26)
   have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q15 9 q11 23 rfl rfl)
   have q30 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (v G) _ q29) 2
   have q32 := Tropic.Step.inv_good q7 horizonH q2 rfl true true
   have q33 := Tropic.Step.inv_good q7 horizonH q2 rfl false false
   have q36 := fun (q31 : Tropic.Good q7 false false horizonH) => have q34 := (Iff.mp q32 (Tropic.Step.of_zero q7 q2 true (Iff.mpr q33 q31)) :);
     (@Iff.mp (0 < horizonH) (¬Tropic.Good q7 true true horizonH) (Tropic.Op.ltNot q7 q14 horizonH) (And.left horizon_inf) q34 :)
   have q37 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q15 10 horizonH 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 11 q2 23 rfl rfl) rfl q36
   have q38 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.negUnit _ _ _ q37)
   have q41 := fun (q39 : Tropic.Good q7 false false q2) => @Iff.mp (0 < horizonH) (¬Tropic.Good q7 true true horizonH) (Tropic.Op.ltNot q7 q14 horizonH) (And.left horizon_inf) (@Iff.mp _ _ q32 (@Tropic.Step.of_zero q7 q2 _ q39))
   have q43 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q7 q15 _ (@Tropic.Lin.rscale q7 q15 _ _ (@Tropic.spot_intro q7 q15 14 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q7 q15 9 q11 23 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
     (@Tropic.Lin.radd q7 q15 q13 _ (@Tropic.spot_intro q7 q15 15 q13 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 12 (v G) 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 14 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q45 := @Iff.mp _ (Tropic.Good q7 true true q13) (Tropic.Op.leSub q7 2 (v G)) (two_le G)
   have q46 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q15 15 q13 23 rfl rfl) q45
   have q49 := fun (q42 : ¬Tropic.Promo q7 true q11 (v G)) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q15 12 (v G) 23 rfl rfl) q42 :); have q47 := (Tropic.Lin.plus q7 q15 true q11 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 12))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q46 :);
     (Tropic.Lin.finish q7 q15 true q11 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q15 9 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 14)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 23 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q47) 1 (@Tropic.checked q7 q15 _ 23 rfl rfl)
        (Tropic.Step.pos_one q7) :)
   have q50 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49)
   have q51 := Tropic.Step.prod_nz q7 q2 (v G) q3 rfl q41 (Tropic.Step.cmp_link _ q25 _ _ q50 q28)
   have q52 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q15 11 q2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 12 (v G) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q3 23 rfl rfl) rfl q51
   have q53 := Tropic.Mag.ofUnit _ _ (v G) _ q52
   have q54 := Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q38 _ q53)
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 0 _ 23 rfl rfl) q3 _ (Tropic.spot_intro q7 q15 1 q3 23 rfl rfl) q5 _
     (Tropic.spot_intro q7 q15 2 q5 23 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q7 q15 _ (@Tropic.Lin.rzNeg q7 q15 _ q21) _ (@Tropic.Lin.rzNeg q7 q15 _ q20))
   have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 18 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 16 _ 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q15 7 q10 23 rfl rfl)
     (@Tropic.Op.subRow q7 q10 _))) _ q18
   have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 16 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q7 q15 5 q9 23 rfl rfl) q14 _ (@Tropic.spot_intro q7 q15 17 q14 23 rfl rfl)
     (@Tropic.Op.negRow q7 q9)) _ q58
   have q60 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q57 _ q59)
   have q61 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q14)
   have q62 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q15 17 q14 23 rfl rfl) q61
   have q63 := Tropic.Lin.plus _ _ _ _ _ q60 (Tropic.Pack.spot (Nat.pow 23 17)) q62
   have q64 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q10 q3)) (Tropic.Op.leSub q7 q10 q3) (Exists.choose_spec q4 _ p m)
   have q65 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q7 q15 8 _ 23 rfl rfl) q64
   have q66 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q7 q15 18 _ 23 rfl rfl) (@Tropic.Op.maxY q7 q9 _)
   have q67 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 18)) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q65
   have q69 := fun (q56 : ¬Tropic.Good q7 true true q8) => Tropic.Lin.finish q7 q15 true q8 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q7 q15 3 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q67) 0 (@Tropic.checked q7 q15 _ 23 rfl rfl) q56
   have q70 := @Iff.mpr _ (Tropic.Good q7 true true q8) (Tropic.Op.leSub q7 x q5) (Classical.byContradiction q69)
   have q82 := Tropic.Lin.ofGood _ _ true q8 false _ _ q16 (@Tropic.Op.maxX q7 q9 _)
   have q83 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q65
   have q89 := fun (q1 : ¬(x ≤ q5 ∧ AlmostEq (v G) x q5)) => have q72 := (fun (q55 : ¬Tropic.Cmp q7 (v G) q11 q8) => have q71 := (@And.intro _ (AlmostEq (v G) x q5) q70 (@Iff.mpr _ _ (@Iff.refl _) q55) :); (q1 q71 :) :);
     have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 9 q11 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 3 q8 23 rfl rfl) (Classical.byContradiction q72) q28 (Tropic.Mag.rootMark q7 (v G)) :);
     have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q28 :); have q78 := (fun (q24 : Tropic.Cmp q7 q25 q8 q3) => have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 3 q8 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q15 1 q3 23 rfl rfl) q24 q74 (Tropic.Mag.twoMark q7 (v G)) :); have q76 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q15 _ _ (@Tropic.Mag.marked q7 q15 _ _ _ (@Tropic.spot_intro q7 q15 13 _ 23 rfl rfl)
     (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 q15 _ q25 _ _ (Tropic.spot_intro q7 q15 12 (v G) 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 13 _ 23 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_link _ q25 _ _ q50 q28)
     (@Tropic.Mag.twoMark q7 _))) _ (Tropic.Mag.plus _ _ _ _ q73 _ q75) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 9 q11 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 10 horizonH 23 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@below G)) q28 _ (Tropic.Mag.plus _ _ _ _ q54 _ q76) (@Tropic.checked q7 q15 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q15 1 q3 23 rfl rfl) q78 :); have q80 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q79 2 :); have q81 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q8 _ q23) _ q80 :); have q87 := (fun (q84 : Tropic.Good q7 true false q8) => have q85 := (Tropic.Step.sign_zero _ _ q84 (Classical.byContradiction q69) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q72) q28 q85 :) :); (Tropic.Lin.finish q7 q15 true q8 false (Tropic.Pack.spot (Nat.pow 23 3)) (@Tropic.spot_intro _ _ 3 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))) (Tropic.Pack.times (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 23 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q83) 0
                                                       (@Tropic.checked q7 q15 _ 23 rfl rfl) q87 :)
   exact Classical.byContradiction q89)

end OAI.NumberTheory.RankCircuits.NSA.Scale

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth

namespace Params

abbrev SlotCode := MeshIndex ×ᵢ MeshIndex ×ᵢ MeshIndex ×ᵢ MeshIndex

def slotCode (z : Params) (s : Slot) : SlotCode :=
  let r := z.G.roundCap
  ipair (r s.a) <| ipair (r s.b) <| ipair (r s.mu) (r s.nu)

variable (z : Params)

set_option maxHeartbeats 4000000 in
lemma representatives :
    ∃ f : SlotCode ⟶ᵢ fixed Stamp, ∀ s, z.Live s → z.Live (f (z.slotCode s)) ∧
      z.slotCode (f (z.slotCode s)) = z.slotCode s := by
  have d : Slot := Classical.ofNonempty
  have e : ∀ i, ∃ t, ∀ s, z.Live s → z.slotCode s = i → z.Live t ∧ z.slotCode t = i := by
    intro i
    by_cases h : ∃ s, z.Live s ∧ z.slotCode s = i
    · obtain ⟨s,h⟩ := h; exact ⟨s,fun _ _ _ => h⟩
    · exact ⟨d,fun s l e => (h ⟨s,l,e⟩).elim⟩

  (suffices q0 : ∀ (capture : ℕ) (capture_1 : ℝ)
     (capture_2 : ℝ → Fin capture), (∀ (i : Fin capture × Fin capture × Fin capture × Fin capture), ∃ (t : Stamp), ∀ (s : Stamp), s.b ≤ capture_1 ∧ s.a⁻¹ ≤ capture_1 ∧ s.t ≤ capture_1 → (capture_2 s.a, capture_2 s.b, capture_2
     (s.t * Band.ell s.toBand), capture_2 (s.t * (s.a⁻¹ - s.b⁻¹))) = i → (t.b ≤ capture_1 ∧ t.a⁻¹ ≤ capture_1 ∧ t.t ≤ capture_1) ∧ (capture_2 t.a, capture_2 t.b, capture_2 (t.t * Band.ell t.toBand), capture_2
     (t.t * (t.a⁻¹ - t.b⁻¹))) = i) → ∃ (f : Fin capture × Fin capture × Fin capture × Fin capture → Stamp), ∀ (s : Stamp), s.b ≤ capture_1 ∧ s.a⁻¹ ≤ capture_1 ∧ s.t ≤ capture_1 → ((f (capture_2 s.a, capture_2 s.b, capture_2
     (s.t * Band.ell s.toBand), capture_2 (s.t * (s.a⁻¹ - s.b⁻¹)))).b ≤ capture_1 ∧ (f (capture_2 s.a, capture_2 s.b, capture_2 (s.t * Band.ell s.toBand), capture_2 (s.t * (s.a⁻¹ - s.b⁻¹)))).a⁻¹ ≤ capture_1 ∧ (f
     (capture_2 s.a, capture_2 s.b, capture_2 (s.t * Band.ell s.toBand), capture_2 (s.t * (s.a⁻¹ - s.b⁻¹)))).t ≤ capture_1) ∧ (capture_2 (f (capture_2 s.a, capture_2 s.b, capture_2 (s.t * Band.ell s.toBand), capture_2
     (s.t * (s.a⁻¹ - s.b⁻¹)))).a, capture_2 (f (capture_2 s.a, capture_2 s.b, capture_2 (s.t * Band.ell s.toBand), capture_2 (s.t * (s.a⁻¹ - s.b⁻¹)))).b, capture_2 ((f (capture_2 s.a, capture_2 s.b, capture_2
     (s.t * Band.ell s.toBand), capture_2 (s.t * (s.a⁻¹ - s.b⁻¹)))).t * Band.ell (f (capture_2 s.a, capture_2 s.b, capture_2 (s.t * Band.ell s.toBand), capture_2 (s.t * (s.a⁻¹ - s.b⁻¹)))).toBand), capture_2 ((f
     (capture_2 s.a, capture_2 s.b, capture_2 (s.t * Band.ell s.toBand), capture_2 (s.t * (s.a⁻¹ - s.b⁻¹)))).t * ((f (capture_2 s.a, capture_2 s.b, capture_2 (s.t * Band.ell s.toBand), capture_2 (s.t * (s.a⁻¹ - s.b⁻¹)))).a⁻¹ - (f
     (capture_2 s.a, capture_2 s.b, capture_2 (s.t * Band.ell s.toBand), capture_2 (s.t * (s.a⁻¹ - s.b⁻¹)))).b⁻¹))) = (capture_2 s.a, capture_2 s.b, capture_2 (s.t * Band.ell s.toBand), capture_2 (s.t * (s.a⁻¹ - s.b⁻¹))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed ℝ
      let q7 := slotCap z
      let q8 := GermKit.U.standard Type
      let q17 := Scale.roundCap z.G
      let q21 := ProdObj MeshIndex MeshIndex
      let q24 := ProdObj MeshIndex q21
      let q35 := fixed Stamp
      let q168 := Arr SlotCode q35
      have q315 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q6 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :); have q313 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ MeshIndex _ (fun i => Fin (q2 i)) q9 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q311 := (fun
        (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 q7 q4) => have q309 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → ℝ → Fin (q2 (q14.run i))) (q16 : Rep q14.stage q17 q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ MeshIndex _ (fun i => Fin (q2 (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q14.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q14))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ MeshIndex _ (fun i => Fin (q2 (q14.run i))) q18 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx q1 _ _ _ q2 q3 q14))) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ q21 _ (fun i => Fin (q2 (q14.run i)) × Fin (q2 (q14.run i))) q18 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q24 _
        (fun i => Fin (q2 (q14.run i)) × Fin (q2 (q14.run i)) × Fin (q2 (q14.run i))) q18 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :); have q153 := (fun (q27 : Obj.El SlotCode) (q28 : Reidx q14.stage)
        (q29 : (i : ShelfModel.Sample) → Fin (q2 (q14.run (q28.run i))) × Fin (q2 (q14.run (q28.run i))) × Fin (q2 (q14.run (q28.run i))) × Fin (q2 (q14.run (q28.run i)))) (q30 : Rep q28.stage q27 q29) => have q151 := (fun (q31 : Slot)
        (q32 : Reidx q28.stage) (q33 : ShelfModel.Sample → Stamp) (q34 : Rep q32.stage q31 q33) => let q119 := (ieval q17 (Slot.b q31) :); let q120 := (ieval q17 (Slot.mu q31) :); let q121 := (ieval q17 (Slot.nu q31) :);
        let q122 := (ipair q120 q121 :); let q123 := (ipair q119 q122 :); have q124 := (@ipair._proof_1 MeshIndex q24 (ieval q17 (Slot.a q31)) q123 :); have q129 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q31) (Slot.ell q31) :);
        have q135 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q31) ((Slot.a q31)⁻¹ - (Slot.b q31)⁻¹) :); have q136 := (@instSubHy._proof_1 ℝ Real.instSub ((Slot.a q31)⁻¹) ((Slot.b q31)⁻¹) :); have q149 := (fun (q36 : Slot)
        (q37 : Reidx q32.stage) (q38 : ShelfModel.Sample → Stamp) (q39 : Rep q37.stage q36 q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q35 _ q36 _ q38 (@Transfer.Prog.models_empty q37.stage) q39 :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q36) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I q36) _ (fun i => (q38 i).toBand)
        (@Transfer.Prog.models_empty q37.stage) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I q36)) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.b q36) _ (fun i => (q38 i).b)
        (@Transfer.Prog.models_empty q37.stage) q43 :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q28) q32) q37 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q14.run (q28.run
        (q32.run (q37.run i))))) q44 q45 :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I q36)) _ q42 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.a q36) _ (fun i => (q38 i).a) (@Transfer.Prog.models_empty q37.stage) q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv
        (Slot.a q36)) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ((Slot.a q36)⁻¹) _ (fun i => (q38 i).a⁻¹) (@Transfer.Prog.models_empty q37.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ q7 _ (fun i => q4 (q14.run (q28.run (q32.run (q37.run i))))) q51 q45 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _
        (Slot.t._proof_1 q36) _ q40 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.t q36) _ (fun i => (q38 i).t) (@Transfer.Prog.models_empty q37.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ q7 _ (fun i => q4 (q14.run (q28.run (q32.run (q37.run i))))) q55 q45 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :); have q58 := (Transfer.tr_and _ _ _ _ q47
        (Transfer.tr_and _ _ _ _ q53 q57) :); let q59 := (ieval q17 (Slot.b q36) :); let q60 := (ieval q17 (Slot.mu q36) :); let q61 := (ieval q17 (Slot.nu q36) :); let q62 := (ipair q60 q61 :); let q63 := (ipair q59 q62 :);
        have q64 := (@ipair._proof_1 MeshIndex q24 (ieval q17 (Slot.a q36)) q63 :); have q65 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q28) q32) q37 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ horizonN _ (fun i => q2 (q14.run (q28.run (q32.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q66 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ MeshIndex _ (fun i => Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) q67 :); have q69 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ q21 _ (fun i => Fin (q2 (q14.run (q28.run (q32.run (q37.run i))))) × Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))) q68 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q68 q67)) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q24 _ (fun i => Fin (q2 (q14.run
        (q28.run (q32.run (q37.run i))))) × Fin (q2 (q14.run (q28.run (q32.run (q37.run i))))) × Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))) q68 q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q6 _ (fun i => ℝ)
        (@Transfer.Prog.models_empty q37.stage) (@Transfer.tr_std q37.stage Type ℝ) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ MeshIndex _ (fun i => Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))) q72 q67 :);
        have q74 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q28) q32) q37 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 MeshIndex) _ q17 _ (fun i => q15 (q28.run (q32.run (q37.run i)))) q73 q74 :);
        have q76 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q6 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q6 MeshIndex)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q6) MeshIndex) q17) (Slot.a q36) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q14.run (q28.run (q32.run
        (q37.run i)))))⟩, q15 (q28.run (q32.run (q37.run i)))⟩) (fun i => (q38 i).a) q75 q48 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17 (Slot.a q36)) _ q76 :);
        have q78 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q8 Transfer.Prog.empty MeshIndex) q24) (ieval q17 (Slot.a q36)) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, Fin (q2 (q14.run (q28.run (q32.run (q37.run i))))) × Fin (q2 (q14.run (q28.run
        (q32.run (q37.run i))))) × Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩) (fun i => q15 (q28.run (q32.run (q37.run i))) (q38 i).a) q71 q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17
        (Slot.b q36)) _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q75 q43) :); have q80 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) q21) q59 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, Fin (q2 (q14.run
        (q28.run (q32.run (q37.run i))))) × Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩) (fun i => q15 (q28.run (q32.run (q37.run i))) (q38 i).b) q69 q79 :); have q81 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q36)
        (Slot.ell q36) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I q36)) _ q42 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.ell q36) _ (fun i => Band.ell (q38 i).toBand) q55 q82 :);
        have q84 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q6 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q6 MeshIndex)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q6) MeshIndex) q17) (Slot.mu q36) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q14.run (q28.run (q32.run
        (q37.run i)))))⟩, q15 (q28.run (q32.run (q37.run i)))⟩) (fun i => (q38 i).t * Band.ell (q38 i).toBand) q75 (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q83) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q6 MeshIndex q17 (Slot.mu q36)) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ MeshIndex _ (fun i => Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))) q68 q67 :);
        have q87 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q8 Transfer.Prog.empty MeshIndex) MeshIndex) q60 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩) (fun i => q15 (q28.run (q32.run (q37.run i)))
        ((q38 i).t * Band.ell (q38 i).toBand)) q86 q85 :); have q88 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q36) ((Slot.a q36)⁻¹ - (Slot.b q36)⁻¹) :); have q89 := (@instSubHy._proof_1 ℝ Real.instSub ((Slot.a q36)⁻¹)
        ((Slot.b q36)⁻¹) :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Slot.b q36)) _ q44 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ((Slot.b q36)⁻¹) _ (fun i =>
        (q38 i).b⁻¹) q51 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ((Slot.a q36)⁻¹ - (Slot.b q36)⁻¹) _ (fun i => (q38 i).a⁻¹ - (q38 i).b⁻¹) q55 (Transfer.Prog.rep_read _ _ _ _ _ q89 _ q91) :);
        have q93 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q6 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q6 MeshIndex)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q6) MeshIndex) q17) (Slot.nu q36) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q14.run (q28.run (q32.run
        (q37.run i)))))⟩, q15 (q28.run (q32.run (q37.run i)))⟩) (fun i => (q38 i).t * ((q38 i).a⁻¹ - (q38 i).b⁻¹)) q75 (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q92) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q6 MeshIndex q17 (Slot.nu q36)) _ q93 :); have q95 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) MeshIndex) q60) q61
        (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, q15 (q28.run (q32.run (q37.run i))) ((q38 i).t * Band.ell (q38 i).toBand)⟩) (fun i => q15 (q28.run
        (q32.run (q37.run i))) ((q38 i).t * ((q38 i).a⁻¹ - (q38 i).b⁻¹))) q87 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 MeshIndex MeshIndex q60 q61) _ q95 :); have q97 := (@Transfer.Prog.models_push q37.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q21 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) q21) q59) q62 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, Fin (q2 (q14.run (q28.run (q32.run (q37.run i))))) × Fin (q2
        (q14.run (q28.run (q32.run (q37.run i)))))⟩, q15 (q28.run (q32.run (q37.run i))) (q38 i).b⟩) (fun i => (q15 (q28.run (q32.run (q37.run i))) ((q38 i).t * Band.ell (q38 i).toBand), q15 (q28.run (q32.run (q37.run i)))
        ((q38 i).t * ((q38 i).a⁻¹ - (q38 i).b⁻¹)))) q80 q96 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 MeshIndex q21 q59 q62) _ q97 :); have q99 := (@Transfer.Prog.models_push q37.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q24 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) q24) (ieval q17 (Slot.a q36))) q63 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, Fin (q2 (q14.run (q28.run (q32.run
        (q37.run i))))) × Fin (q2 (q14.run (q28.run (q32.run (q37.run i))))) × Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, q15 (q28.run (q32.run (q37.run i))) (q38 i).a⟩) (fun i => (q15 (q28.run (q32.run (q37.run i)))
        (q38 i).b, q15 (q28.run (q32.run (q37.run i))) ((q38 i).t * Band.ell (q38 i).toBand), q15 (q28.run (q32.run (q37.run i))) ((q38 i).t * ((q38 i).a⁻¹ - (q38 i).b⁻¹)))) q78 q98 :); have q100 := (Transfer.tr_eq _ _
        (slotCode z q36) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q99) (@Rep.reidx _ _ _ q27 _ (@Rep.reidx _ _ _ q27 q29 q30 q32) q37) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q35 _ q31 _ (fun i => q33
        (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q34 q37) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q31) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _
        (Slot.I q31) _ (fun i => (q33 (q37.run i)).toBand) (@Transfer.Prog.models_empty q37.stage) q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I q31)) _ q103 :); have q105 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q6 _ (Slot.b q31) _ (fun i => (q33 (q37.run i)).b) (@Transfer.Prog.models_empty q37.stage) q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q14.run (q28.run (q32.run
        (q37.run i))))) q105 q45 :); have q107 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I q31)) _ q103 :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.a q31) _ (fun i => (q33 (q37.run i)).a) (@Transfer.Prog.models_empty q37.stage) q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instInvHy._proof_1 ℝ Real.instInv (Slot.a q31)) _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ((Slot.a q31)⁻¹) _ (fun i => (q33 (q37.run i)).a⁻¹) (@Transfer.Prog.models_empty q37.stage) q110 :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q14.run (q28.run (q32.run (q37.run i))))) q111 q45 :); have q113 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q112 :);
        have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q31) _ q101 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.t q31) _ (fun i => (q33 (q37.run i)).t)
        (@Transfer.Prog.models_empty q37.stage) q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q14.run (q28.run (q32.run (q37.run i))))) q115 q45 :); have q117 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q116 :); have q118 := (Transfer.tr_and _ _ _ _ q107 (Transfer.tr_and _ _ _ _ q113 q117) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17 (Slot.a q31)) _
        (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q75 q108) :); have q126 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) q24) (ieval q17 (Slot.a q31)) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, Fin (q2 (q14.run (q28.run (q32.run
        (q37.run i))))) × Fin (q2 (q14.run (q28.run (q32.run (q37.run i))))) × Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩) (fun i => q15 (q28.run (q32.run (q37.run i))) (q33 (q37.run i)).a) q71 q125 :);
        have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17 (Slot.b q31)) _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q75 q104) :); have q128 := (@Transfer.Prog.models_push q37.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) q21) q119 (fun i =>
        ⟨⟨PUnit.unit, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, Fin (q2 (q14.run (q28.run (q32.run (q37.run i))))) × Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩) (fun i => q15 (q28.run (q32.run (q37.run i))) (q33
        (q37.run i)).b) q69 q127 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I q31)) _ q103 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.ell q31) _ (fun i => Band.ell (q33
        (q37.run i)).toBand) q115 q130 :); have q132 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q6 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr q6 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q6) MeshIndex) q17) (Slot.mu q31) (fun i =>
        ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, q15 (q28.run (q32.run (q37.run i)))⟩) (fun i => (q33 (q37.run i)).t * Band.ell (q33 (q37.run i)).toBand) q75 (Transfer.Prog.rep_read _ _ _ _ _ q129 _ q131) :);
        have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17 (Slot.mu q31)) _ q132 :); have q134 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) MeshIndex) q120 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q14.run (q28.run (q32.run
        (q37.run i)))))⟩, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩) (fun i => q15 (q28.run (q32.run (q37.run i))) ((q33 (q37.run i)).t * Band.ell (q33 (q37.run i)).toBand)) q86 q133 :);
        have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Slot.b q31)) _ q105 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ((Slot.b q31)⁻¹) _ (fun i => (q33
        (q37.run i)).b⁻¹) q111 q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ((Slot.a q31)⁻¹ - (Slot.b q31)⁻¹) _ (fun i => (q33 (q37.run i)).a⁻¹ - (q33 (q37.run i)).b⁻¹) q115
        (Transfer.Prog.rep_read _ _ _ _ _ q136 _ q138) :); have q140 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q6 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q6 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q6) MeshIndex) q17)
        (Slot.nu q31) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, q15 (q28.run (q32.run (q37.run i)))⟩) (fun i => (q33 (q37.run i)).t * ((q33 (q37.run i)).a⁻¹ - (q33 (q37.run i)).b⁻¹)) q75
        (Transfer.Prog.rep_read _ _ _ _ _ q135 _ q139) :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17 (Slot.nu q31)) _ q140 :); have q142 := (@Transfer.Prog.models_push q37.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) MeshIndex) q120) q121 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, Fin (q2 (q14.run (q28.run (q32.run
        (q37.run i)))))⟩, q15 (q28.run (q32.run (q37.run i))) ((q33 (q37.run i)).t * Band.ell (q33 (q37.run i)).toBand)⟩) (fun i => q15 (q28.run (q32.run (q37.run i))) ((q33 (q37.run i)).t * ((q33 (q37.run i)).a⁻¹ - (q33
        (q37.run i)).b⁻¹))) q134 q141 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 MeshIndex MeshIndex q120 q121) _ q142 :); have q144 := (@Transfer.Prog.models_push q37.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q21 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) q21) q119) q122 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, Fin (q2 (q14.run (q28.run (q32.run (q37.run i))))) × Fin
        (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, q15 (q28.run (q32.run (q37.run i))) (q33 (q37.run i)).b⟩) (fun i => (q15 (q28.run (q32.run (q37.run i))) ((q33 (q37.run i)).t * Band.ell (q33 (q37.run i)).toBand), q15 (q28.run
        (q32.run (q37.run i))) ((q33 (q37.run i)).t * ((q33 (q37.run i)).a⁻¹ - (q33 (q37.run i)).b⁻¹)))) q128 q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 MeshIndex q21 q119 q122) _ q144 :);
        have q146 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q24 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) q24) (ieval q17 (Slot.a q31))) q123 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q28.run (q32.run
        (q37.run i)))))⟩, Fin (q2 (q14.run (q28.run (q32.run (q37.run i))))) × Fin (q2 (q14.run (q28.run (q32.run (q37.run i))))) × Fin (q2 (q14.run (q28.run (q32.run (q37.run i)))))⟩, q15 (q28.run (q32.run (q37.run i))) (q33
        (q37.run i)).a⟩) (fun i => (q15 (q28.run (q32.run (q37.run i))) (q33 (q37.run i)).b, q15 (q28.run (q32.run (q37.run i))) ((q33 (q37.run i)).t * Band.ell (q33 (q37.run i)).toBand), q15 (q28.run (q32.run (q37.run i))) ((q33
        (q37.run i)).t * ((q33 (q37.run i)).a⁻¹ - (q33 (q37.run i)).b⁻¹)))) q126 q145 :); have q147 := (Transfer.tr_eq _ _ (slotCode z q31) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q124 _ q146) (@Rep.reidx _ _ _ q27 _
        (@Rep.reidx _ _ _ q27 q29 q30 q32) q37) :); have q148 := (Transfer.tr_arrow _ _ _ _ q100 (Transfer.tr_and (Live z q31) _ _ _ q118 q147) :); (Transfer.tr_arrow (Live z q36) _ _ _ q58 q148 :) :); (@Transfer.tr_all q32.stage q35
        (fun i => Stamp) (fun s => Live z s → slotCode z s = q27 → Live z q31 ∧ slotCode z q31 = q27) (fun i s => s.b ≤ q4 (q14.run (q28.run (q32.run i))) ∧ s.a⁻¹ ≤ q4 (q14.run (q28.run (q32.run i))) ∧ s.t ≤ q4 (q14.run (q28.run
        (q32.run i))) → (q15 (q28.run (q32.run i)) s.a, q15 (q28.run (q32.run i)) s.b, q15 (q28.run (q32.run i)) (s.t * Band.ell s.toBand), q15 (q28.run (q32.run i)) (s.t * (s.a⁻¹ - s.b⁻¹))) = q29 (q32.run i) → ((q33 i).b ≤ q4 (q14.run
        (q28.run (q32.run i))) ∧ (q33 i).a⁻¹ ≤ q4 (q14.run (q28.run (q32.run i))) ∧ (q33 i).t ≤ q4 (q14.run (q28.run (q32.run i)))) ∧ (q15 (q28.run (q32.run i)) (q33 i).a, q15 (q28.run (q32.run i)) (q33 i).b, q15 (q28.run (q32.run i))
        ((q33 i).t * Band.ell (q33 i).toBand), q15 (q28.run (q32.run i)) ((q33 i).t * ((q33 i).a⁻¹ - (q33 i).b⁻¹))) = q29 (q32.run i)) (@Transfer.tr_std q32.stage Type Stamp) q149 :) :); (@Transfer.tr_ex q28.stage q35 (fun i => Stamp)
        (fun t => ∀ (s : Slot), Live z s → slotCode z s = q27 → Live z t ∧ slotCode z t = q27) (fun i t => ∀ (s : Stamp), s.b ≤ q4 (q14.run (q28.run i)) ∧ s.a⁻¹ ≤ q4 (q14.run (q28.run i)) ∧ s.t ≤ q4 (q14.run (q28.run i)) → (q15
        (q28.run i) s.a, q15 (q28.run i) s.b, q15 (q28.run i) (s.t * Band.ell s.toBand), q15 (q28.run i) (s.t * (s.a⁻¹ - s.b⁻¹))) = q29 i → (t.b ≤ q4 (q14.run (q28.run i)) ∧ t.a⁻¹ ≤ q4 (q14.run (q28.run i)) ∧ t.t ≤ q4 (q14.run
        (q28.run i))) ∧ (q15 (q28.run i) t.a, q15 (q28.run i) t.b, q15 (q28.run i) (t.t * Band.ell t.toBand), q15 (q28.run i) (t.t * (t.a⁻¹ - t.b⁻¹))) = q29 i) (@Transfer.tr_std q28.stage Type Stamp) q151 :) :);
        have q154 := (Transfer.tr_all SlotCode _ (fun i => ∃ t, ∀ (s : Slot), Live z s → slotCode z s = i → Live z t ∧ slotCode z t = i) (fun (i : ShelfModel.Sample) (i_1 : Fin (q2 (q14.run i)) × Fin (q2 (q14.run i)) × Fin (q2
        (q14.run i)) × Fin (q2 (q14.run i))) => ∃ (t : Stamp), ∀ (s : Stamp), s.b ≤ q4 (q14.run i) ∧ s.a⁻¹ ≤ q4 (q14.run i) ∧ s.t ≤ q4 (q14.run i) → (q15 i s.a, q15 i s.b, q15 i (s.t * Band.ell s.toBand), q15 i
        (s.t * (s.a⁻¹ - s.b⁻¹))) = i_1 → (t.b ≤ q4 (q14.run i) ∧ t.a⁻¹ ≤ q4 (q14.run i) ∧ t.t ≤ q4 (q14.run i)) ∧ (q15 i t.a, q15 i t.b, q15 i (t.t * Band.ell t.toBand), q15 i (t.t * (t.a⁻¹ - t.b⁻¹))) = i_1) q26 q153 :); have q308 := (fun
        (q155 : Reidx q14.stage) (q156 : ∀ (i : ShelfModel.Sample) (i_1 : Fin (q2 (q14.run (q155.run i))) × Fin (q2 (q14.run (q155.run i))) × Fin (q2 (q14.run (q155.run i))) × Fin (q2 (q14.run
        (q155.run i)))), ∃ (t : Stamp), ∀ (s : Stamp), s.b ≤ q4 (q14.run (q155.run i)) ∧ s.a⁻¹ ≤ q4 (q14.run (q155.run i)) ∧ s.t ≤ q4 (q14.run (q155.run i)) → (q15 (q155.run i) s.a, q15 (q155.run i) s.b, q15 (q155.run i)
        (s.t * Band.ell s.toBand), q15 (q155.run i) (s.t * (s.a⁻¹ - s.b⁻¹))) = i_1 → (t.b ≤ q4 (q14.run (q155.run i)) ∧ t.a⁻¹ ≤ q4 (q14.run (q155.run i)) ∧ t.t ≤ q4 (q14.run (q155.run i))) ∧ (q15 (q155.run i) t.a, q15 (q155.run i) t.b, q15
        (q155.run i) (t.t * Band.ell t.toBand), q15 (q155.run i) (t.t * (t.a⁻¹ - t.b⁻¹))) = i_1) => have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ MeshIndex _ (fun i => Fin (q2 (q14.run (q155.run i))))
        (@Transfer.Prog.models_empty q155.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q155.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q14) q155))) :);
        have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ MeshIndex _ (fun i => Fin (q2 (q14.run (q155.run i)))) q157 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q155.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q14) q155))) :); have q159 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ q21 _ (fun i => Fin (q2 (q14.run (q155.run i))) × Fin (q2 (q14.run (q155.run i)))) q157 q159 :); have q161 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q160 :); have q162 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ q24 _ (fun i => Fin (q2 (q14.run (q155.run i))) × Fin (q2 (q14.run (q155.run i))) × Fin (q2 (q14.run (q155.run i)))) q157 q161 :); have q163 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q162 :);
        have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ SlotCode _ (fun i => Fin (q2 (q14.run (q155.run i))) × Fin (q2 (q14.run (q155.run i))) × Fin (q2 (q14.run (q155.run i))) × Fin (q2 (q14.run (q155.run i))))
        (@Transfer.Prog.models_empty q155.stage) q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q35 _ (fun i => Stamp) q164 (@Transfer.tr_std q155.stage Type Stamp) :); have q166 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q165 :); have q303 := (fun (q167 : Obj.El q168) (q169 : Reidx q155.stage) (q170 : (i : ShelfModel.Sample) → Fin (q2 (q14.run (q155.run (q169.run i)))) × Fin (q2 (q14.run (q155.run (q169.run i)))) × Fin (q2
        (q14.run (q155.run (q169.run i)))) × Fin (q2 (q14.run (q155.run (q169.run i)))) → Stamp) (q171 : Rep q169.stage q167 q170) => have q181 := (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q155) q169 :); have q198 := (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q14) q155) q169 :); have q301 := (fun (q172 : Slot) (q173 : Reidx q169.stage) (q174 : ShelfModel.Sample → Stamp) (q175 : Rep q173.stage q172 q174) => have q176 := (Transfer.Prog.models_push _ (fun ρ =>
        Stamp) q35 _ q172 _ q174 (@Transfer.Prog.models_empty q173.stage) q175 :); have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q172) _ q176 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _
        (Slot.I q172) _ (fun i => (q174 i).toBand) (@Transfer.Prog.models_empty q173.stage) q177 :); have q179 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I q172)) _ q178 :); have q180 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ (Slot.b q172) _ (fun i => (q174 i).b) (@Transfer.Prog.models_empty q173.stage) q179 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q14.run (q155.run (q169.run (q173.run i))))) q180
        (Rep.reidx q181 q173) :); have q183 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q182 :); have q184 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I q172)) _ q178 :);
        have q185 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.a q172) _ (fun i => (q174 i).a) (@Transfer.Prog.models_empty q173.stage) q184 :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv
        (Slot.a q172)) _ q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ((Slot.a q172)⁻¹) _ (fun i => (q174 i).a⁻¹) (@Transfer.Prog.models_empty q173.stage) q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ q7 _ (fun i => q4 (q14.run (q155.run (q169.run (q173.run i))))) q187 (Rep.reidx q181 q173) :); have q189 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q188 :); have q190 := (Transfer.Prog.rep_read _ _ _ _ _
        (Slot.t._proof_1 q172) _ q176 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.t q172) _ (fun i => (q174 i).t) (@Transfer.Prog.models_empty q173.stage) q190 :); have q192 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q14.run (q155.run (q169.run (q173.run i))))) q191 (Rep.reidx q181 q173) :); have q193 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q192 :);
        have q194 := (Transfer.tr_and _ _ _ _ q183 (Transfer.tr_and _ _ _ _ q189 q193) :); let q195 := (ieval q167 (slotCode z q172) :); let q196 := (Slot.I q195 :); have q197 := (@ieval._proof_1 SlotCode q35 q167 (slotCode z q172) :);
        have q199 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q2 (q14.run (q155.run (q169.run (q173.run i))))) (@Transfer.Prog.models_empty q173.stage) (Rep.reidx q198 q173) :);
        have q200 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q199 :); have q201 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ MeshIndex _ (fun i => Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))))
        (@Transfer.Prog.models_empty q173.stage) q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q21 _ (fun i => Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run
        (q173.run i)))))) q201 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ q201 q200)) :); have q203 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q202 :);
        have q204 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q24 _ (fun i => Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run
        (q173.run i)))))) q201 q203 :); have q205 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q204 :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ SlotCode _ (fun i => Fin (q2 (q14.run (q155.run (q169.run
        (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))))
        (@Transfer.Prog.models_empty q173.stage) q205 :); have q207 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q35 _ (fun i => Stamp) q206 (@Transfer.tr_std q173.stage Type Stamp) :); have q208 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) q168 _ q167 _ (fun i => q170 (q173.run i)) q207 (@Rep.reidx _ q168 _ q167 q170 q171 q173) :); let q209 := (ieval q17 (Slot.b q172) :); let q210 := (ieval q17 (Slot.mu q172) :); let q211 := (ieval q17
        (Slot.nu q172) :); let q212 := (ipair q210 q211 :); let q213 := (ipair q209 q212 :); have q214 := (@ipair._proof_1 MeshIndex q24 (ieval q17 (Slot.a q172)) q213 :); have q215 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q6 _
        (fun i => ℝ) (@Transfer.Prog.models_empty q173.stage) (@Transfer.tr_std q173.stage Type ℝ) :); have q216 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ MeshIndex _ (fun i => Fin (q2 (q14.run (q155.run (q169.run
        (q173.run i)))))) q215 q200 :); have q217 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q155) q169) q173 :); have q218 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q6 MeshIndex) _ q17 _ (fun i => q15 (q155.run (q169.run
        (q173.run i)))) q216 q217 :); have q219 := (@Transfer.Prog.models_push q173.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q6 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Arr q6 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q6) MeshIndex) q17) (Slot.a q172) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin
        (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, q15 (q155.run (q169.run (q173.run i)))⟩) (fun i => (q174 i).a) q218 q184 :); have q220 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17
        (Slot.a q172)) _ q219 :); have q221 := (@Transfer.Prog.models_push q173.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) q24) (ieval q17 (Slot.a q172)) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, Fin (q2 (q14.run (q155.run (q169.run
        (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩) (fun i => q15 (q155.run (q169.run (q173.run i))) (q174 i).a) q204 q220 :);
        have q222 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17 (Slot.b q172)) _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q218 q179) :); have q223 := (@Transfer.Prog.models_push q173.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) q21) q209 (fun i =>
        ⟨⟨PUnit.unit, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩) (fun i => q15 (q155.run (q169.run (q173.run i)))
        (q174 i).b) q202 q222 :); have q224 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q172) (Slot.ell q172) :); have q225 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I q172)) _ q178 :);
        have q226 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.ell q172) _ (fun i => Band.ell (q174 i).toBand) q191 q225 :); have q227 := (@Transfer.Prog.models_push q173.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q6 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q6 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q6) MeshIndex) q17) (Slot.mu q172) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, q15 (q155.run (q169.run
        (q173.run i)))⟩) (fun i => (q174 i).t * Band.ell (q174 i).toBand) q218 (Transfer.Prog.rep_read _ _ _ _ _ q224 _ q226) :); have q228 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17 (Slot.mu q172)) _ q227 :);
        have q229 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ MeshIndex _ (fun i => Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))) q201 q200 :); have q230 := (@Transfer.Prog.models_push q173.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) MeshIndex) q210
        (fun i => ⟨⟨PUnit.unit, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩) (fun i => q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell
        (q174 i).toBand)) q229 q228 :); have q231 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q172) ((Slot.a q172)⁻¹ - (Slot.b q172)⁻¹) :); have q232 := (@instSubHy._proof_1 ℝ Real.instSub ((Slot.a q172)⁻¹) ((Slot.b q172)⁻¹) :);
        have q233 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Slot.b q172)) _ q180 :); have q234 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ((Slot.b q172)⁻¹) _ (fun i => (q174 i).b⁻¹) q187 q233 :);
        have q235 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ((Slot.a q172)⁻¹ - (Slot.b q172)⁻¹) _ (fun i => (q174 i).a⁻¹ - (q174 i).b⁻¹) q191 (Transfer.Prog.rep_read _ _ _ _ _ q232 _ q234) :);
        have q236 := (@Transfer.Prog.models_push q173.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q6 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
        (Arr q6 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q6) MeshIndex) q17) (Slot.nu q172) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q14.run
        (q155.run (q169.run (q173.run i)))))⟩, q15 (q155.run (q169.run (q173.run i)))⟩) (fun i => (q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)) q218 (Transfer.Prog.rep_read _ _ _ _ _ q231 _ q235) :);
        have q237 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17 (Slot.nu q172)) _ q236 :); have q238 := (@Transfer.Prog.models_push q173.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ =>
        ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q8 Transfer.Prog.empty MeshIndex) MeshIndex) q210) q211 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, q15 (q155.run (q169.run
        (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand)⟩) (fun i => q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹))) q230 q237 :); have q239 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ipair._proof_1 MeshIndex MeshIndex q210 q211) _ q238 :); have q240 := (@Transfer.Prog.models_push q173.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q21 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) q21) q209) q212
        (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, q15 (q155.run (q169.run (q173.run i)))
        (q174 i).b⟩) (fun i => (q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))) q223 q239 :);
        have q241 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 MeshIndex q21 q209 q212) _ q240 :); have q242 := (@Transfer.Prog.models_push q173.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q24
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q8 Transfer.Prog.empty MeshIndex) q24) (ieval q17 (Slot.a q172))) q213 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run
        (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, q15 (q155.run (q169.run (q173.run i))) (q174 i).a⟩) (fun i => (q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run
        (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))) q221 q241 :); have q243 := (@Transfer.Prog.models_push q173.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) SlotCode (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q168 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty SlotCode) q35) q167) (slotCode z q172) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run
        (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, Stamp⟩, q170 (q173.run i)⟩) (fun i => (q15 (q155.run (q169.run (q173.run i)))
        (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))) q208 (Transfer.Prog.rep_read _ _ _ _ _ q214 _ q242) :); have q244 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q35 _ q195 _ (fun i => q170 (q173.run i) (q15 (q155.run (q169.run
        (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))) (@Transfer.Prog.models_empty q173.stage) (Transfer.Prog.rep_read _ _ _ _ _ q197 _ q243) :); have q245 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q195) _ q244 :);
        have q246 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ q196 _ (fun i => (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run
        (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).toBand) (@Transfer.Prog.models_empty q173.stage) q245 :);
        have q247 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 q196) _ q246 :); let q248 := (Slot.b q195 :); have q249 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q248 _ (fun i => (q170 (q173.run i) (q15 (q155.run (q169.run
        (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).b) (@Transfer.Prog.models_empty q173.stage) q247 :); have q250 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q14.run (q155.run (q169.run (q173.run i))))) q249
        (Rep.reidx q181 q173) :); have q251 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q250 :); let q252 := (Slot.a q195 :); have q253 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 q196) _ q246 :);
        have q254 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q252 _ (fun i => (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run
        (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).a) (@Transfer.Prog.models_empty q173.stage) q253 :);
        have q255 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q252) _ q254 :); let q256 := (q252⁻¹ :); have q257 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q256 _ (fun i => (q170 (q173.run i) (q15
        (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).a⁻¹) (@Transfer.Prog.models_empty q173.stage) q255 :); have q258 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q14.run (q155.run (q169.run (q173.run i))))) q257
        (Rep.reidx q181 q173) :); have q259 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q258 :); have q260 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q195) _ q244 :); let q261 := (Slot.t q195 :);
        have q262 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q261 _ (fun i => (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run
        (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).t) (@Transfer.Prog.models_empty q173.stage) q260 :);
        have q263 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q14.run (q155.run (q169.run (q173.run i))))) q262 (Rep.reidx q181 q173) :); have q264 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q263 :);
        have q265 := (Transfer.tr_and _ _ _ _ q251 (Transfer.tr_and _ _ _ _ q259 q264) :); let q266 := (ieval q17 q252 :); let q267 := (ieval q17 q248 :); let q268 := (Slot.mu q195 :); let q269 := (ieval q17 q268 :);
        let q270 := (Slot.nu q195 :); let q271 := (ieval q17 q270 :); let q272 := (ipair q269 q271 :); let q273 := (ipair q267 q272 :); have q274 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17 q252) _
        (@Transfer.Prog.models_push _ _ _ q6 _ q252 _ _ q218 q253) :); have q275 := (@Transfer.Prog.models_push q173.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) q24) q266 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, Fin (q2 (q14.run (q155.run (q169.run
        (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩) (fun i => q15 (q155.run (q169.run (q173.run i))) (q170 (q173.run i) (q15 (q155.run (q169.run
        (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).a) q204 q274 :); have q276 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17 q248) _ (@Transfer.Prog.models_push _ _ _ q6 _ q248 _ _ q218 q247) :);
        have q277 := (@Transfer.Prog.models_push q173.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q8 Transfer.Prog.empty MeshIndex) q21) q267 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run
        (q173.run i)))))⟩) (fun i => q15 (q155.run (q169.run (q173.run i))) (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).b) q202 q276 :); have q278 := (@instMulHy._proof_1 ℝ Real.instMul q261 (Slot.ell q195) :);
        have q279 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 q196) _ q246 :); have q280 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.ell q195) _ (fun i => Band.ell (q170 (q173.run i) (q15 (q155.run (q169.run
        (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).toBand) q262 q279 :); have q281 := (@Transfer.Prog.models_push q173.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q6 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q6 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q8 Transfer.Prog.empty q6) MeshIndex) q17) q268 (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, q15 (q155.run (q169.run (q173.run i)))⟩) (fun i => (q170 (q173.run i) (q15 (q155.run
        (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).t * Band.ell (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).toBand) q218 (Transfer.Prog.rep_read _ _ _ _ _ q278 _ q280) :);
        have q282 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17 q268) _ q281 :); have q283 := (@Transfer.Prog.models_push q173.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty MeshIndex) MeshIndex) q269 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q14.run (q155.run (q169.run
        (q173.run i)))))⟩, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩) (fun i => q15 (q155.run (q169.run (q173.run i))) ((q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run
        (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).t * Band.ell (q170 (q173.run i) (q15
        (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).toBand)) q229 q282 :); let q284 := (q248⁻¹ :); let q285 := (q256 - q284 :); have q286 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q248) _ q249 :);
        have q287 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q284 _ (fun i => (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run
        (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).b⁻¹) q257 q286 :); have q288 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instSubHy._proof_1 ℝ Real.instSub q256 q284) _ q287 :); have q289 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q285 _ (fun i => (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run
        (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).a⁻¹ - (q170 (q173.run i) (q15 (q155.run
        (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).b⁻¹) q262 q288 :); have q290 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q261 q285) _ q289 :); have q291 := (@Transfer.Prog.models_push q173.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q6 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q6 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q6) MeshIndex) q17) q270 (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, q15 (q155.run (q169.run
        (q173.run i)))⟩) (fun i => (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15
        (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).t * ((q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run
        (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).a⁻¹ - (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run
        (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).b⁻¹)) q218 q290 :);
        have q292 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q6 MeshIndex q17 q270) _ q291 :); have q293 := (@Transfer.Prog.models_push q173.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) MeshIndex
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q8 Transfer.Prog.empty MeshIndex) MeshIndex) q269) q271 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, q15 (q155.run (q169.run
        (q173.run i))) ((q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run
        (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).t * Band.ell (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run
        (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).toBand)⟩) (fun i => q15 (q155.run (q169.run (q173.run i))) ((q170 (q173.run i) (q15
        (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).t * ((q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).a⁻¹ - (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run
        (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).b⁻¹))) q283 q292 :);
        have q294 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 MeshIndex MeshIndex q269 q271) _ q293 :); have q295 := (@Transfer.Prog.models_push q173.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q21
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q8 Transfer.Prog.empty MeshIndex) q21) q267) q272 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run
        (q173.run i)))))⟩, q15 (q155.run (q169.run (q173.run i))) (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).b⟩) (fun i => (q15 (q155.run (q169.run (q173.run i))) ((q170 (q173.run i) (q15 (q155.run (q169.run
        (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).t * Band.ell (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).toBand), q15 (q155.run (q169.run (q173.run i))) ((q170 (q173.run i) (q15 (q155.run (q169.run
        (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).t * ((q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).a⁻¹ - (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run
        (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).b⁻¹)))) q277 q294 :);
        have q296 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 MeshIndex q21 q267 q272) _ q295 :); have q297 := (@Transfer.Prog.models_push q173.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q24
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q8 Transfer.Prog.empty MeshIndex) q24) q266) q273 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, Fin (q2 (q14.run (q155.run (q169.run (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run
        (q173.run i))))) × Fin (q2 (q14.run (q155.run (q169.run (q173.run i)))))⟩, q15 (q155.run (q169.run (q173.run i))) (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i)))
        (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).a⟩) (fun i => (q15 (q155.run (q169.run (q173.run i)))
        (q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run
        (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).b, q15 (q155.run (q169.run (q173.run i))) ((q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15
        (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).t * Band.ell (q170 (q173.run i) (q15 (q155.run (q169.run
        (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i)))
        ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).toBand), q15 (q155.run (q169.run (q173.run i))) ((q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run
        (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).t * ((q170 (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15
        (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).a⁻¹ - (q170
        (q173.run i) (q15 (q155.run (q169.run (q173.run i))) (q174 i).a, q15 (q155.run (q169.run (q173.run i))) (q174 i).b, q15 (q155.run (q169.run (q173.run i))) ((q174 i).t * Band.ell (q174 i).toBand), q15 (q155.run (q169.run
        (q173.run i))) ((q174 i).t * ((q174 i).a⁻¹ - (q174 i).b⁻¹)))).b⁻¹)))) q275 q296 :); have q298 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 MeshIndex q24 q266 q273) _ q297 :); have q299 := (Transfer.tr_eq _ _
        (slotCode z q195) (slotCode z q172) _ _ q298 (Transfer.Prog.rep_read _ _ _ _ _ q214 _ q242) :); (Transfer.tr_arrow (Live z q172) _ _ _ q194 (Transfer.tr_and (Live z q195) _ _ _ q265 q299) :) :); (@Transfer.tr_all q169.stage q35
        (fun i => Stamp) (fun s => Live z s → Live z (ieval q167 (slotCode z s)) ∧ slotCode z (ieval q167 (slotCode z s)) = slotCode z s) (fun i s => s.b ≤ q4 (q14.run (q155.run (q169.run i))) ∧ s.a⁻¹ ≤ q4 (q14.run (q155.run
        (q169.run i))) ∧ s.t ≤ q4 (q14.run (q155.run (q169.run i))) → ((q170 i (q15 (q155.run (q169.run i)) s.a, q15 (q155.run (q169.run i)) s.b, q15 (q155.run (q169.run i)) (s.t * Band.ell s.toBand), q15 (q155.run (q169.run i))
        (s.t * (s.a⁻¹ - s.b⁻¹)))).b ≤ q4 (q14.run (q155.run (q169.run i))) ∧ (q170 i (q15 (q155.run (q169.run i)) s.a, q15 (q155.run (q169.run i)) s.b, q15 (q155.run (q169.run i)) (s.t * Band.ell s.toBand), q15 (q155.run (q169.run i))
        (s.t * (s.a⁻¹ - s.b⁻¹)))).a⁻¹ ≤ q4 (q14.run (q155.run (q169.run i))) ∧ (q170 i (q15 (q155.run (q169.run i)) s.a, q15 (q155.run (q169.run i)) s.b, q15 (q155.run (q169.run i)) (s.t * Band.ell s.toBand), q15 (q155.run (q169.run i))
        (s.t * (s.a⁻¹ - s.b⁻¹)))).t ≤ q4 (q14.run (q155.run (q169.run i)))) ∧ (q15 (q155.run (q169.run i)) (q170 i (q15 (q155.run (q169.run i)) s.a, q15 (q155.run (q169.run i)) s.b, q15 (q155.run (q169.run i)) (s.t * Band.ell s.toBand), q15
        (q155.run (q169.run i)) (s.t * (s.a⁻¹ - s.b⁻¹)))).a, q15 (q155.run (q169.run i)) (q170 i (q15 (q155.run (q169.run i)) s.a, q15 (q155.run (q169.run i)) s.b, q15 (q155.run (q169.run i)) (s.t * Band.ell s.toBand), q15 (q155.run
        (q169.run i)) (s.t * (s.a⁻¹ - s.b⁻¹)))).b, q15 (q155.run (q169.run i)) ((q170 i (q15 (q155.run (q169.run i)) s.a, q15 (q155.run (q169.run i)) s.b, q15 (q155.run (q169.run i)) (s.t * Band.ell s.toBand), q15 (q155.run (q169.run i))
        (s.t * (s.a⁻¹ - s.b⁻¹)))).t * Band.ell (q170 i (q15 (q155.run (q169.run i)) s.a, q15 (q155.run (q169.run i)) s.b, q15 (q155.run (q169.run i)) (s.t * Band.ell s.toBand), q15 (q155.run (q169.run i))
        (s.t * (s.a⁻¹ - s.b⁻¹)))).toBand), q15 (q155.run (q169.run i)) ((q170 i (q15 (q155.run (q169.run i)) s.a, q15 (q155.run (q169.run i)) s.b, q15 (q155.run (q169.run i)) (s.t * Band.ell s.toBand), q15 (q155.run (q169.run i))
        (s.t * (s.a⁻¹ - s.b⁻¹)))).t * ((q170 i (q15 (q155.run (q169.run i)) s.a, q15 (q155.run (q169.run i)) s.b, q15 (q155.run (q169.run i)) (s.t * Band.ell s.toBand), q15 (q155.run (q169.run i)) (s.t * (s.a⁻¹ - s.b⁻¹)))).a⁻¹ - (q170 i
        (q15 (q155.run (q169.run i)) s.a, q15 (q155.run (q169.run i)) s.b, q15 (q155.run (q169.run i)) (s.t * Band.ell s.toBand), q15 (q155.run (q169.run i)) (s.t * (s.a⁻¹ - s.b⁻¹)))).b⁻¹))) = (q15 (q155.run (q169.run i)) s.a, q15 (q155.run
        (q169.run i)) s.b, q15 (q155.run (q169.run i)) (s.t * Band.ell s.toBand), q15 (q155.run (q169.run i)) (s.t * (s.a⁻¹ - s.b⁻¹)))) (@Transfer.tr_std q169.stage Type Stamp) q301 :) :); have q304 := (@Transfer.tr_ex q155.stage q168
        (fun i => Fin (q2 (q14.run (q155.run i))) × Fin (q2 (q14.run (q155.run i))) × Fin (q2 (q14.run (q155.run i))) × Fin (q2 (q14.run (q155.run i))) → Stamp) (fun f => ∀ (s : Slot), Live z s → Live z (ieval f (slotCode z s)) ∧ slotCode z
        (ieval f (slotCode z s)) = slotCode z s) (fun i f => ∀ (s : Stamp), s.b ≤ q4 (q14.run (q155.run i)) ∧ s.a⁻¹ ≤ q4 (q14.run (q155.run i)) ∧ s.t ≤ q4 (q14.run (q155.run i)) → ((f (q15 (q155.run i) s.a, q15 (q155.run i) s.b, q15
        (q155.run i) (s.t * Band.ell s.toBand), q15 (q155.run i) (s.t * (s.a⁻¹ - s.b⁻¹)))).b ≤ q4 (q14.run (q155.run i)) ∧ (f (q15 (q155.run i) s.a, q15 (q155.run i) s.b, q15 (q155.run i) (s.t * Band.ell s.toBand), q15 (q155.run i)
        (s.t * (s.a⁻¹ - s.b⁻¹)))).a⁻¹ ≤ q4 (q14.run (q155.run i)) ∧ (f (q15 (q155.run i) s.a, q15 (q155.run i) s.b, q15 (q155.run i) (s.t * Band.ell s.toBand), q15 (q155.run i) (s.t * (s.a⁻¹ - s.b⁻¹)))).t ≤ q4 (q14.run (q155.run i))) ∧ (q15
        (q155.run i) (f (q15 (q155.run i) s.a, q15 (q155.run i) s.b, q15 (q155.run i) (s.t * Band.ell s.toBand), q15 (q155.run i) (s.t * (s.a⁻¹ - s.b⁻¹)))).a, q15 (q155.run i) (f (q15 (q155.run i) s.a, q15 (q155.run i) s.b, q15 (q155.run i)
        (s.t * Band.ell s.toBand), q15 (q155.run i) (s.t * (s.a⁻¹ - s.b⁻¹)))).b, q15 (q155.run i) ((f (q15 (q155.run i) s.a, q15 (q155.run i) s.b, q15 (q155.run i) (s.t * Band.ell s.toBand), q15 (q155.run i)
        (s.t * (s.a⁻¹ - s.b⁻¹)))).t * Band.ell (f (q15 (q155.run i) s.a, q15 (q155.run i) s.b, q15 (q155.run i) (s.t * Band.ell s.toBand), q15 (q155.run i) (s.t * (s.a⁻¹ - s.b⁻¹)))).toBand), q15 (q155.run i) ((f (q15 (q155.run i) s.a, q15
        (q155.run i) s.b, q15 (q155.run i) (s.t * Band.ell s.toBand), q15 (q155.run i) (s.t * (s.a⁻¹ - s.b⁻¹)))).t * ((f (q15 (q155.run i) s.a, q15 (q155.run i) s.b, q15 (q155.run i) (s.t * Band.ell s.toBand), q15 (q155.run i)
        (s.t * (s.a⁻¹ - s.b⁻¹)))).a⁻¹ - (f (q15 (q155.run i) s.a, q15 (q155.run i) s.b, q15 (q155.run i) (s.t * Band.ell s.toBand), q15 (q155.run i) (s.t * (s.a⁻¹ - s.b⁻¹)))).b⁻¹))) = (q15 (q155.run i) s.a, q15 (q155.run i) s.b, q15
        (q155.run i) (s.t * Band.ell s.toBand), q15 (q155.run i) (s.t * (s.a⁻¹ - s.b⁻¹)))) q166 q303 :); have q306 := (fun (q305 : ShelfModel.Sample) => q0 _ _ _ (q156 q305) :); (Transfer.doneBase q155.stage _
        (Transfer.finish _ _ q304 q306) :) :); (Transfer.dischargeProof _ _ _ e _ q154 q308 :) :); (Transfer.discharge _ _ (Arr q6 MeshIndex) _ _ q13 q309 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q311 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q313 :)
      exact Transfer.doneClose _ _ q315); clear e; intro capture capture capture e)
  choose f hf using e
  exact ⟨f,fun s l => hf _ s l rfl⟩

set_option maxHeartbeats 4000000 in
lemma near_slot {s t} (hs : z.Live s) (ht : z.Live t) (e : z.slotCode s = z.slotCode t) :
    s.a =ₐ[z.G.v] t.a ∧ s.b =ₐ[z.G.v] t.b ∧ s.mu =ₐ[z.G.v] t.mu ∧ s.nu =ₐ[z.G.v] t.nu := by
  have h : z.G.roundCap s.a = z.G.roundCap t.a ∧ z.G.roundCap s.b = z.G.roundCap t.b ∧
      z.G.roundCap s.mu = z.G.roundCap t.mu ∧ z.G.roundCap s.nu = z.G.roundCap t.nu := by
    (suffices q0 : ∀ (capture : ℕ) (capture_1 : ℝ → Fin capture) {s t : Stamp}, (capture_1 s.a, capture_1 s.b, capture_1 (s.t * Band.ell s.toBand), capture_1 (s.t * (s.a⁻¹ - s.b⁻¹))) = (capture_1 t.a, capture_1 t.b, capture_1
       (t.t * Band.ell t.toBand), capture_1 (t.t * (t.a⁻¹ - t.b⁻¹))) → capture_1 s.a = capture_1 t.a ∧ capture_1 s.b = capture_1 t.b ∧ capture_1 (s.t * Band.ell s.toBand) = capture_1 (t.t * Band.ell t.toBand) ∧ capture_1
       (s.t * (s.a⁻¹ - s.b⁻¹)) = capture_1 (t.t * (t.a⁻¹ - t.b⁻¹)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q5 := fixed ℝ
        let q14 := Scale.roundCap z.G
        let q19 := ProdObj MeshIndex MeshIndex
        let q20 := ProdObj MeshIndex q19
        let q21 := ieval q14 (Slot.a s)
        let q22 := ieval q14 (Slot.b s)
        let q23 := ieval q14 (Slot.mu s)
        let q24 := ieval q14 (Slot.nu s)
        let q25 := ipair q23 q24
        let q26 := ipair q22 q25
        have q47 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t s) (Slot.ell s)
        let q55 := (Slot.a s)⁻¹ - (Slot.b s)⁻¹
        have q56 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t s) q55
        have q57 := @instSubHy._proof_1 ℝ Real.instSub ((Slot.a s)⁻¹) ((Slot.b s)⁻¹)
        let q73 := ieval q14 (Slot.a t)
        let q74 := ieval q14 (Slot.b t)
        let q75 := ieval q14 (Slot.mu t)
        let q76 := ieval q14 (Slot.nu t)
        let q77 := ipair q75 q76
        let q78 := ipair q74 q77
        have q90 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t t) (Slot.ell t)
        let q98 := (Slot.a t)⁻¹ - (Slot.b t)⁻¹
        have q99 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t t) q98
        have q100 := @instSubHy._proof_1 ℝ Real.instSub ((Slot.a t)⁻¹) ((Slot.b t)⁻¹)
        have q165 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :); have q163 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ MeshIndex _ (fun i => Fin (q2 i)) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q161 := (fun
          (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → ℝ → Fin (q2 (q11.run i))) (q13 : Rep q11.stage q14 q12) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ MeshIndex _ (fun i => Fin (q2 (q11.run i)))
          (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ _ q2 q3 q11))) :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ MeshIndex _ (fun i => Fin (q2 (q11.run i))) q27 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ _ q2 q3 q11))) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _
          (fun i => Fin (q2 (q11.run i)) × Fin (q2 (q11.run i))) q27 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin (q2
          (q11.run i)) × Fin (q2 (q11.run i)) × Fin (q2 (q11.run i))) q27 q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => ℝ) (@Transfer.Prog.models_empty q11.stage)
          (@Transfer.tr_std q11.stage Type ℝ) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ MeshIndex _ (fun i => Fin (q2 (q11.run i))) q33 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ _ q2 q3 q11))) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q5 MeshIndex) _ q14 _ q12 q34 q13 :); have q159 := (fun
          (q15 : ShelfModel.Sample → Stamp) (q16 : Rep q11.stage s q15) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q15 (@Transfer.Prog.models_empty q11.stage) q16 :);
          have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q15 i).toBand)
          (@Transfer.Prog.models_empty q11.stage) q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q38 :); have q40 := (@Transfer.Prog.models_push q11.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.a s) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q11.run i))⟩, q12 i⟩) (fun i => (q15 i).a) q35 q39 :);
          have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.a s)) _ q40 :); have q42 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty MeshIndex) q20) q21 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q11.run i))⟩, Fin (q2 (q11.run i)) × Fin (q2
          (q11.run i)) × Fin (q2 (q11.run i))⟩) (fun i => q12 i (q15 i).a) q32 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q38 :); have q44 := (@Transfer.Prog.models_push q11.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.b s) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q11.run i))⟩, q12 i⟩) (fun i => (q15 i).b) q35 q43 :);
          have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.b s)) _ q44 :); have q46 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty MeshIndex) q19) q22 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q11.run i))⟩, Fin (q2 (q11.run i)) × Fin (q2
          (q11.run i))⟩) (fun i => q12 i (q15 i).b) q30 q45 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 s) _ q36 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (Slot.t s) _ (fun i => (q15 i).t)
          (@Transfer.Prog.models_empty q11.stage) q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I s)) _ q38 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (Slot.ell s) _ (fun i => Band.ell
          (q15 i).toBand) q49 q50 :); have q52 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.mu s) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin
          (q2 (q11.run i))⟩, q12 i⟩) (fun i => (q15 i).t * Band.ell (q15 i).toBand) q35 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q51) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.mu s)) _ q52 :);
          have q54 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty MeshIndex) MeshIndex) q23 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q11.run i))⟩, Fin (q2 (q11.run i))⟩) (fun i => q12 i ((q15 i).t * Band.ell (q15 i).toBand)) q28 q53 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (Slot.a s) _ (fun i => (q15 i).a) (@Transfer.Prog.models_empty q11.stage) q39 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv
          (Slot.a s)) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ ((Slot.a s)⁻¹) _ (fun i => (q15 i).a⁻¹) (@Transfer.Prog.models_empty q11.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _
          (Slot.b s) _ (fun i => (q15 i).b) (@Transfer.Prog.models_empty q11.stage) q43 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Slot.b s)) _ q61 :); have q63 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q5 _ ((Slot.b s)⁻¹) _ (fun i => (q15 i).b⁻¹) q60 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q55 _ (fun i => (q15 i).a⁻¹ - (q15 i).b⁻¹) q49 (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q63) :);
          have q65 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
          (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.nu s) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2
          (q11.run i))⟩, q12 i⟩) (fun i => (q15 i).t * ((q15 i).a⁻¹ - (q15 i).b⁻¹)) q35 (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q64) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.nu s)) _ q65 :);
          have q67 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty MeshIndex) MeshIndex) q23) q24 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q11.run i))⟩, Fin (q2
          (q11.run i))⟩, q12 i ((q15 i).t * Band.ell (q15 i).toBand)⟩) (fun i => q12 i ((q15 i).t * ((q15 i).a⁻¹ - (q15 i).b⁻¹))) q54 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ipair._proof_1 MeshIndex MeshIndex q23 q24) _ q67 :); have q69 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q19 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty MeshIndex) q19) q22) q25
          (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q11.run i))⟩, Fin (q2 (q11.run i)) × Fin (q2 (q11.run i))⟩, q12 i (q15 i).b⟩) (fun i => (q12 i ((q15 i).t * Band.ell (q15 i).toBand), q12 i ((q15 i).t * ((q15 i).a⁻¹ - (q15 i).b⁻¹)))) q46 q68 :);
          have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 MeshIndex q19 q22 q25) _ q69 :); have q71 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q20
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty MeshIndex) q20) q21) q26 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q11.run i))⟩, Fin (q2 (q11.run i)) × Fin (q2 (q11.run i)) × Fin (q2 (q11.run i))⟩, q12 i (q15 i).a⟩) (fun i => (q12 i (q15 i).b, q12 i
          ((q15 i).t * Band.ell (q15 i).toBand), q12 i ((q15 i).t * ((q15 i).a⁻¹ - (q15 i).b⁻¹)))) q42 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 MeshIndex q20 q21 q26) _ q71 :); have q157 := (fun
          (q17 : ShelfModel.Sample → Stamp) (q18 : Rep q11.stage t q17) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ q17 (@Transfer.Prog.models_empty q11.stage) q18 :);
          have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 t) _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I t) _ (fun i => (q17 i).toBand)
          (@Transfer.Prog.models_empty q11.stage) q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I t)) _ q81 :); have q83 := (@Transfer.Prog.models_push q11.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.a t) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q11.run i))⟩, q12 i⟩) (fun i => (q17 i).a) q35 q82 :);
          have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.a t)) _ q83 :); have q85 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty MeshIndex) q20) q73 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q11.run i))⟩, Fin (q2 (q11.run i)) × Fin (q2
          (q11.run i)) × Fin (q2 (q11.run i))⟩) (fun i => q12 i (q17 i).a) q32 q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I t)) _ q81 :); have q87 := (@Transfer.Prog.models_push q11.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.b t) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q11.run i))⟩, q12 i⟩) (fun i => (q17 i).b) q35 q86 :);
          have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.b t)) _ q87 :); have q89 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty MeshIndex) q19) q74 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q11.run i))⟩, Fin (q2 (q11.run i)) × Fin (q2
          (q11.run i))⟩) (fun i => q12 i (q17 i).b) q30 q88 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 t) _ q79 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (Slot.t t) _ (fun i => (q17 i).t)
          (@Transfer.Prog.models_empty q11.stage) q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I t)) _ q81 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (Slot.ell t) _ (fun i => Band.ell
          (q17 i).toBand) q92 q93 :); have q95 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.mu t) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin
          (q2 (q11.run i))⟩, q12 i⟩) (fun i => (q17 i).t * Band.ell (q17 i).toBand) q35 (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q94) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.mu t)) _ q95 :);
          have q97 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty MeshIndex) MeshIndex) q75 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q11.run i))⟩, Fin (q2 (q11.run i))⟩) (fun i => q12 i ((q17 i).t * Band.ell (q17 i).toBand)) q28 q96 :);
          have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (Slot.a t) _ (fun i => (q17 i).a) (@Transfer.Prog.models_empty q11.stage) q82 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv
          (Slot.a t)) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ ((Slot.a t)⁻¹) _ (fun i => (q17 i).a⁻¹) (@Transfer.Prog.models_empty q11.stage) q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q5 _ (Slot.b t) _ (fun i => (q17 i).b) (@Transfer.Prog.models_empty q11.stage) q86 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Slot.b t)) _ q104 :);
          have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ ((Slot.b t)⁻¹) _ (fun i => (q17 i).b⁻¹) q103 q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q98 _ (fun i => (q17 i).a⁻¹ - (q17 i).b⁻¹) q92
          (Transfer.Prog.rep_read _ _ _ _ _ q100 _ q106) :); have q108 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.nu t) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q11.run i))⟩, q12 i⟩) (fun i => (q17 i).t * ((q17 i).a⁻¹ - (q17 i).b⁻¹)) q35 (Transfer.Prog.rep_read _ _ _ _ _ q99 _ q107) :);
          have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.nu t)) _ q108 :); have q110 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ =>
          ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty MeshIndex) MeshIndex) q75) q76 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q11.run i))⟩, Fin (q2 (q11.run i))⟩, q12 i ((q17 i).t * Band.ell (q17 i).toBand)⟩) (fun i => q12 i
          ((q17 i).t * ((q17 i).a⁻¹ - (q17 i).b⁻¹))) q97 q109 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 MeshIndex MeshIndex q75 q76) _ q110 :); have q112 := (@Transfer.Prog.models_push q11.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q19 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty MeshIndex) q19) q74) q77 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q11.run i))⟩, Fin (q2 (q11.run i)) × Fin (q2 (q11.run i))⟩, q12 i (q17 i).b⟩) (fun i => (q12 i
          ((q17 i).t * Band.ell (q17 i).toBand), q12 i ((q17 i).t * ((q17 i).a⁻¹ - (q17 i).b⁻¹)))) q89 q111 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 MeshIndex q19 q74 q77) _ q112 :);
          have q114 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) MeshIndex (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty MeshIndex) q20) q73) q78 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q11.run i))⟩, Fin (q2 (q11.run i)) × Fin (q2
          (q11.run i)) × Fin (q2 (q11.run i))⟩, q12 i (q17 i).a⟩) (fun i => (q12 i (q17 i).b, q12 i ((q17 i).t * Band.ell (q17 i).toBand), q12 i ((q17 i).t * ((q17 i).a⁻¹ - (q17 i).b⁻¹)))) q85 q113 :);
          have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 MeshIndex q20 q73 q78) _ q114 :); have q116 := (Transfer.tr_eq _ _ (slotCode z s) (slotCode z t) _ _ q72 q115 :); have q156 := (fun (q117 : Reidx q11.stage)
          (q118 : ∀ (i : ShelfModel.Sample), (q12 (q117.run i) (q15 (q117.run i)).a, q12 (q117.run i) (q15 (q117.run i)).b, q12 (q117.run i) ((q15 (q117.run i)).t * Band.ell (q15 (q117.run i)).toBand), q12 (q117.run i) ((q15
          (q117.run i)).t * ((q15 (q117.run i)).a⁻¹ - (q15 (q117.run i)).b⁻¹))) = (q12 (q117.run i) (q17 (q117.run i)).a, q12 (q117.run i) (q17 (q117.run i)).b, q12 (q117.run i) ((q17 (q117.run i)).t * Band.ell (q17
          (q117.run i)).toBand), q12 (q117.run i) ((q17 (q117.run i)).t * ((q17 (q117.run i)).a⁻¹ - (q17 (q117.run i)).b⁻¹)))) => have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => ℝ)
          (@Transfer.Prog.models_empty q117.stage) (@Transfer.tr_std q117.stage Type ℝ) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q2 (q11.run (q117.run i)))
          (@Transfer.Prog.models_empty q117.stage) (Rep.reidx (Rep.reidx q3 q11) q117) :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ MeshIndex _
          (fun i => Fin (q2 (q11.run (q117.run i)))) q119 q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q5 MeshIndex) _ q14 _ (fun i => q12 (q117.run i)) q122 (Rep.reidx q13 q117) :);
          have q124 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q15 (q117.run i)).toBand) (@Transfer.Prog.models_empty q117.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Slot.I._proof_1 s) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q117.stage) (@Rep.reidx _ _ _ s q15 q16 q117))) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q124 :);
          have q126 := (@Transfer.Prog.models_push q117.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
          (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.a s) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q11.run
          (q117.run i)))⟩, q12 (q117.run i)⟩) (fun i => (q15 (q117.run i)).a) q123 q125 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.a s)) _ q126 :); have q128 := (Transfer.Prog.models_push _
          (fun ρ => Band) (fixed Band) _ (Slot.I t) _ (fun i => (q17 (q117.run i)).toBand) (@Transfer.Prog.models_empty q117.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Slot.I._proof_1 t) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ t _ _ (@Transfer.Prog.models_empty q117.stage) (@Rep.reidx _ _ _ t q17 q18 q117))) :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I t)) _ q128 :);
          have q130 := (@Transfer.Prog.models_push q117.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
          (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.a t) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q11.run
          (q117.run i)))⟩, q12 (q117.run i)⟩) (fun i => (q17 (q117.run i)).a) q123 q129 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.a t)) _ q130 :); have q132 := (Transfer.tr_eq _ _ q22 q74 _ _
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.b s)) _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q123 (@Transfer.Prog.rep_read _ _ _ _ _ q5 (HB.b._proof_1 (Slot.I s)) _ q124)))
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.b t)) _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q123 (@Transfer.Prog.rep_read _ _ _ _ _ q5 (HB.b._proof_1 (Slot.I t)) _ q128))) :);
          have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (Slot.t s) _ (fun i => (q15 (q117.run i)).t) (@Transfer.Prog.models_empty q117.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q5 (Slot.t._proof_1 s) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q117.stage) (@Rep.reidx _ _ _ s q15 q16 q117))) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (Slot.ell s) _ (fun i => Band.ell
          (q15 (q117.run i)).toBand) q133 (@Transfer.Prog.rep_read _ _ _ _ _ q5 (HB.ell._proof_1 (Slot.I s)) _ q124) :); have q135 := (@Transfer.Prog.models_push q117.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))
          (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.mu s) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q11.run (q117.run i)))⟩, q12 (q117.run i)⟩) (fun i => (q15 (q117.run i)).t * Band.ell (q15 (q117.run i)).toBand) q123
          (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q134) :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.mu s)) _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (Slot.t t) _
          (fun i => (q17 (q117.run i)).t) (@Transfer.Prog.models_empty q117.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q5 (Slot.t._proof_1 t) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ t _ _ (@Transfer.Prog.models_empty q117.stage)
          (@Rep.reidx _ _ _ t q17 q18 q117))) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ (Slot.ell t) _ (fun i => Band.ell (q17 (q117.run i)).toBand) q137 (@Transfer.Prog.rep_read _ _ _ _ _ q5 (HB.ell._proof_1
          (Slot.I t)) _ q128) :); have q139 := (@Transfer.Prog.models_push q117.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.mu t) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin
          (q2 (q11.run (q117.run i)))⟩, q12 (q117.run i)⟩) (fun i => (q17 (q117.run i)).t * Band.ell (q17 (q117.run i)).toBand) q123 (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q138) :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q5 MeshIndex q14 (Slot.mu t)) _ q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ ((Slot.a s)⁻¹) _ (fun i => (q15 (q117.run i)).a⁻¹) (@Transfer.Prog.models_empty q117.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ q5 (@instInvHy._proof_1 ℝ Real.instInv (Slot.a s)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q5 _ _ _ _ (@Transfer.Prog.models_empty q117.stage) q125)) :);
          have q142 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ ((Slot.b s)⁻¹) _ (fun i => (q15 (q117.run i)).b⁻¹) q141 (@Transfer.Prog.rep_read _ _ _ _ _ q5 (@instInvHy._proof_1 ℝ Real.instInv (Slot.b s)) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q5 _ _ _ _ (@Transfer.Prog.models_empty q117.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q5 (HB.b._proof_1 (Slot.I s)) _ q124))) :); have q143 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q5 _ q55 _ (fun i => (q15 (q117.run i)).a⁻¹ - (q15 (q117.run i)).b⁻¹) q133 (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q142) :); have q144 := (@Transfer.Prog.models_push q117.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.nu s) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q11.run (q117.run i)))⟩, q12 (q117.run i)⟩) (fun i => (q15
          (q117.run i)).t * ((q15 (q117.run i)).a⁻¹ - (q15 (q117.run i)).b⁻¹)) q123 (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q143) :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.nu s)) _ q144 :);
          have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ ((Slot.a t)⁻¹) _ (fun i => (q17 (q117.run i)).a⁻¹) (@Transfer.Prog.models_empty q117.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q5 (@instInvHy._proof_1 ℝ Real.instInv
          (Slot.a t)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q5 _ _ _ _ (@Transfer.Prog.models_empty q117.stage) q129)) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ ((Slot.b t)⁻¹) _ (fun i => (q17
          (q117.run i)).b⁻¹) q146 (@Transfer.Prog.rep_read _ _ _ _ _ q5 (@instInvHy._proof_1 ℝ Real.instInv (Slot.b t)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q5 _ _ _ _ (@Transfer.Prog.models_empty q117.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ q5 (HB.b._proof_1 (Slot.I t)) _ q128))) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q98 _ (fun i => (q17 (q117.run i)).a⁻¹ - (q17 (q117.run i)).b⁻¹) q137
          (Transfer.Prog.rep_read _ _ _ _ _ q100 _ q147) :); have q149 := (@Transfer.Prog.models_push q117.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q5 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q5 MeshIndex) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty q5) MeshIndex) q14) (Slot.nu t) (fun i => ⟨⟨⟨PUnit.unit, ℝ⟩, Fin (q2 (q11.run (q117.run i)))⟩, q12 (q117.run i)⟩) (fun i => (q17 (q117.run i)).t * ((q17 (q117.run i)).a⁻¹ - (q17
          (q117.run i)).b⁻¹)) q123 (Transfer.Prog.rep_read _ _ _ _ _ q99 _ q148) :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 MeshIndex q14 (Slot.nu t)) _ q149 :); have q151 := (Transfer.tr_and _ _ _ _
          (Transfer.tr_eq _ _ q23 q75 _ _ q136 q140) (Transfer.tr_eq _ _ q24 q76 _ _ q145 q150) :); have q152 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ q21 q73 _ _ q127 q131) (Transfer.tr_and _ _ _ _ q132 q151) :); have q154 := (fun
          (q153 : ShelfModel.Sample) => q0 _ _ (q118 q153) :); (Transfer.doneBase q117.stage _ (Transfer.finish _ _ q152 q154) :) :); (Transfer.dischargeProof _ _ _ e _ q116 q156 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q11.stage Type Stamp) q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type Stamp) q159 :) :); (Transfer.discharge _ _ (Arr q5 MeshIndex) _ _ q10 q161 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q163 :)
        exact Transfer.doneClose _ _ q165); clear s t hs ht e; intro capture capture s t e)
    simpa only [Prod.mk.injEq] using e
  have get {x y} (e : z.G.roundCap x = z.G.roundCap y) (a : 0 ≤ x) (b : x ≤ z.G.v)
      (c : 0 ≤ y) (d : y ≤ z.G.v) : x =ₐ[z.G.v] y := by
    have h := (z.G.upper_approx a b).2
    rw [e] at h; (set_option backward.isDefEq.respectTransparency false in
                  let q2 := z.toSettings
                  let q3 := q2.G
                  let q4 := Scale.v q3
                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                  let q8 := Tropic.Step.two q7
                  let q9 := Scale.upper q3 (ieval (Scale.roundCap q3) y)
                  let q10 := x - q9
                  let q11 := Tropic.Step.one q7
                  let q12 := y - q9
                  let q13 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q11) fun h => x - y)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => y) fun h => x)
                    (Tropic.fork q7 5 (fun h => q12) fun h => q9)) }
                  have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 5 q12 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 6 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 3 y 13 rfl rfl) (Tropic.Op.subRow q7 y q9)
                  have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 6 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 x 13 rfl rfl) (Tropic.Op.subRow q7 x q9)
                  have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q15)
                  have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 2 _ 13 rfl rfl) y _ (@Tropic.spot_intro q7 _ 3 y 13 rfl rfl) x _ (@Tropic.spot_intro q7 _ 4 x 13 rfl rfl)
                    (@Tropic.Op.subRow q7 x y)) _ q16
                  have q21 := And.right (And.right (And.right (Settings.gaps q2)))
                  have q22 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (Params.d z)) q2.bar q11) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                  have q23 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q11 (And.left q21) (Tropic.Step.cmp_z _ _ _ _ q22)
                  have q25 := @Iff.mp _ (¬Tropic.Cmp q7 q4 q11 q12) (@Iff.refl _) (@And.right _ _ (@Scale.upper_approx q3 y c d))
                  have q28 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                  have q38 := @Iff.mp _ (¬Tropic.Cmp q7 q4 q11 q10) (@Iff.refl _) h
                  have q40 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                  have q42 := fun (q1 : ¬AlmostEq q4 x y) => have q20 := (fun (q19 : ¬Tropic.Cmp q7 q4 q11 (x - y)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 :);
                    have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 (x - y) 13 rfl rfl) (Classical.byContradiction q20) q23 (Tropic.Mag.rootMark q7 q4) :);
                    have q30 := (fun (q18 : Tropic.Cmp q7 q8 (x - y) q12) => have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 2 (x - y) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 5 q12 13 rfl rfl) q18 q24
                    (Tropic.Mag.twoMark q7 q4) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 5 q12 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q11 13 rfl rfl) q25 (Tropic.Step.cmp_link _ _ _ _ q18 q24) _
                    (Tropic.Mag.plus _ _ _ _ q26 _ q27) q28 :); (Tropic.Mag.finish _ _ q29 :) :); have q31 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q13 5 q12 13 rfl rfl) q30 :); have q36 := (fun
                    (q5 : ¬Tropic.Cmp q7 q8 (x - y) q10) => have q32 := (Tropic.Lin.ofSmall q7 q13 false (x - y) false q10 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q7 q13 0 q10 13 rfl rfl) q5 :);
                    have q33 := (Tropic.Lin.plus q7 q13 false (x - y) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q31 (Tropic.Pack.spot (Nat.pow 13 0)) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false
                    (x - y) _ q17) _ q33 :); (Tropic.Lin.finish q7 q13 false (x - y) false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q7 _ 2 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                    (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q34 0 (@Tropic.checked q7 q13 _ 13 rfl rfl) q24 :) :);
                    have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q24 :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 2 (x - y) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q10 13 rfl rfl)
                    (Classical.byContradiction q36) q24 (Tropic.Mag.twoMark q7 q4) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q11 13 rfl rfl) q38 q37 _
                    (Tropic.Mag.plus _ _ _ _ q26 _ q39) q40 :); (Tropic.Mag.finish _ _ q41 :)
                  exact Classical.byContradiction q42)
  refine ⟨get h.1 ?_ ?_ ?_ ?_,get h.2.1 ?_ ?_ ?_ ?_,
    get h.2.2.1 ?_ ?_ ?_ ?_,get h.2.2.2 ?_ ?_ ?_ ?_⟩ <;> (first
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                             have q4 := Tropic.Step.inv_good q3 (HB.a (Slot.I s)) ((Slot.a s)⁻¹) rfl true false
                                                             have q6 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (HB.a (Slot.I s))
                                                             have q8 := fun (q5 : ¬Tropic.Good q3 true false (Slot.a s)⁻¹) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q3 true true (HB.a (Slot.I s))) q6 (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                               (@Tropic.Step.inv_good q3 _ _ rfl _ _) (@Tropic.Step.sign_cover q3 _ q5))
                                                             have q9 := fun (q1 : ¬0 ≤ Slot.a s) => q1 (Iff.mp q4 (Classical.byContradiction q8))
                                                             exact Classical.byContradiction q9)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := z.toSettings
                                                             let q3 := Scale.v q2.G
                                                             have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                             let q7 := Scale.v q2.h
                                                             let q8 := Tropic.Step.one q6
                                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3 q8) (@Iff.refl _) (And.right (And.right q4))
                                                             let q10 := Scale.v (d z)
                                                             have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                             let q12 := Scale.v q2.r
                                                             have q13 := Tropic.Step.cmp_link q6 q12 q2.bar q8 (@And.left _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                             let q14 := slotCap z
                                                             let q15 := floorWide z
                                                             let q16 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q14) q15) q10) q12
                                                             have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q16)
                                                             have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                                                             have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q20 := Tropic.Op.sub q6 2 q3
                                                             let q21 := Tropic.Op.sub q6 (HB.b (Slot.I s)) q14
                                                             let q22 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                                Tropic.Step.cost q6 q14) fun h => q14)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q20) fun h => q15) (Tropic.fork q6 6 (fun h =>
                                                                                                Tropic.Step.cost q6 q15) (Tropic.fork q6 7 (fun h => q10) fun h => Tropic.Step.cost q6 q10)))) (Tropic.fork q6 12 (Tropic.fork q6 10
                                                               (Tropic.fork q6 9 (fun h => q2.bar) fun h => q7) (Tropic.fork q6 11 (fun h => Tropic.Step.cost q6 q7) fun h => 2)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h =>
                                                               Tropic.Op.sub q6 (HB.a (Slot.I s)) q3) fun h => HB.a (Slot.I s)) (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q6 (HB.b
                                                               (Slot.I s)) (HB.a (Slot.I s)))))) }
                                                             have q23 := Tropic.spot_intro q6 q22 2 (Tropic.Step.cost q6 q14) 23 rfl rfl
                                                             have q24 := Tropic.Mag.marked _ _ _ _ _ q23 (Tropic.Mag.rightMark _ _ _ _ q18)
                                                             have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 23 rfl rfl))) _ q24
                                                             let q26 := Scale.v q2.u
                                                             have q27 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q14 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             let q28 := Tropic.Step.two q6
                                                             have q29 := Tropic.Mag.weak q6 q22 q16 q28 q14 (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q22 3 q14 23 rfl rfl) (Tropic.Step.cost q6 q14) (Tropic.Pack.spot
                                                               (Nat.pow 23 2)) q23 (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q6 q16)
                                                             have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.rscale q6 q22 _ _ (@Tropic.spot_intro q6 q22 12 _ 23 rfl rfl) q8 _
                                                               (@Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q20 _
                                                               (Tropic.spot_intro q6 q22 4 q20 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q22 1 q3 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 12 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                             have q32 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2)))
                                                             have q33 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q32 2
                                                             have q38 := fun (q30 : ¬Tropic.Cmp q6 q28 q3 q20) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 4 q20 23 rfl rfl) q30 :);
                                                               have q35 := (Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.spot (Nat.pow 23 4)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q31) _ q35 :);
                                                               (Tropic.Lin.finish q6 q22 false q3 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q22 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2)))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))))
                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 2) (Tropic.Pack.spot (Nat.pow 23 4)))) q36 0 (@Tropic.checked q6 q22 _ 23 rfl rfl)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q9) :)
                                                             have q39 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 4 q20 23 rfl rfl) (Classical.byContradiction q38)
                                                               (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q16)
                                                             have q41 := Tropic.spot_intro q6 q22 16 (HB.b (Slot.I s)) 23 rfl rfl
                                                             have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 15 q21 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 3 q14 23 rfl rfl) _ _ q41 (Tropic.Op.subRow q6 (HB.b
                                                               (Slot.I s)) q14)
                                                             have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 13 _ 23 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q22 1 q3 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 14 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q3))) _ q42
                                                             have q44 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q22 12 2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                                             have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 4 q20 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 12 2 23 rfl rfl)
                                                               (Tropic.Op.subRow q6 2 q3)
                                                             have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 17 _ 23 rfl rfl) _ _
                                                               (@Tropic.spot_intro q6 q22 14 _ 23 rfl rfl) _ _ q41 (@Tropic.Op.subRow q6 _ _)))
                                                             have q47 := Tropic.Lin.rzPlus _ _ _ q43 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q46)
                                                             have q50 := fun (q48 : ¬Tropic.Good q6 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q48)
                                                             have q51 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) (Classical.byContradiction q50)
                                                             have q52 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q51 2
                                                             have q60 := @Iff.mp _ (Tropic.Good q6 true true q21) (Tropic.Op.leSub q6 (HB.b (Slot.I s)) q14) (@And.left _ _ hs)
                                                             have q61 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q22 15 q21 23 rfl rfl) q60
                                                             have q63 := Tropic.Op.ltNot q6 (HB.a (Slot.I s)) (HB.b (Slot.I s))
                                                             have q65 := fun (q62 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (HB.b (Slot.I s)) (HB.a (Slot.I s)))) => Iff.mp q63 (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ _)
                                                               (@Tropic.Step.sign_cover q6 _ q62))
                                                             have q66 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q6 q22 17 _ 23 rfl rfl) (Classical.byContradiction q65)
                                                             have q67 := Tropic.Lin.plus q6 q22 true q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q61 (Tropic.Pack.spot (Nat.pow 23 17)) q66
                                                             have q72 := fun (q69 : Tropic.Good q6 true false q20) => have q70 := (Tropic.Step.sign_zero _ _ q69 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q3) (@Scale.two_le _)) :);
                                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q9) q70 :)
                                                             have q76 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                             have q80 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q15 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             have q81 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl)
                                                             have q82 := Tropic.spot_intro q6 q22 6 (Tropic.Step.cost q6 q15) 23 rfl rfl
                                                             have q83 := Tropic.Mag.marked _ _ _ _ _ q82 (@Tropic.Mag.rightMark q6 q16 _ q15 (Tropic.Mag.leftMark _ _ _ _ q17))
                                                             have q84 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q15 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q85 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 5 q15 23 rfl rfl) _ _ q82 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q84)
                                                               (Tropic.Mag.twoMark q6 q16)
                                                             have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q81) _ (Tropic.Mag.plus _ _ _ _ q83 _ q85)
                                                             have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 5 q15 23 rfl rfl) q80 q13 _ q86
                                                               (@Tropic.checked q6 q22 _ 23 rfl rfl)
                                                             have q88 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q10 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q89 := Tropic.spot_intro q6 q22 8 (Tropic.Step.cost q6 q10) 23 rfl rfl
                                                             have q90 := Tropic.Mag.marked _ _ _ _ _ q89 (@Tropic.Mag.rightMark q6 q16 _ q10 q17)
                                                             have q91 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q10 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                             have q92 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 7 q10 23 rfl rfl) _ _ q89 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q91)
                                                               (Tropic.Mag.twoMark q6 q16)
                                                             have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q81) _ (Tropic.Mag.plus _ _ _ _ q90 _ q92)
                                                             have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 7 q10 23 rfl rfl) q88 q13 _ q93
                                                               (@Tropic.checked q6 q22 _ 23 rfl rfl)
                                                             have q97 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q22 11 _ 23 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q18)
                                                             have q98 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q7 q8) (@Iff.refl _) (@And.left _ _ (And.right q4))
                                                             have q99 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 10 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 11 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q7)
                                                               (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q6 q16)
                                                             have q100 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q81) _ (Tropic.Mag.plus _ _ _ _ q97 _ q99)
                                                             have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 10 q7 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                               (And.right q4))) q13 _ q100 (@Tropic.checked q6 q22 _ 23 rfl rfl)
                                                             have q103 := fun (q1 : ¬Slot.a s ≤ q3) => have q55 := (fun (q53 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (HB.a (Slot.I s)) q3)) => q1 (@Iff.mpr _ _
                                                               (@Tropic.Op.leSub q6 _ q3) (@Tropic.Step.sign_cover q6 _ q53)) :); have q56 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q6 q22 13 _ 23 rfl rfl)
                                                               (Classical.byContradiction q55) :); have q57 := (Tropic.Lin.plus _ _ _ _ _ q52 (Tropic.Pack.spot (Nat.pow 23 13)) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ _
                                                               (Tropic.Lin.ofZero _ _ true q20 _ q47) _ q57 :); have q74 := (fun (q40 : ¬Tropic.Promo q6 true q20 q14) => have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                               (Tropic.spot_intro q6 q22 3 q14 23 rfl rfl) q40 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q59 _ q67 :);
                                                               (Tropic.Lin.finish q6 q22 true q20 false (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q6 q22 4 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 23 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 23 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                               (Nat.pow 23 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 14)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2) (Tropic.Pack.spot (Nat.pow 23 13))))
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.spot
                                                               (Nat.pow 23 17))))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q68) 0 (@Tropic.checked q6 q22 _ 23 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _
                                                               (Classical.byContradiction q74) :); have q77 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 4 q20 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q22 3 q14 23 rfl rfl) q75 q76 (Tropic.Mag.twoMark q6 q16) :); have q78 := (Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.plus _ _ _ _ q39 _ q77) :);
                                                               have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 23 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q25 _ q78)
                                                               (@Tropic.checked q6 q22 _ 23 rfl rfl) :); have q95 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q79 q87) q94 :); have q96 := (Tropic.Mag.joinOut _ _ _ _ q95
                                                               (@Tropic.Mag.forceOut q6 q22 q16 q10 q8 _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 9 _ 23 rfl rfl) q11 q13 _
                                                               (@Tropic.Mag.weak q6 q22 q16 q12 _ _ (@Tropic.spot_intro q6 q22 9 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) (@And.left _ _ q4)
                                                               (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q6 q16 _ q12 (Tropic.Mag.rootMark q6 q16))) (@Tropic.checked q6 q22 _ 23 rfl rfl)) :);
                                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q101) :)
                                                             exact Classical.byContradiction q103)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                             have q4 := Tropic.Step.inv_good q3 (HB.a (Slot.I t)) ((Slot.a t)⁻¹) rfl true false
                                                             have q6 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (HB.a (Slot.I t))
                                                             have q8 := fun (q5 : ¬Tropic.Good q3 true false (Slot.a t)⁻¹) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q3 true true (HB.a (Slot.I t))) q6 (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                               (@Tropic.Step.inv_good q3 _ _ rfl _ _) (@Tropic.Step.sign_cover q3 _ q5))
                                                             have q9 := fun (q1 : ¬0 ≤ Slot.a t) => q1 (Iff.mp q4 (Classical.byContradiction q8))
                                                             exact Classical.byContradiction q9)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := z.toSettings
                                                             let q3 := Scale.v q2.G
                                                             have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                             let q7 := Scale.v q2.h
                                                             let q8 := Tropic.Step.one q6
                                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3 q8) (@Iff.refl _) (And.right (And.right q4))
                                                             let q10 := Scale.v (d z)
                                                             have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                             let q12 := Scale.v q2.r
                                                             have q13 := Tropic.Step.cmp_link q6 q12 q2.bar q8 (@And.left _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                             let q14 := slotCap z
                                                             let q15 := floorWide z
                                                             let q16 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q14) q15) q10) q12
                                                             have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q16)
                                                             have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                                                             have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q20 := Tropic.Op.sub q6 2 q3
                                                             let q21 := Tropic.Op.sub q6 (HB.b (Slot.I t)) q14
                                                             let q22 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                                Tropic.Step.cost q6 q14) fun h => q14)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q20) fun h => q15) (Tropic.fork q6 6 (fun h =>
                                                                                                Tropic.Step.cost q6 q15) (Tropic.fork q6 7 (fun h => q10) fun h => Tropic.Step.cost q6 q10)))) (Tropic.fork q6 12 (Tropic.fork q6 10
                                                               (Tropic.fork q6 9 (fun h => q2.bar) fun h => q7) (Tropic.fork q6 11 (fun h => Tropic.Step.cost q6 q7) fun h => 2)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h =>
                                                               Tropic.Op.sub q6 (HB.a (Slot.I t)) q3) fun h => HB.a (Slot.I t)) (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => HB.b (Slot.I t)) fun h => Tropic.Op.sub q6 (HB.b
                                                               (Slot.I t)) (HB.a (Slot.I t)))))) }
                                                             have q23 := Tropic.spot_intro q6 q22 2 (Tropic.Step.cost q6 q14) 23 rfl rfl
                                                             have q24 := Tropic.Mag.marked _ _ _ _ _ q23 (Tropic.Mag.rightMark _ _ _ _ q18)
                                                             have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 23 rfl rfl))) _ q24
                                                             let q26 := Scale.v q2.u
                                                             have q27 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q14 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             let q28 := Tropic.Step.two q6
                                                             have q29 := Tropic.Mag.weak q6 q22 q16 q28 q14 (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q22 3 q14 23 rfl rfl) (Tropic.Step.cost q6 q14) (Tropic.Pack.spot
                                                               (Nat.pow 23 2)) q23 (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q6 q16)
                                                             have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.rscale q6 q22 _ _ (@Tropic.spot_intro q6 q22 12 _ 23 rfl rfl) q8 _
                                                               (@Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q20 _
                                                               (Tropic.spot_intro q6 q22 4 q20 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q22 1 q3 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 12 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                             have q32 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2)))
                                                             have q33 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q32 2
                                                             have q38 := fun (q30 : ¬Tropic.Cmp q6 q28 q3 q20) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 4 q20 23 rfl rfl) q30 :);
                                                               have q35 := (Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.spot (Nat.pow 23 4)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q31) _ q35 :);
                                                               (Tropic.Lin.finish q6 q22 false q3 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q22 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2)))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))))
                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 2) (Tropic.Pack.spot (Nat.pow 23 4)))) q36 0 (@Tropic.checked q6 q22 _ 23 rfl rfl)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q9) :)
                                                             have q39 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 4 q20 23 rfl rfl) (Classical.byContradiction q38)
                                                               (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q16)
                                                             have q41 := Tropic.spot_intro q6 q22 16 (HB.b (Slot.I t)) 23 rfl rfl
                                                             have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 15 q21 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 3 q14 23 rfl rfl) _ _ q41 (Tropic.Op.subRow q6 (HB.b
                                                               (Slot.I t)) q14)
                                                             have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 13 _ 23 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q22 1 q3 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 14 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q3))) _ q42
                                                             have q44 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q22 12 2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                                             have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 4 q20 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 12 2 23 rfl rfl)
                                                               (Tropic.Op.subRow q6 2 q3)
                                                             have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 17 _ 23 rfl rfl) _ _
                                                               (@Tropic.spot_intro q6 q22 14 _ 23 rfl rfl) _ _ q41 (@Tropic.Op.subRow q6 _ _)))
                                                             have q47 := Tropic.Lin.rzPlus _ _ _ q43 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q46)
                                                             have q50 := fun (q48 : ¬Tropic.Good q6 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q48)
                                                             have q51 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) (Classical.byContradiction q50)
                                                             have q52 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q51 2
                                                             have q60 := @Iff.mp _ (Tropic.Good q6 true true q21) (Tropic.Op.leSub q6 (HB.b (Slot.I t)) q14) (@And.left _ _ ht)
                                                             have q61 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q22 15 q21 23 rfl rfl) q60
                                                             have q63 := Tropic.Op.ltNot q6 (HB.a (Slot.I t)) (HB.b (Slot.I t))
                                                             have q65 := fun (q62 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (HB.b (Slot.I t)) (HB.a (Slot.I t)))) => Iff.mp q63 (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ _)
                                                               (@Tropic.Step.sign_cover q6 _ q62))
                                                             have q66 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q6 q22 17 _ 23 rfl rfl) (Classical.byContradiction q65)
                                                             have q67 := Tropic.Lin.plus q6 q22 true q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q61 (Tropic.Pack.spot (Nat.pow 23 17)) q66
                                                             have q72 := fun (q69 : Tropic.Good q6 true false q20) => have q70 := (Tropic.Step.sign_zero _ _ q69 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q3) (@Scale.two_le _)) :);
                                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q9) q70 :)
                                                             have q76 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                             have q80 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q15 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             have q81 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl)
                                                             have q82 := Tropic.spot_intro q6 q22 6 (Tropic.Step.cost q6 q15) 23 rfl rfl
                                                             have q83 := Tropic.Mag.marked _ _ _ _ _ q82 (@Tropic.Mag.rightMark q6 q16 _ q15 (Tropic.Mag.leftMark _ _ _ _ q17))
                                                             have q84 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q15 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q85 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 5 q15 23 rfl rfl) _ _ q82 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q84)
                                                               (Tropic.Mag.twoMark q6 q16)
                                                             have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q81) _ (Tropic.Mag.plus _ _ _ _ q83 _ q85)
                                                             have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 5 q15 23 rfl rfl) q80 q13 _ q86
                                                               (@Tropic.checked q6 q22 _ 23 rfl rfl)
                                                             have q88 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q10 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q89 := Tropic.spot_intro q6 q22 8 (Tropic.Step.cost q6 q10) 23 rfl rfl
                                                             have q90 := Tropic.Mag.marked _ _ _ _ _ q89 (@Tropic.Mag.rightMark q6 q16 _ q10 q17)
                                                             have q91 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q10 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                             have q92 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 7 q10 23 rfl rfl) _ _ q89 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q91)
                                                               (Tropic.Mag.twoMark q6 q16)
                                                             have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q81) _ (Tropic.Mag.plus _ _ _ _ q90 _ q92)
                                                             have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 7 q10 23 rfl rfl) q88 q13 _ q93
                                                               (@Tropic.checked q6 q22 _ 23 rfl rfl)
                                                             have q97 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q22 11 _ 23 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q18)
                                                             have q98 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q7 q8) (@Iff.refl _) (@And.left _ _ (And.right q4))
                                                             have q99 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 10 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 11 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q7)
                                                               (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q6 q16)
                                                             have q100 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q81) _ (Tropic.Mag.plus _ _ _ _ q97 _ q99)
                                                             have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q22 10 q7 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                               (And.right q4))) q13 _ q100 (@Tropic.checked q6 q22 _ 23 rfl rfl)
                                                             have q103 := fun (q1 : ¬Slot.a t ≤ q3) => have q55 := (fun (q53 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (HB.a (Slot.I t)) q3)) => q1 (@Iff.mpr _ _
                                                               (@Tropic.Op.leSub q6 _ q3) (@Tropic.Step.sign_cover q6 _ q53)) :); have q56 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q6 q22 13 _ 23 rfl rfl)
                                                               (Classical.byContradiction q55) :); have q57 := (Tropic.Lin.plus _ _ _ _ _ q52 (Tropic.Pack.spot (Nat.pow 23 13)) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ _
                                                               (Tropic.Lin.ofZero _ _ true q20 _ q47) _ q57 :); have q74 := (fun (q40 : ¬Tropic.Promo q6 true q20 q14) => have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                               (Tropic.spot_intro q6 q22 3 q14 23 rfl rfl) q40 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q59 _ q67 :);
                                                               (Tropic.Lin.finish q6 q22 true q20 false (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q6 q22 4 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 23 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 23 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                               (Nat.pow 23 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 14)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2) (Tropic.Pack.spot (Nat.pow 23 13))))
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.spot
                                                               (Nat.pow 23 17))))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q68) 0 (@Tropic.checked q6 q22 _ 23 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _
                                                               (Classical.byContradiction q74) :); have q77 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 4 q20 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q22 3 q14 23 rfl rfl) q75 q76 (Tropic.Mag.twoMark q6 q16) :); have q78 := (Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.plus _ _ _ _ q39 _ q77) :);
                                                               have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 23 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q25 _ q78)
                                                               (@Tropic.checked q6 q22 _ 23 rfl rfl) :); have q95 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q79 q87) q94 :); have q96 := (Tropic.Mag.joinOut _ _ _ _ q95
                                                               (@Tropic.Mag.forceOut q6 q22 q16 q10 q8 _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 9 _ 23 rfl rfl) q11 q13 _
                                                               (@Tropic.Mag.weak q6 q22 q16 q12 _ _ (@Tropic.spot_intro q6 q22 9 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q22 0 q8 23 rfl rfl) (@And.left _ _ q4)
                                                               (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q6 q16 _ q12 (Tropic.Mag.rootMark q6 q16))) (@Tropic.checked q6 q22 _ 23 rfl rfl)) :);
                                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q101) :)
                                                             exact Classical.byContradiction q103)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                             have q4 := Tropic.Op.subRow q3 (HB.b (Slot.I s)) (HB.a (Slot.I s))
                                                             have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HB.b (Slot.I s)) (HB.a (Slot.I s))) (Tropic.fork q3 1 (fun h => HB.a (Slot.I s))
                                                               fun h => HB.b (Slot.I s)) }) 0 (Tropic.Op.sub q3 (HB.b (Slot.I s)) (HB.a (Slot.I s))) 7 rfl rfl
                                                             have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HB.b (Slot.I s)) (HB.a (Slot.I s))) (Tropic.fork q3 1 (fun h => HB.a (Slot.I s))
                                                               fun h => HB.b (Slot.I s)) }) 1 (HB.a (Slot.I s)) 7 rfl rfl
                                                             have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HB.b (Slot.I s)) (HB.a (Slot.I s))) (Tropic.fork q3 1 (fun h => HB.a (Slot.I s))
                                                               fun h => HB.b (Slot.I s)) }) 2 (HB.b (Slot.I s)) 7 rfl rfl
                                                             have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q4)
                                                             have q9 := Tropic.Lin.ofZero _ _ true (HB.b (Slot.I s)) _ q8
                                                             have q10 := Tropic.Step.inv_good q3 (HB.a (Slot.I s)) ((Slot.a s)⁻¹) rfl true false
                                                             have q12 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (HB.a (Slot.I s))
                                                             have q14 := fun (q11 : ¬Tropic.Good q3 true false (Slot.a s)⁻¹) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q3 true true (HB.a (Slot.I s))) q12 (HB.a_pos (Slot.I s))
                                                               (@Iff.mp _ _ (@Tropic.Step.inv_good q3 _ _ rfl _ _) (@Tropic.Step.sign_cover q3 _ q11))
                                                             have q15 := Tropic.Lin.ofGood _ _ _ (HB.b (Slot.I s)) _ _ _ q6 (Iff.mp q10 (Classical.byContradiction q14))
                                                             have q17 := Tropic.Op.ltNot q3 (HB.a (Slot.I s)) (HB.b (Slot.I s))
                                                             have q19 := fun (q16 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (HB.b (Slot.I s)) (HB.a (Slot.I s)))) => Iff.mp q17 (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _)
                                                               (@Tropic.Step.sign_cover q3 _ q16))
                                                             have q20 := Tropic.Lin.ofGood _ _ _ (HB.b (Slot.I s)) _ _ _ q5 (Classical.byContradiction q19)
                                                             have q21 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) q15 (Tropic.Pack.spot (Nat.pow 7 0)) q20
                                                             have q23 := fun (q1 : ¬0 ≤ Slot.b s) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q9 _ q21) 0
                                                               (@Tropic.checked q3 _ _ 7 rfl rfl) q1
                                                             exact Classical.byContradiction q23)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := z.toSettings
                                                             let q3 := Scale.v q2.G
                                                             have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                             let q7 := Scale.v q2.h
                                                             let q8 := Tropic.Step.one q6
                                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3 q8) (@Iff.refl _) (And.right (And.right q4))
                                                             let q10 := Scale.v (d z)
                                                             have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                             let q12 := Scale.v q2.r
                                                             have q13 := Tropic.Step.cmp_link q6 q12 q2.bar q8 (@And.left _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                             let q14 := slotCap z
                                                             let q15 := floorWide z
                                                             let q16 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q14) q15) q10) q12
                                                             have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q16)
                                                             have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                                                             have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q20 := Tropic.Op.sub q6 2 q3
                                                             let q21 := Tropic.Op.sub q6 (HB.b (Slot.I s)) q14
                                                             let q22 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                                Tropic.Step.cost q6 q14) fun h => q14)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q20) fun h => q15) (Tropic.fork q6 6 (fun h =>
                                                                                                Tropic.Step.cost q6 q15) fun h => q10))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q10) fun h =>
                                                               q2.bar) (Tropic.fork q6 10 (fun h => q7) fun h => Tropic.Step.cost q6 q7)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => 2) fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q3)
                                                               (Tropic.fork q6 14 (fun h => HB.b (Slot.I s)) fun h => q21))) }
                                                             have q23 := Tropic.spot_intro q6 q22 2 (Tropic.Step.cost q6 q14) 19 rfl rfl
                                                             have q24 := Tropic.Mag.marked _ _ _ _ _ q23 (Tropic.Mag.rightMark _ _ _ _ q18)
                                                             have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 19 rfl rfl))) _ q24
                                                             let q26 := Scale.v q2.u
                                                             have q27 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q14 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             let q28 := Tropic.Step.two q6
                                                             have q29 := Tropic.Mag.weak q6 q22 q16 q28 q14 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q6 q22 3 q14 19 rfl rfl) (Tropic.Step.cost q6 q14) (Tropic.Pack.spot
                                                               (Nat.pow 19 2)) q23 (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q6 q16)
                                                             have q31 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzPlus q6 q22 _ (@Tropic.Lin.rscale q6 q22 _ _ (@Tropic.spot_intro q6 q22 12 _ 19 rfl rfl) q8 _
                                                               (@Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q22 q20 _ (Tropic.spot_intro q6 q22 4 q20 19 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q22 1 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 12 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                             have q32 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2)))
                                                             have q33 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q32 2
                                                             have q37 := fun (q30 : ¬Tropic.Cmp q6 q28 q3 q20) => have q34 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q22 4 q20 19 rfl rfl) q30 :);
                                                               have q35 := (Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q34 :);
                                                               (Tropic.Lin.finish q6 q22 false q3 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q6 q22 1 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                  (Tropic.Pack.spot (Nat.pow 19 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0 (@Tropic.checked q6 q22 _ 19 rfl rfl)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q9) :)
                                                             have q38 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 4 q20 19 rfl rfl) (Classical.byContradiction q37)
                                                               (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q16)
                                                             have q40 := Tropic.spot_intro q6 q22 14 (HB.b (Slot.I s)) 19 rfl rfl
                                                             have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 15 q21 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 3 q14 19 rfl rfl) _ _ q40 (Tropic.Op.subRow q6 (HB.b
                                                               (Slot.I s)) q14)
                                                             have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 13 _ 19 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q22 1 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 14 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ q3))) _ q41
                                                             have q43 := Tropic.Lin.rzPlus _ _ _ q42 _ (@Tropic.Lin.rzPlus q6 q22 _ (@Tropic.Lin.rscale q6 q22 _ _ (@Tropic.spot_intro q6 q22 12 _ 19 rfl rfl) q8 _
                                                               (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q22 q20 _ (Tropic.spot_intro q6 q22 4 q20 19 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q22 1 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 12 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                             have q46 := fun (q44 : ¬Tropic.Good q6 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q44)
                                                             have q47 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) (Classical.byContradiction q46)
                                                             have q48 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q47 2
                                                             have q49 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q43) _ q48
                                                             have q55 := @Iff.mp _ (Tropic.Good q6 true true q21) (Tropic.Op.leSub q6 (HB.b (Slot.I s)) q14) (@And.left _ _ hs)
                                                             have q56 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q22 15 q21 19 rfl rfl) q55
                                                             have q62 := fun (q59 : Tropic.Good q6 true false q20) => have q60 := (Tropic.Step.sign_zero _ _ q59 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q3) (@Scale.two_le _)) :);
                                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q9) q60 :)
                                                             have q66 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                             have q70 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q15 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             have q71 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl)
                                                             have q72 := Tropic.spot_intro q6 q22 6 (Tropic.Step.cost q6 q15) 19 rfl rfl
                                                             have q73 := Tropic.Mag.marked _ _ _ _ _ q72 (@Tropic.Mag.rightMark q6 q16 _ q15 (Tropic.Mag.leftMark _ _ _ _ q17))
                                                             have q74 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q15 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q75 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 5 q15 19 rfl rfl) _ _ q72 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q74)
                                                               (Tropic.Mag.twoMark q6 q16)
                                                             have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q71) _ (Tropic.Mag.plus _ _ _ _ q73 _ q75)
                                                             have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 5 q15 19 rfl rfl) q70 q13 _ q76
                                                               (@Tropic.checked q6 q22 _ 19 rfl rfl)
                                                             have q78 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q10 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q79 := Tropic.spot_intro q6 q22 8 (Tropic.Step.cost q6 q10) 19 rfl rfl
                                                             have q80 := Tropic.Mag.marked _ _ _ _ _ q79 (@Tropic.Mag.rightMark q6 q16 _ q10 q17)
                                                             have q81 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q10 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                             have q82 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 7 q10 19 rfl rfl) _ _ q79 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q81)
                                                               (Tropic.Mag.twoMark q6 q16)
                                                             have q83 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q71) _ (Tropic.Mag.plus _ _ _ _ q80 _ q82)
                                                             have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 7 q10 19 rfl rfl) q78 q13 _ q83
                                                               (@Tropic.checked q6 q22 _ 19 rfl rfl)
                                                             have q87 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q22 11 _ 19 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q18)
                                                             have q88 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q7 q8) (@Iff.refl _) (@And.left _ _ (And.right q4))
                                                             have q89 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 10 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 11 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 q7)
                                                               (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.twoMark q6 q16)
                                                             have q90 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q71) _ (Tropic.Mag.plus _ _ _ _ q87 _ q89)
                                                             have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 10 q7 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                               (And.right q4))) q13 _ q90 (@Tropic.checked q6 q22 _ 19 rfl rfl)
                                                             have q93 := fun (q1 : ¬Slot.b s ≤ q3) => have q52 := (fun (q50 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (HB.b (Slot.I s)) q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3)
                                                               (@Tropic.Step.sign_cover q6 _ q50)) :); have q53 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q6 q22 13 _ 19 rfl rfl) (Classical.byContradiction q52) :);
                                                               have q64 := (fun (q39 : ¬Tropic.Promo q6 true q20 q14) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 3 q14 19 rfl rfl) q39 :);
                                                               have q57 := (Tropic.Lin.plus q6 q22 true q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) q56 :);
                                                               have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 13)) q53 _ q57 :); (Tropic.Lin.finish q6 q22 true q20 false (Tropic.Pack.spot (Nat.pow 19 4))
                                                               (Tropic.spot_intro q6 q22 4 q20 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                                               (Nat.pow 19 0)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 19 15)))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q58) 0 (@Tropic.checked q6 q22 _ 19 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _
                                                               (Classical.byContradiction q64) :); have q67 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 4 q20 19 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q22 3 q14 19 rfl rfl) q65 q66 (Tropic.Mag.twoMark q6 q16) :); have q68 := (Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.plus _ _ _ _ q38 _ q67) :);
                                                               have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 19 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q25 _ q68)
                                                               (@Tropic.checked q6 q22 _ 19 rfl rfl) :); have q85 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q77) q84 :); have q86 := (Tropic.Mag.joinOut _ _ _ _ q85
                                                               (@Tropic.Mag.forceOut q6 q22 q16 q10 q8 _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 9 _ 19 rfl rfl) q11 q13 _
                                                               (@Tropic.Mag.weak q6 q22 q16 q12 _ _ (@Tropic.spot_intro q6 q22 9 _ 19 rfl rfl) q8 _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) (@And.left _ _ q4)
                                                               (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q6 q16 _ q12 (Tropic.Mag.rootMark q6 q16))) (@Tropic.checked q6 q22 _ 19 rfl rfl)) :);
                                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q86 q91) :)
                                                             exact Classical.byContradiction q93)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                             have q4 := Tropic.Op.subRow q3 (HB.b (Slot.I t)) (HB.a (Slot.I t))
                                                             have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HB.b (Slot.I t)) (HB.a (Slot.I t))) (Tropic.fork q3 1 (fun h => HB.a (Slot.I t))
                                                               fun h => HB.b (Slot.I t)) }) 0 (Tropic.Op.sub q3 (HB.b (Slot.I t)) (HB.a (Slot.I t))) 7 rfl rfl
                                                             have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HB.b (Slot.I t)) (HB.a (Slot.I t))) (Tropic.fork q3 1 (fun h => HB.a (Slot.I t))
                                                               fun h => HB.b (Slot.I t)) }) 1 (HB.a (Slot.I t)) 7 rfl rfl
                                                             have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HB.b (Slot.I t)) (HB.a (Slot.I t))) (Tropic.fork q3 1 (fun h => HB.a (Slot.I t))
                                                               fun h => HB.b (Slot.I t)) }) 2 (HB.b (Slot.I t)) 7 rfl rfl
                                                             have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q4)
                                                             have q9 := Tropic.Lin.ofZero _ _ true (HB.b (Slot.I t)) _ q8
                                                             have q10 := Tropic.Step.inv_good q3 (HB.a (Slot.I t)) ((Slot.a t)⁻¹) rfl true false
                                                             have q12 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (HB.a (Slot.I t))
                                                             have q14 := fun (q11 : ¬Tropic.Good q3 true false (Slot.a t)⁻¹) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q3 true true (HB.a (Slot.I t))) q12 (HB.a_pos (Slot.I t))
                                                               (@Iff.mp _ _ (@Tropic.Step.inv_good q3 _ _ rfl _ _) (@Tropic.Step.sign_cover q3 _ q11))
                                                             have q15 := Tropic.Lin.ofGood _ _ _ (HB.b (Slot.I t)) _ _ _ q6 (Iff.mp q10 (Classical.byContradiction q14))
                                                             have q17 := Tropic.Op.ltNot q3 (HB.a (Slot.I t)) (HB.b (Slot.I t))
                                                             have q19 := fun (q16 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (HB.b (Slot.I t)) (HB.a (Slot.I t)))) => Iff.mp q17 (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _)
                                                               (@Tropic.Step.sign_cover q3 _ q16))
                                                             have q20 := Tropic.Lin.ofGood _ _ _ (HB.b (Slot.I t)) _ _ _ q5 (Classical.byContradiction q19)
                                                             have q21 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) q15 (Tropic.Pack.spot (Nat.pow 7 0)) q20
                                                             have q23 := fun (q1 : ¬0 ≤ Slot.b t) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q9 _ q21) 0
                                                               (@Tropic.checked q3 _ _ 7 rfl rfl) q1
                                                             exact Classical.byContradiction q23)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := z.toSettings
                                                             let q3 := Scale.v q2.G
                                                             have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                             let q7 := Scale.v q2.h
                                                             let q8 := Tropic.Step.one q6
                                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3 q8) (@Iff.refl _) (And.right (And.right q4))
                                                             let q10 := Scale.v (d z)
                                                             have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                             let q12 := Scale.v q2.r
                                                             have q13 := Tropic.Step.cmp_link q6 q12 q2.bar q8 (@And.left _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                             let q14 := slotCap z
                                                             let q15 := floorWide z
                                                             let q16 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q14) q15) q10) q12
                                                             have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q16)
                                                             have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                                                             have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q20 := Tropic.Op.sub q6 2 q3
                                                             let q21 := Tropic.Op.sub q6 (HB.b (Slot.I t)) q14
                                                             let q22 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                                Tropic.Step.cost q6 q14) fun h => q14)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q20) fun h => q15) (Tropic.fork q6 6 (fun h =>
                                                                                                Tropic.Step.cost q6 q15) fun h => q10))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q10) fun h =>
                                                               q2.bar) (Tropic.fork q6 10 (fun h => q7) fun h => Tropic.Step.cost q6 q7)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => 2) fun h => Tropic.Op.sub q6 (HB.b (Slot.I t)) q3)
                                                               (Tropic.fork q6 14 (fun h => HB.b (Slot.I t)) fun h => q21))) }
                                                             have q23 := Tropic.spot_intro q6 q22 2 (Tropic.Step.cost q6 q14) 19 rfl rfl
                                                             have q24 := Tropic.Mag.marked _ _ _ _ _ q23 (Tropic.Mag.rightMark _ _ _ _ q18)
                                                             have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 19 rfl rfl))) _ q24
                                                             let q26 := Scale.v q2.u
                                                             have q27 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q14 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             let q28 := Tropic.Step.two q6
                                                             have q29 := Tropic.Mag.weak q6 q22 q16 q28 q14 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q6 q22 3 q14 19 rfl rfl) (Tropic.Step.cost q6 q14) (Tropic.Pack.spot
                                                               (Nat.pow 19 2)) q23 (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q6 q16)
                                                             have q31 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzPlus q6 q22 _ (@Tropic.Lin.rscale q6 q22 _ _ (@Tropic.spot_intro q6 q22 12 _ 19 rfl rfl) q8 _
                                                               (@Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q22 q20 _ (Tropic.spot_intro q6 q22 4 q20 19 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q22 1 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 12 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                             have q32 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2)))
                                                             have q33 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q32 2
                                                             have q37 := fun (q30 : ¬Tropic.Cmp q6 q28 q3 q20) => have q34 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q22 4 q20 19 rfl rfl) q30 :);
                                                               have q35 := (Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q34 :);
                                                               (Tropic.Lin.finish q6 q22 false q3 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q6 q22 1 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                  (Tropic.Pack.spot (Nat.pow 19 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0 (@Tropic.checked q6 q22 _ 19 rfl rfl)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q9) :)
                                                             have q38 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 4 q20 19 rfl rfl) (Classical.byContradiction q37)
                                                               (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q16)
                                                             have q40 := Tropic.spot_intro q6 q22 14 (HB.b (Slot.I t)) 19 rfl rfl
                                                             have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 15 q21 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 3 q14 19 rfl rfl) _ _ q40 (Tropic.Op.subRow q6 (HB.b
                                                               (Slot.I t)) q14)
                                                             have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 13 _ 19 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q22 1 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 14 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ q3))) _ q41
                                                             have q43 := Tropic.Lin.rzPlus _ _ _ q42 _ (@Tropic.Lin.rzPlus q6 q22 _ (@Tropic.Lin.rscale q6 q22 _ _ (@Tropic.spot_intro q6 q22 12 _ 19 rfl rfl) q8 _
                                                               (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q22 q20 _ (Tropic.spot_intro q6 q22 4 q20 19 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q22 1 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 12 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                             have q46 := fun (q44 : ¬Tropic.Good q6 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q44)
                                                             have q47 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) (Classical.byContradiction q46)
                                                             have q48 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q47 2
                                                             have q49 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q43) _ q48
                                                             have q55 := @Iff.mp _ (Tropic.Good q6 true true q21) (Tropic.Op.leSub q6 (HB.b (Slot.I t)) q14) (@And.left _ _ ht)
                                                             have q56 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q22 15 q21 19 rfl rfl) q55
                                                             have q62 := fun (q59 : Tropic.Good q6 true false q20) => have q60 := (Tropic.Step.sign_zero _ _ q59 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q3) (@Scale.two_le _)) :);
                                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q9) q60 :)
                                                             have q66 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                             have q70 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q15 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             have q71 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl)
                                                             have q72 := Tropic.spot_intro q6 q22 6 (Tropic.Step.cost q6 q15) 19 rfl rfl
                                                             have q73 := Tropic.Mag.marked _ _ _ _ _ q72 (@Tropic.Mag.rightMark q6 q16 _ q15 (Tropic.Mag.leftMark _ _ _ _ q17))
                                                             have q74 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q15 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q75 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 5 q15 19 rfl rfl) _ _ q72 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q74)
                                                               (Tropic.Mag.twoMark q6 q16)
                                                             have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q71) _ (Tropic.Mag.plus _ _ _ _ q73 _ q75)
                                                             have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 5 q15 19 rfl rfl) q70 q13 _ q76
                                                               (@Tropic.checked q6 q22 _ 19 rfl rfl)
                                                             have q78 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q10 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q79 := Tropic.spot_intro q6 q22 8 (Tropic.Step.cost q6 q10) 19 rfl rfl
                                                             have q80 := Tropic.Mag.marked _ _ _ _ _ q79 (@Tropic.Mag.rightMark q6 q16 _ q10 q17)
                                                             have q81 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q10 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                             have q82 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 7 q10 19 rfl rfl) _ _ q79 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q81)
                                                               (Tropic.Mag.twoMark q6 q16)
                                                             have q83 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q71) _ (Tropic.Mag.plus _ _ _ _ q80 _ q82)
                                                             have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 7 q10 19 rfl rfl) q78 q13 _ q83
                                                               (@Tropic.checked q6 q22 _ 19 rfl rfl)
                                                             have q87 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q22 11 _ 19 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q18)
                                                             have q88 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q7 q8) (@Iff.refl _) (@And.left _ _ (And.right q4))
                                                             have q89 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 10 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 11 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 q7)
                                                               (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.twoMark q6 q16)
                                                             have q90 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q71) _ (Tropic.Mag.plus _ _ _ _ q87 _ q89)
                                                             have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 10 q7 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                               (And.right q4))) q13 _ q90 (@Tropic.checked q6 q22 _ 19 rfl rfl)
                                                             have q93 := fun (q1 : ¬Slot.b t ≤ q3) => have q52 := (fun (q50 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (HB.b (Slot.I t)) q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3)
                                                               (@Tropic.Step.sign_cover q6 _ q50)) :); have q53 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q6 q22 13 _ 19 rfl rfl) (Classical.byContradiction q52) :);
                                                               have q64 := (fun (q39 : ¬Tropic.Promo q6 true q20 q14) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 3 q14 19 rfl rfl) q39 :);
                                                               have q57 := (Tropic.Lin.plus q6 q22 true q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) q56 :);
                                                               have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 13)) q53 _ q57 :); (Tropic.Lin.finish q6 q22 true q20 false (Tropic.Pack.spot (Nat.pow 19 4))
                                                               (Tropic.spot_intro q6 q22 4 q20 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                                               (Nat.pow 19 0)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 19 15)))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q58) 0 (@Tropic.checked q6 q22 _ 19 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _
                                                               (Classical.byContradiction q64) :); have q67 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q22 4 q20 19 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q22 3 q14 19 rfl rfl) q65 q66 (Tropic.Mag.twoMark q6 q16) :); have q68 := (Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.plus _ _ _ _ q38 _ q67) :);
                                                               have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 19 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q25 _ q68)
                                                               (@Tropic.checked q6 q22 _ 19 rfl rfl) :); have q85 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q77) q84 :); have q86 := (Tropic.Mag.joinOut _ _ _ _ q85
                                                               (@Tropic.Mag.forceOut q6 q22 q16 q10 q8 _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 9 _ 19 rfl rfl) q11 q13 _
                                                               (@Tropic.Mag.weak q6 q22 q16 q12 _ _ (@Tropic.spot_intro q6 q22 9 _ 19 rfl rfl) q8 _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) (@And.left _ _ q4)
                                                               (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q6 q16 _ q12 (Tropic.Mag.rootMark q6 q16))) (@Tropic.checked q6 q22 _ 19 rfl rfl)) :);
                                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q86 q91) :)
                                                             exact Classical.byContradiction q93)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                             let q5 := Tropic.Step.zero q4
                                                             have q7 := fun (q2 : ¬Tropic.Good q4 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q5 (Slot.t s)) (Slot.t_pos s)
                                                               (Tropic.Step.sign_cover _ _ q2)
                                                             have q10 := fun (q8 : ¬Tropic.Good q4 true false (HB.ell (Slot.I s))) => @Iff.mp (0 < HB.ell (Slot.I s)) (¬Tropic.Good q4 true true (HB.ell (Slot.I s))) (Tropic.Op.ltNot q4 q5
                                                               (HB.ell (Slot.I s))) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q8)
                                                             have q11 := Tropic.Step.prod_sign q4 (Slot.t s) (HB.ell (Slot.I s)) (Slot.t s * Slot.ell s) rfl false false (Classical.byContradiction q7) (Classical.byContradiction q10)
                                                             exact Classical.byContradiction (fun (q1 : ¬0 ≤ Slot.mu s) => q1 q11))
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := z.toSettings
                                                             let q3 := Scale.v q2.G
                                                             have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                             let q7 := Scale.v q2.h
                                                             let q8 := Tropic.Step.one q6
                                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3 q8) (@Iff.refl _) (And.right (And.right q4))
                                                             let q10 := Scale.v (d z)
                                                             have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                             let q12 := Scale.v q2.r
                                                             have q13 := Tropic.Step.cmp_link q6 q12 q2.bar q8 (@And.left _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                             let q15 := Tropic.Step.zero q6
                                                             have q17 := fun (q14 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q15 (Slot.t s)) (Slot.t_pos s)
                                                               (Tropic.Step.of_zero q6 (Slot.t s) true q14)
                                                             let q19 := HB.ell (Slot.I s)
                                                             have q21 := fun (q18 : Tropic.Good q6 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I s))
                                                               (Tropic.Step.of_zero q6 q19 true q18)
                                                             let q22 := Slot.t s * Slot.ell s
                                                             have q23 := Tropic.Step.prod_nz q6 (Slot.t s) q19 q22 rfl q17 q21
                                                             let q24 := slotCap z
                                                             let q25 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                                             have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q27 := Tropic.Op.sub q6 2 q3
                                                             let q28 := floorWide z
                                                             let q29 := Tropic.Op.sub q6 q8 q19
                                                             let q30 := Tropic.Op.sub q6 (Scale.v ⊥) q25
                                                             let q31 := Tropic.Op.sub q6 2 q12
                                                             let q32 := Tropic.Op.sub q6 (Slot.t s) q24
                                                             let q33 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                Slot.t s)) (Tropic.fork q6 3 (fun h => q19) (Tropic.fork q6 4 (fun h => q22) fun h => Tropic.Step.cost q6 q24))) (Tropic.fork q6 8
                                                                                                (Tropic.fork q6 6 (fun h => q24) (Tropic.fork q6 7 (fun h => q25) fun h => q27)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q28) fun h =>
                                                                                                Tropic.Step.cost q6 q28) (Tropic.fork q6 11 (fun h => q10) fun h => Tropic.Step.cost q6 q10)))) (Tropic.fork q6 18 (Tropic.fork q6 15
                                                               (Tropic.fork q6 13 (fun h => q2.bar) (Tropic.fork q6 14 (fun h => q7) fun h => Tropic.Step.cost q6 q7)) (Tropic.fork q6 16 (fun h => q29) (Tropic.fork q6 17 (fun h => 2)
                                                               fun h => Tropic.Op.sub q6 (Scale.v ⊥) 2))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => Scale.v ⊥) (Tropic.fork q6 20 (fun h => q30) fun h => Tropic.Step.cost q6 q12))
                                                               (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q12) fun h => q31) (Tropic.fork q6 24 (fun h => Tropic.Op.sub q6 q22 q3) fun h => q32)))) }
                                                             have q34 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q33 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q33 4 q22 23 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q22) q23
                                                             let q35 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q24) q28) q10) q12
                                                             have q36 := Tropic.spot_intro q6 q33 5 (Tropic.Step.cost q6 q24) 23 rfl rfl
                                                             have q37 := Tropic.Mag.leftMark q6 q35 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q24) q28) q10) q12 (Tropic.Mag.rootMark q6 q35)
                                                             have q38 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q37)
                                                             have q39 := Tropic.Mag.marked _ _ _ _ _ q36 (Tropic.Mag.rightMark _ _ _ _ q38)
                                                             have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q34) _ q39
                                                             let q41 := Scale.v q2.u
                                                             have q42 := @Iff.mp _ (¬Tropic.Cmp q6 q41 q24 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             let q43 := Tropic.Step.two q6
                                                             have q44 := Tropic.Mag.weak q6 q33 q35 q43 q24 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q6 q33 6 q24 23 rfl rfl) (Tropic.Step.cost q6 q24) (Tropic.Pack.spot
                                                               (Nat.pow 23 5)) q36 (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q6 q35)
                                                             have q46 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 q29 _ (@Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) q19 _
                                                               (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) (@Tropic.Op.subRow q6 q8 q19))) 2
                                                             have q47 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q33 17 2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                                             have q48 := Tropic.spot_intro q6 q33 19 (Scale.v ⊥) 23 rfl rfl
                                                             have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q33 20 q30 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 7 q25 23 rfl rfl) _ _ q48 (Tropic.Op.subRow q6 (Scale.v ⊥) q25)
                                                             have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 _ _ (@Tropic.spot_intro q6 q33 18 _ 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q33 17 2 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 19 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q49
                                                             have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q46 _ q47) _ q50
                                                             have q54 := fun (q52 : ¬Tropic.Good q6 true false q29) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q6 q19 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q19)
                                                               (@Tropic.Step.sign_cover q6 q29 q52))
                                                             have q55 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) (Classical.byContradiction q54)
                                                             have q56 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q55 2
                                                             have q57 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q51) _ q56
                                                             have q58 := Tropic.spot_intro q6 q33 18 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 23 rfl rfl
                                                             have q59 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                                                             have q61 := @Iff.mp _ (Tropic.Good q6 false false q30) (Tropic.Op.eqSub q6 (Scale.v ⊥) q25) rfl
                                                             have q62 := Tropic.Lin.ofGood q6 q33 true q19 true q30 (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.spot_intro q6 q33 20 q30 23 rfl rfl) (Tropic.Step.of_zero _ _ true q61)
                                                             have q66 := fun (q45 : ¬Tropic.Promo q6 true q19 q25) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q33 7 q25 23 rfl rfl) q45 :);
                                                               have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) q62 :);
                                                               have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q58 q59) _ q63 :);
                                                               (Tropic.Lin.finish q6 q33 true q19 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                  (Tropic.Pack.spot (Nat.pow 23 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot
                                                                  (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot
                                                                  (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 23 18)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))))))
                                                                  (Tropic.Lin.plus _ _ _ _ _ q57 _ q64) 1 (@Tropic.checked q6 q33 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I s))) :)
                                                             have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
                                                             have q68 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 7 q25 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) (@And.left _ _
                                                               (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q43 _ _ q67 q21) (Tropic.Mag.twoMark q6 q35)
                                                             have q69 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q44 _ q68)
                                                             have q70 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 7 q25 23 rfl rfl) q67 q21 (Tropic.Mag.twoMark q6 q35)
                                                             have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q33 _ q47) _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 q27 _ (Tropic.spot_intro q6 q33 8 q27 23 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 17 2 23 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                             have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q33 _ (@Tropic.Lin.radd q6 q33 q29 _ (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) q19 _
                                                               (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) (@Tropic.Op.subRow q6 q8 q19)) 2) _ q72
                                                             have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q33 _ _ (@Tropic.Mag.ofOne q6 q33 _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl))) _ (@Tropic.Mag.marked q6 q33 _ q12 _
                                                               (@Tropic.spot_intro q6 q33 21 _ 23 rfl rfl) (@Tropic.Mag.rightMark q6 _ q7 q12 (@Tropic.Mag.rootMark q6 _)))
                                                             have q77 := Tropic.Lin.rzPlus _ _ _ q46 _ (@Tropic.Lin.rzPlus q6 q33 _ q47 _ (@Tropic.Lin.radd q6 q33 q31 _ (@Tropic.spot_intro q6 q33 23 q31 23 rfl rfl) q12 _
                                                               (Tropic.spot_intro q6 q33 22 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 17 2 23 rfl rfl) (@Tropic.Op.subRow q6 _ q12)))
                                                             have q78 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q77) _ q56
                                                             have q80 := @Iff.mp _ (Tropic.Good q6 true true q31) (Tropic.Op.leSub q6 2 q12) (Scale.two_le q2.r)
                                                             have q81 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q33 23 q31 23 rfl rfl) q80
                                                             have q84 := fun (q76 : ¬Tropic.Promo q6 true q19 q12) => have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q33 22 q12 23 rfl rfl) q76 :);
                                                               have q82 := (Tropic.Lin.plus q6 q33 true q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))) q81 :);
                                                               (Tropic.Lin.finish q6 q33 true q19 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                  (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 22))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 17)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q82) 1 (@Tropic.checked q6 q33 _ 23 rfl rfl) (@Iff.mp _ _
                                                               (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I s))) :)
                                                             have q85 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84)
                                                             have q86 := Tropic.spot_intro q6 q33 21 (Tropic.Step.cost q6 q12) 23 rfl rfl
                                                             have q87 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q7 q12)
                                                             have q88 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 22 q12 23 rfl rfl) _ _ q86 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_link _ q43 _ _ q85 q21) q87
                                                             have q91 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q7 q8) (@Iff.refl _) (@And.left _ _ (And.right q4))
                                                             have q92 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 14 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 15 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q7)
                                                               (Tropic.Step.cmp_z _ _ _ _ q91) q87
                                                             have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q33 _ q7 _ (@Tropic.spot_intro q6 q33 15 _ 23 rfl rfl) (@Tropic.Mag.leftMark q6 _ q7 q12
                                                               (@Tropic.Mag.rootMark q6 _))) _ q92
                                                             have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q33 _ _ (@Tropic.Mag.ofOne q6 q33 _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl))) _ q93
                                                             have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 14 q7 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                               (And.right q4))) q13 _ q94 (@Tropic.checked q6 q33 _ 23 rfl rfl)
                                                             have q97 := fun (q74 : Tropic.Cmp q6 q43 q3 q19) => have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.plus q6 q33 _ _ (@Tropic.Mag.weak q6 q33 _ q43 q19 _
                                                               (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) q12 _ (Tropic.spot_intro q6 q33 22 q12 23 rfl rfl) q85 q21 q87) _ (@Tropic.Mag.weak q6 q33 _ q43 q3 _
                                                               (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) q19 _ (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) q74 (@Tropic.Step.cmp_z q6 q7 q3 q8 q9) q87)) :);
                                                               have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) q9 q13 _
                                                               (Tropic.Mag.plus _ _ _ _ q75 _ q89) (@Tropic.checked q6 q33 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q90 q95) :)
                                                             have q98 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) q97
                                                             have q99 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q98 2
                                                             have q100 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q73) _ q99
                                                             have q104 := Tropic.Lin.ofZero _ _ true q29 _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 q29 _ (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) q19 _
                                                               (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) (@Tropic.Op.subRow q6 q8 q19)))
                                                             have q108 := fun (q106 : ¬Tropic.Good q6 true false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I s))
                                                               (Tropic.Step.sign_cover _ _ q106)
                                                             have q109 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) (Classical.byContradiction q108)
                                                             have q113 := fun (q111 : Tropic.Good q6 true true q29) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q6 q19 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q19) q111)
                                                             have q115 := fun (q103 : ¬Tropic.Cmp q6 q43 q29 q8) => have q105 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) q103 :);
                                                               have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q105 (Tropic.Pack.spot (Nat.pow 23 3)) q109 :);
                                                               (Tropic.Lin.finish q6 q33 true q29 true (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q110) 0
                                                                  (@Tropic.checked q6 q33 _ 23 rfl rfl) q113 :)
                                                             have q119 := fun (q116 : Tropic.Good q6 false false q29) => have q117 := (@Iff.mpr _ (Tropic.Good q6 true true q29) (Tropic.Op.leSub q6 q8 q19)
                                                               (Tropic.Step.of_zero _ _ true q116) :); (@Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q6 q19 q8) (Slot.ell_lt s) q117 :)
                                                             have q120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) (Classical.byContradiction q115) q119
                                                               (Tropic.Mag.twoMark q6 q7)
                                                             have q122 := fun (q101 : Tropic.Cmp q6 q43 q3 q29) => have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) q101 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q7) :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q102 _ q120)
                                                               (@Tropic.checked q6 q33 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q121 :)
                                                             have q123 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) q122
                                                             have q124 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q123 2
                                                             have q128 := fun (q71 : ¬Tropic.Cmp q6 q43 q3 q27) => have q125 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q33 8 q27 23 rfl rfl) q71 :);
                                                               have q126 := (Tropic.Lin.plus _ _ _ _ _ q124 (Tropic.Pack.spot (Nat.pow 23 8)) q125 :);
                                                               (Tropic.Lin.finish q6 q33 false q3 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 23 0)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                  (Tropic.Pack.spot (Nat.pow 23 0)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) 2) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q126) 0 (@Tropic.checked q6 q33 _ 23 rfl rfl)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q9) :)
                                                             have q129 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 8 q27 23 rfl rfl) (Classical.byContradiction q128)
                                                               (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q35)
                                                             have q131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 _ _ (@Tropic.spot_intro q6 q33 24 _ 23 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) q22 _ (Tropic.spot_intro q6 q33 4 q22 23 rfl rfl) (@Tropic.Op.subRow q6 q22 q3))) _ q46
                                                             have q132 := Tropic.Lin.rzPlus _ _ _ q131 _ (@Tropic.Lin.rzPlus q6 q33 _ q47 _ (@Tropic.Lin.radd q6 q33 q27 _ (Tropic.spot_intro q6 q33 8 q27 23 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 17 2 23 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                             have q133 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) (Classical.byContradiction q108)
                                                             have q134 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q133 2
                                                             have q135 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q132) _ q134
                                                             have q141 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) (Classical.byContradiction q54)
                                                             have q142 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q141 2
                                                             have q148 := fun (q145 : Tropic.Good q6 true false q27) => have q146 := (Tropic.Step.sign_zero _ _ q145 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q3) (@Scale.two_le _)) :);
                                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) (Tropic.Step.cmp_z _ _ _ _ q9) q146 :)
                                                             have q151 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                             have q155 := @Iff.mp _ (Tropic.Good q6 true true q32) (Tropic.Op.leSub q6 (Slot.t s) q24) (And.right (@And.right _ _ hs))
                                                             have q156 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q6 q33 25 q32 23 rfl rfl) q155
                                                             have q160 := fun (q153 : ¬Tropic.Promo q6 true (Slot.t s) q24) => have q154 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q33 6 q24 23 rfl rfl) q153 :);
                                                               have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))) q156 :);
                                                               have q158 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q33 _ _ _ (@Tropic.Lin.radd q6 q33 q32 _ (@Tropic.spot_intro q6 q33 25 q32 23 rfl rfl) q24 _
                                                               (Tropic.spot_intro q6 q33 6 q24 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 2 (Slot.t s) 23 rfl rfl) (@Tropic.Op.subRow q6 _ q24))) _ q157 :);
                                                               (Tropic.Lin.finish q6 q33 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q6 q33 2 (Slot.t s) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))))) q158 0 (@Tropic.checked q6 q33 _ 23 rfl rfl) (@Iff.mp _ _
                                                               (Tropic.Op.ltNot q6 q15 (Slot.t s)) (Slot.t_pos s)) :)
                                                             have q161 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q160)
                                                             have q162 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 6 q24 23 rfl rfl) q161 q17 (Tropic.Mag.twoMark q6 q35)
                                                             have q165 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q28 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             have q166 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl)
                                                             have q167 := Tropic.spot_intro q6 q33 10 (Tropic.Step.cost q6 q28) 23 rfl rfl
                                                             have q168 := Tropic.Mag.marked _ _ _ _ _ q167 (@Tropic.Mag.rightMark q6 q35 _ q28 (Tropic.Mag.leftMark _ _ _ _ q37))
                                                             have q169 := @Iff.mp _ (¬Tropic.Cmp q6 q41 q28 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q170 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 9 q28 23 rfl rfl) _ _ q167 (Tropic.Step.cost_lb q6 q28) (Tropic.Step.cmp_z _ _ _ _ q169)
                                                               (Tropic.Mag.twoMark q6 q35)
                                                             have q171 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q166) _ (Tropic.Mag.plus _ _ _ _ q168 _ q170)
                                                             have q172 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 9 q28 23 rfl rfl) q165 q13 _ q171
                                                               (@Tropic.checked q6 q33 _ 23 rfl rfl)
                                                             have q173 := @Iff.mp _ (¬Tropic.Cmp q6 q28 q10 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q174 := Tropic.spot_intro q6 q33 12 (Tropic.Step.cost q6 q10) 23 rfl rfl
                                                             have q175 := Tropic.Mag.marked _ _ _ _ _ q174 (@Tropic.Mag.rightMark q6 q35 _ q10 q37)
                                                             have q176 := @Iff.mp _ (¬Tropic.Cmp q6 q41 q10 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                             have q177 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 11 q10 23 rfl rfl) _ _ q174 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q176)
                                                               (Tropic.Mag.twoMark q6 q35)
                                                             have q178 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q166) _ (Tropic.Mag.plus _ _ _ _ q175 _ q177)
                                                             have q179 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 11 q10 23 rfl rfl) q173 q13 _ q178
                                                               (@Tropic.checked q6 q33 _ 23 rfl rfl)
                                                             have q182 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q166) _ (@Tropic.Mag.plus q6 q33 q35 _ (@Tropic.Mag.marked q6 q33 q35 q7 _
                                                               (@Tropic.spot_intro q6 q33 15 _ 23 rfl rfl) (@Tropic.Mag.leftMark q6 q35 q7 q24 q38)) _ (@Tropic.Mag.weak q6 q33 q35 q43 q7 _ (Tropic.spot_intro q6 q33 14 q7 23 rfl rfl) _ _
                                                               (@Tropic.spot_intro q6 q33 15 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q91) (Tropic.Mag.twoMark q6 q35)))
                                                             have q183 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 14 q7 23 rfl rfl) q91 q13 _ q182
                                                               (@Tropic.checked q6 q33 _ 23 rfl rfl)
                                                             have q185 := fun (q1 : ¬Slot.mu s ≤ q3) => have q139 := (fun (q137 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q22 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q22 q3)
                                                               (@Tropic.Step.sign_cover q6 _ q137)) :); have q140 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _ (@Tropic.spot_intro q6 q33 24 _ 23 rfl rfl) (Classical.byContradiction q139) :);
                                                               have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 24)) q140 _ q142 :); have q150 := (fun (q130 : ¬Tropic.Cmp q6 q43 q27 q22) =>
                                                               have q136 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q33 4 q22 23 rfl rfl) q130 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 23 4))) q136 _ q143 :); (Tropic.Lin.finish q6 q33 true q27 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q6 q33 8 q27 23 rfl rfl)
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24))
                                                               (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                                               (Nat.pow 23 3)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 23 16)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q135 _ q144) 0 (@Tropic.checked q6 q33 _ 23 rfl rfl) q148 :) :); have q152 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q6 q33 8 q27 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 4 q22 23 rfl rfl) (Classical.byContradiction q150) q151 (Tropic.Mag.twoMark q6 q35) :);
                                                               have q163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q70 _ q129) _ (Tropic.Mag.plus _ _ _ _ q152 _ q162) :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 23 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q69 _ q163) (@Tropic.checked q6 q33 _ 23 rfl rfl) :);
                                                               have q180 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q164 q172) q179 :); have q181 := (Tropic.Mag.joinOut _ _ _ _ q180 (@Tropic.Mag.forceOut q6 q33 q35 q10 q8 _
                                                               (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 13 _ 23 rfl rfl) q11 q13 _ (@Tropic.Mag.weak q6 q33 q35 q12 _ _
                                                               (@Tropic.spot_intro q6 q33 13 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) (@And.left _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                               (@Tropic.Mag.rightMark q6 q35 _ q12 (Tropic.Mag.rootMark q6 q35))) (@Tropic.checked q6 q33 _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q181 q183) :)
                                                             exact Classical.byContradiction q185)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                             let q5 := Tropic.Step.zero q4
                                                             have q7 := fun (q2 : ¬Tropic.Good q4 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q4 true true (Slot.t t)) (Tropic.Op.ltNot q4 q5 (Slot.t t)) (Slot.t_pos t)
                                                               (Tropic.Step.sign_cover _ _ q2)
                                                             have q10 := fun (q8 : ¬Tropic.Good q4 true false (HB.ell (Slot.I t))) => @Iff.mp (0 < HB.ell (Slot.I t)) (¬Tropic.Good q4 true true (HB.ell (Slot.I t))) (Tropic.Op.ltNot q4 q5
                                                               (HB.ell (Slot.I t))) (HB.ell_pos (Slot.I t)) (Tropic.Step.sign_cover _ _ q8)
                                                             have q11 := Tropic.Step.prod_sign q4 (Slot.t t) (HB.ell (Slot.I t)) (Slot.t t * Slot.ell t) rfl false false (Classical.byContradiction q7) (Classical.byContradiction q10)
                                                             exact Classical.byContradiction (fun (q1 : ¬0 ≤ Slot.mu t) => q1 q11))
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := z.toSettings
                                                             let q3 := Scale.v q2.G
                                                             have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                             let q7 := Scale.v q2.h
                                                             let q8 := Tropic.Step.one q6
                                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3 q8) (@Iff.refl _) (And.right (And.right q4))
                                                             let q10 := Scale.v (d z)
                                                             have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                             let q12 := Scale.v q2.r
                                                             have q13 := Tropic.Step.cmp_link q6 q12 q2.bar q8 (@And.left _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                             let q15 := Tropic.Step.zero q6
                                                             have q17 := fun (q14 : Tropic.Good q6 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) (Tropic.Op.ltNot q6 q15 (Slot.t t)) (Slot.t_pos t)
                                                               (Tropic.Step.of_zero q6 (Slot.t t) true q14)
                                                             let q19 := HB.ell (Slot.I t)
                                                             have q21 := fun (q18 : Tropic.Good q6 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I t))
                                                               (Tropic.Step.of_zero q6 q19 true q18)
                                                             let q22 := Slot.t t * Slot.ell t
                                                             have q23 := Tropic.Step.prod_nz q6 (Slot.t t) q19 q22 rfl q17 q21
                                                             let q24 := slotCap z
                                                             let q25 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                                             have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q27 := Tropic.Op.sub q6 2 q3
                                                             let q28 := floorWide z
                                                             let q29 := Tropic.Op.sub q6 q8 q19
                                                             let q30 := Tropic.Op.sub q6 (Scale.v ⊥) q25
                                                             let q31 := Tropic.Op.sub q6 2 q12
                                                             let q32 := Tropic.Op.sub q6 (Slot.t t) q24
                                                             let q33 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                Slot.t t)) (Tropic.fork q6 3 (fun h => q19) (Tropic.fork q6 4 (fun h => q22) fun h => Tropic.Step.cost q6 q24))) (Tropic.fork q6 8
                                                                                                (Tropic.fork q6 6 (fun h => q24) (Tropic.fork q6 7 (fun h => q25) fun h => q27)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q28) fun h =>
                                                                                                Tropic.Step.cost q6 q28) (Tropic.fork q6 11 (fun h => q10) fun h => Tropic.Step.cost q6 q10)))) (Tropic.fork q6 18 (Tropic.fork q6 15
                                                               (Tropic.fork q6 13 (fun h => q2.bar) (Tropic.fork q6 14 (fun h => q7) fun h => Tropic.Step.cost q6 q7)) (Tropic.fork q6 16 (fun h => q29) (Tropic.fork q6 17 (fun h => 2)
                                                               fun h => Tropic.Op.sub q6 (Scale.v ⊥) 2))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => Scale.v ⊥) (Tropic.fork q6 20 (fun h => q30) fun h => Tropic.Step.cost q6 q12))
                                                               (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q12) fun h => q31) (Tropic.fork q6 24 (fun h => Tropic.Op.sub q6 q22 q3) fun h => q32)))) }
                                                             have q34 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q33 2 (Slot.t t) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q33 4 q22 23 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q22) q23
                                                             let q35 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q24) q28) q10) q12
                                                             have q36 := Tropic.spot_intro q6 q33 5 (Tropic.Step.cost q6 q24) 23 rfl rfl
                                                             have q37 := Tropic.Mag.leftMark q6 q35 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q24) q28) q10) q12 (Tropic.Mag.rootMark q6 q35)
                                                             have q38 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q37)
                                                             have q39 := Tropic.Mag.marked _ _ _ _ _ q36 (Tropic.Mag.rightMark _ _ _ _ q38)
                                                             have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q34) _ q39
                                                             let q41 := Scale.v q2.u
                                                             have q42 := @Iff.mp _ (¬Tropic.Cmp q6 q41 q24 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             let q43 := Tropic.Step.two q6
                                                             have q44 := Tropic.Mag.weak q6 q33 q35 q43 q24 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q6 q33 6 q24 23 rfl rfl) (Tropic.Step.cost q6 q24) (Tropic.Pack.spot
                                                               (Nat.pow 23 5)) q36 (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q6 q35)
                                                             have q46 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 q29 _ (@Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) q19 _
                                                               (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) (@Tropic.Op.subRow q6 q8 q19))) 2
                                                             have q47 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q33 17 2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                                             have q48 := Tropic.spot_intro q6 q33 19 (Scale.v ⊥) 23 rfl rfl
                                                             have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q33 20 q30 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 7 q25 23 rfl rfl) _ _ q48 (Tropic.Op.subRow q6 (Scale.v ⊥) q25)
                                                             have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 _ _ (@Tropic.spot_intro q6 q33 18 _ 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q33 17 2 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 19 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q49
                                                             have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q46 _ q47) _ q50
                                                             have q54 := fun (q52 : ¬Tropic.Good q6 true false q29) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q6 q19 q8) (Slot.ell_lt t) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q19)
                                                               (@Tropic.Step.sign_cover q6 q29 q52))
                                                             have q55 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) (Classical.byContradiction q54)
                                                             have q56 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q55 2
                                                             have q57 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q51) _ q56
                                                             have q58 := Tropic.spot_intro q6 q33 18 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 23 rfl rfl
                                                             have q59 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                                                             have q61 := @Iff.mp _ (Tropic.Good q6 false false q30) (Tropic.Op.eqSub q6 (Scale.v ⊥) q25) rfl
                                                             have q62 := Tropic.Lin.ofGood q6 q33 true q19 true q30 (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.spot_intro q6 q33 20 q30 23 rfl rfl) (Tropic.Step.of_zero _ _ true q61)
                                                             have q66 := fun (q45 : ¬Tropic.Promo q6 true q19 q25) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q33 7 q25 23 rfl rfl) q45 :);
                                                               have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) q62 :);
                                                               have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q58 q59) _ q63 :);
                                                               (Tropic.Lin.finish q6 q33 true q19 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                  (Tropic.Pack.spot (Nat.pow 23 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot
                                                                  (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot
                                                                  (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 23 18)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))))))
                                                                  (Tropic.Lin.plus _ _ _ _ _ q57 _ q64) 1 (@Tropic.checked q6 q33 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I t))) :)
                                                             have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
                                                             have q68 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 7 q25 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) (@And.left _ _
                                                               (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q43 _ _ q67 q21) (Tropic.Mag.twoMark q6 q35)
                                                             have q69 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q44 _ q68)
                                                             have q70 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 7 q25 23 rfl rfl) q67 q21 (Tropic.Mag.twoMark q6 q35)
                                                             have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q33 _ q47) _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 q27 _ (Tropic.spot_intro q6 q33 8 q27 23 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 17 2 23 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                             have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q33 _ (@Tropic.Lin.radd q6 q33 q29 _ (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) q19 _
                                                               (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) (@Tropic.Op.subRow q6 q8 q19)) 2) _ q72
                                                             have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q33 _ _ (@Tropic.Mag.ofOne q6 q33 _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl))) _ (@Tropic.Mag.marked q6 q33 _ q12 _
                                                               (@Tropic.spot_intro q6 q33 21 _ 23 rfl rfl) (@Tropic.Mag.rightMark q6 _ q7 q12 (@Tropic.Mag.rootMark q6 _)))
                                                             have q77 := Tropic.Lin.rzPlus _ _ _ q46 _ (@Tropic.Lin.rzPlus q6 q33 _ q47 _ (@Tropic.Lin.radd q6 q33 q31 _ (@Tropic.spot_intro q6 q33 23 q31 23 rfl rfl) q12 _
                                                               (Tropic.spot_intro q6 q33 22 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 17 2 23 rfl rfl) (@Tropic.Op.subRow q6 _ q12)))
                                                             have q78 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q77) _ q56
                                                             have q80 := @Iff.mp _ (Tropic.Good q6 true true q31) (Tropic.Op.leSub q6 2 q12) (Scale.two_le q2.r)
                                                             have q81 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q33 23 q31 23 rfl rfl) q80
                                                             have q84 := fun (q76 : ¬Tropic.Promo q6 true q19 q12) => have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q33 22 q12 23 rfl rfl) q76 :);
                                                               have q82 := (Tropic.Lin.plus q6 q33 true q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))) q81 :);
                                                               (Tropic.Lin.finish q6 q33 true q19 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                  (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 22))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 17)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q82) 1 (@Tropic.checked q6 q33 _ 23 rfl rfl) (@Iff.mp _ _
                                                               (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I t))) :)
                                                             have q85 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84)
                                                             have q86 := Tropic.spot_intro q6 q33 21 (Tropic.Step.cost q6 q12) 23 rfl rfl
                                                             have q87 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q7 q12)
                                                             have q88 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 22 q12 23 rfl rfl) _ _ q86 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_link _ q43 _ _ q85 q21) q87
                                                             have q91 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q7 q8) (@Iff.refl _) (@And.left _ _ (And.right q4))
                                                             have q92 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 14 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 15 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q7)
                                                               (Tropic.Step.cmp_z _ _ _ _ q91) q87
                                                             have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q33 _ q7 _ (@Tropic.spot_intro q6 q33 15 _ 23 rfl rfl) (@Tropic.Mag.leftMark q6 _ q7 q12
                                                               (@Tropic.Mag.rootMark q6 _))) _ q92
                                                             have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q33 _ _ (@Tropic.Mag.ofOne q6 q33 _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl))) _ q93
                                                             have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 14 q7 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                               (And.right q4))) q13 _ q94 (@Tropic.checked q6 q33 _ 23 rfl rfl)
                                                             have q97 := fun (q74 : Tropic.Cmp q6 q43 q3 q19) => have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.plus q6 q33 _ _ (@Tropic.Mag.weak q6 q33 _ q43 q19 _
                                                               (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) q12 _ (Tropic.spot_intro q6 q33 22 q12 23 rfl rfl) q85 q21 q87) _ (@Tropic.Mag.weak q6 q33 _ q43 q3 _
                                                               (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) q19 _ (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) q74 (@Tropic.Step.cmp_z q6 q7 q3 q8 q9) q87)) :);
                                                               have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) q9 q13 _
                                                               (Tropic.Mag.plus _ _ _ _ q75 _ q89) (@Tropic.checked q6 q33 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q90 q95) :)
                                                             have q98 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) q97
                                                             have q99 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q98 2
                                                             have q100 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q73) _ q99
                                                             have q104 := Tropic.Lin.ofZero _ _ true q29 _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 q29 _ (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) q19 _
                                                               (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) (@Tropic.Op.subRow q6 q8 q19)))
                                                             have q108 := fun (q106 : ¬Tropic.Good q6 true false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I t))
                                                               (Tropic.Step.sign_cover _ _ q106)
                                                             have q109 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) (Classical.byContradiction q108)
                                                             have q113 := fun (q111 : Tropic.Good q6 true true q29) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q6 q19 q8) (Slot.ell_lt t) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q19) q111)
                                                             have q115 := fun (q103 : ¬Tropic.Cmp q6 q43 q29 q8) => have q105 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) q103 :);
                                                               have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q105 (Tropic.Pack.spot (Nat.pow 23 3)) q109 :);
                                                               (Tropic.Lin.finish q6 q33 true q29 true (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q110) 0
                                                                  (@Tropic.checked q6 q33 _ 23 rfl rfl) q113 :)
                                                             have q119 := fun (q116 : Tropic.Good q6 false false q29) => have q117 := (@Iff.mpr _ (Tropic.Good q6 true true q29) (Tropic.Op.leSub q6 q8 q19)
                                                               (Tropic.Step.of_zero _ _ true q116) :); (@Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q6 q19 q8) (Slot.ell_lt t) q117 :)
                                                             have q120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) (Classical.byContradiction q115) q119
                                                               (Tropic.Mag.twoMark q6 q7)
                                                             have q122 := fun (q101 : Tropic.Cmp q6 q43 q3 q29) => have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) q101 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q7) :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q102 _ q120)
                                                               (@Tropic.checked q6 q33 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q121 :)
                                                             have q123 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) q122
                                                             have q124 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q123 2
                                                             have q128 := fun (q71 : ¬Tropic.Cmp q6 q43 q3 q27) => have q125 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q33 8 q27 23 rfl rfl) q71 :);
                                                               have q126 := (Tropic.Lin.plus _ _ _ _ _ q124 (Tropic.Pack.spot (Nat.pow 23 8)) q125 :);
                                                               (Tropic.Lin.finish q6 q33 false q3 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 23 0)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                  (Tropic.Pack.spot (Nat.pow 23 0)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) 2) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q126) 0 (@Tropic.checked q6 q33 _ 23 rfl rfl)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q9) :)
                                                             have q129 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 8 q27 23 rfl rfl) (Classical.byContradiction q128)
                                                               (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q35)
                                                             have q131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 _ _ (@Tropic.spot_intro q6 q33 24 _ 23 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) q22 _ (Tropic.spot_intro q6 q33 4 q22 23 rfl rfl) (@Tropic.Op.subRow q6 q22 q3))) _ q46
                                                             have q132 := Tropic.Lin.rzPlus _ _ _ q131 _ (@Tropic.Lin.rzPlus q6 q33 _ q47 _ (@Tropic.Lin.radd q6 q33 q27 _ (Tropic.spot_intro q6 q33 8 q27 23 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q33 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 17 2 23 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                             have q133 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q6 q33 3 q19 23 rfl rfl) (Classical.byContradiction q108)
                                                             have q134 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q133 2
                                                             have q135 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q132) _ q134
                                                             have q141 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q6 q33 16 q29 23 rfl rfl) (Classical.byContradiction q54)
                                                             have q142 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q141 2
                                                             have q148 := fun (q145 : Tropic.Good q6 true false q27) => have q146 := (Tropic.Step.sign_zero _ _ q145 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q3) (@Scale.two_le _)) :);
                                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) (Tropic.Step.cmp_z _ _ _ _ q9) q146 :)
                                                             have q151 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                             have q155 := @Iff.mp _ (Tropic.Good q6 true true q32) (Tropic.Op.leSub q6 (Slot.t t) q24) (And.right (@And.right _ _ ht))
                                                             have q156 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (Tropic.spot_intro q6 q33 25 q32 23 rfl rfl) q155
                                                             have q160 := fun (q153 : ¬Tropic.Promo q6 true (Slot.t t) q24) => have q154 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q33 6 q24 23 rfl rfl) q153 :);
                                                               have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))) q156 :);
                                                               have q158 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q33 _ _ _ (@Tropic.Lin.radd q6 q33 q32 _ (@Tropic.spot_intro q6 q33 25 q32 23 rfl rfl) q24 _
                                                               (Tropic.spot_intro q6 q33 6 q24 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 2 (Slot.t t) 23 rfl rfl) (@Tropic.Op.subRow q6 _ q24))) _ q157 :);
                                                               (Tropic.Lin.finish q6 q33 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q6 q33 2 (Slot.t t) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))))) q158 0 (@Tropic.checked q6 q33 _ 23 rfl rfl) (@Iff.mp _ _
                                                               (Tropic.Op.ltNot q6 q15 (Slot.t t)) (Slot.t_pos t)) :)
                                                             have q161 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q160)
                                                             have q162 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 2 (Slot.t t) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 6 q24 23 rfl rfl) q161 q17 (Tropic.Mag.twoMark q6 q35)
                                                             have q165 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q28 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             have q166 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl)
                                                             have q167 := Tropic.spot_intro q6 q33 10 (Tropic.Step.cost q6 q28) 23 rfl rfl
                                                             have q168 := Tropic.Mag.marked _ _ _ _ _ q167 (@Tropic.Mag.rightMark q6 q35 _ q28 (Tropic.Mag.leftMark _ _ _ _ q37))
                                                             have q169 := @Iff.mp _ (¬Tropic.Cmp q6 q41 q28 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q170 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 9 q28 23 rfl rfl) _ _ q167 (Tropic.Step.cost_lb q6 q28) (Tropic.Step.cmp_z _ _ _ _ q169)
                                                               (Tropic.Mag.twoMark q6 q35)
                                                             have q171 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q166) _ (Tropic.Mag.plus _ _ _ _ q168 _ q170)
                                                             have q172 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 9 q28 23 rfl rfl) q165 q13 _ q171
                                                               (@Tropic.checked q6 q33 _ 23 rfl rfl)
                                                             have q173 := @Iff.mp _ (¬Tropic.Cmp q6 q28 q10 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q174 := Tropic.spot_intro q6 q33 12 (Tropic.Step.cost q6 q10) 23 rfl rfl
                                                             have q175 := Tropic.Mag.marked _ _ _ _ _ q174 (@Tropic.Mag.rightMark q6 q35 _ q10 q37)
                                                             have q176 := @Iff.mp _ (¬Tropic.Cmp q6 q41 q10 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                             have q177 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q6 q33 11 q10 23 rfl rfl) _ _ q174 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q176)
                                                               (Tropic.Mag.twoMark q6 q35)
                                                             have q178 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q166) _ (Tropic.Mag.plus _ _ _ _ q175 _ q177)
                                                             have q179 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 11 q10 23 rfl rfl) q173 q13 _ q178
                                                               (@Tropic.checked q6 q33 _ 23 rfl rfl)
                                                             have q182 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q166) _ (@Tropic.Mag.plus q6 q33 q35 _ (@Tropic.Mag.marked q6 q33 q35 q7 _
                                                               (@Tropic.spot_intro q6 q33 15 _ 23 rfl rfl) (@Tropic.Mag.leftMark q6 q35 q7 q24 q38)) _ (@Tropic.Mag.weak q6 q33 q35 q43 q7 _ (Tropic.spot_intro q6 q33 14 q7 23 rfl rfl) _ _
                                                               (@Tropic.spot_intro q6 q33 15 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q91) (Tropic.Mag.twoMark q6 q35)))
                                                             have q183 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 14 q7 23 rfl rfl) q91 q13 _ q182
                                                               (@Tropic.checked q6 q33 _ 23 rfl rfl)
                                                             have q185 := fun (q1 : ¬Slot.mu t ≤ q3) => have q139 := (fun (q137 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q22 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q22 q3)
                                                               (@Tropic.Step.sign_cover q6 _ q137)) :); have q140 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _ (@Tropic.spot_intro q6 q33 24 _ 23 rfl rfl) (Classical.byContradiction q139) :);
                                                               have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 24)) q140 _ q142 :); have q150 := (fun (q130 : ¬Tropic.Cmp q6 q43 q27 q22) =>
                                                               have q136 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q33 4 q22 23 rfl rfl) q130 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 23 4))) q136 _ q143 :); (Tropic.Lin.finish q6 q33 true q27 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q6 q33 8 q27 23 rfl rfl)
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24))
                                                               (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                                               (Nat.pow 23 3)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 23 16)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q135 _ q144) 0 (@Tropic.checked q6 q33 _ 23 rfl rfl) q148 :) :); have q152 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q6 q33 8 q27 23 rfl rfl) _ _ (Tropic.spot_intro q6 q33 4 q22 23 rfl rfl) (Classical.byContradiction q150) q151 (Tropic.Mag.twoMark q6 q35) :);
                                                               have q163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q70 _ q129) _ (Tropic.Mag.plus _ _ _ _ q152 _ q162) :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 23 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q69 _ q163) (@Tropic.checked q6 q33 _ 23 rfl rfl) :);
                                                               have q180 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q164 q172) q179 :); have q181 := (Tropic.Mag.joinOut _ _ _ _ q180 (@Tropic.Mag.forceOut q6 q33 q35 q10 q8 _
                                                               (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 13 _ 23 rfl rfl) q11 q13 _ (@Tropic.Mag.weak q6 q33 q35 q12 _ _
                                                               (@Tropic.spot_intro q6 q33 13 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q33 0 q8 23 rfl rfl) (@And.left _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                               (@Tropic.Mag.rightMark q6 q35 _ q12 (Tropic.Mag.rootMark q6 q35))) (@Tropic.checked q6 q33 _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q181 q183) :)
                                                             exact Classical.byContradiction q185)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                             let q5 := Slot.mu s / Slot.b s
                                                             let q6 := HB.b (Slot.I s)
                                                             let q8 := Tropic.Step.zero q4
                                                             have q10 := fun (q7 : ¬Tropic.Good q4 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q8 (Slot.t s)) (Slot.t_pos s)
                                                               (Tropic.Step.sign_cover _ _ q7)
                                                             have q13 := fun (q11 : ¬Tropic.Good q4 true false (HB.ell (Slot.I s))) => @Iff.mp (0 < HB.ell (Slot.I s)) (¬Tropic.Good q4 true true (HB.ell (Slot.I s))) (Tropic.Op.ltNot q4 q8
                                                               (HB.ell (Slot.I s))) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q11)
                                                             have q14 := Tropic.Step.prod_sign q4 (Slot.t s) (HB.ell (Slot.I s)) (Slot.t s * Slot.ell s) rfl false false (Classical.byContradiction q10) (Classical.byContradiction q13)
                                                             let q15 := Tropic.Op.inv q4 q6
                                                             let q17 := HB.a (Slot.I s)
                                                             let q18 := Tropic.Op.sub q4 q5 (Slot.nu s)
                                                             let q19 := Tropic.Op.sub q4 q6 q17
                                                             let q20 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q18) (Tropic.fork q4 1 (fun h => Slot.nu s) fun h => q5)) (Tropic.fork q4 3
                                                               (fun h => q19) (Tropic.fork q4 4 (fun h => q17) fun h => q6)) }
                                                             have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q20 3 q19 7 rfl rfl) _ _ (Tropic.spot_intro q4 q20 4 q17 7 rfl rfl) _ _ (Tropic.spot_intro q4 q20 5 q6 7 rfl rfl)
                                                               (Tropic.Op.subRow q4 q6 q17)
                                                             have q22 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q21)
                                                             have q23 := Tropic.Step.inv_good q4 q17 ((Slot.a s)⁻¹) rfl true false
                                                             have q26 := fun (q24 : ¬Tropic.Good q4 true false (Slot.a s)⁻¹) => @Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 q8 q17) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                               (@Tropic.Step.inv_good q4 q17 _ rfl _ _) (@Tropic.Step.sign_cover q4 _ q24))
                                                             have q27 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q20 4 q17 7 rfl rfl) (Iff.mp q23 (Classical.byContradiction q26))
                                                             have q30 := fun (q28 : ¬Tropic.Good q4 true false q19) => Iff.mp (Tropic.Op.ltNot q4 q17 q6) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 q17)
                                                               (@Tropic.Step.sign_cover q4 q19 q28))
                                                             have q31 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q20 3 q19 7 rfl rfl) (Classical.byContradiction q30)
                                                             have q32 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 4)) q27 (Tropic.Pack.spot (Nat.pow 7 3)) q31
                                                             have q34 := fun (q16 : ¬Tropic.Good q4 true false q6) => Tropic.Lin.finish q4 q20 true q6 false (Tropic.Pack.spot (Nat.pow 7 5)) (@Tropic.spot_intro q4 _ 5 q6 7 rfl rfl)
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 7 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q32) 0
                                                               (@Tropic.checked q4 q20 _ 7 rfl rfl) q16
                                                             have q35 := Iff.mpr (Tropic.Step.inv_good q4 q6 q15 rfl true false) (Classical.byContradiction q34)
                                                             have q36 := Tropic.Step.prod_sign q4 (Slot.t s * Slot.ell s) q15 q5 (Tropic.Op.divRow q4 (Slot.t s * Slot.ell s) q6) false false q14 q35
                                                             have q37 := fun (q2 : Tropic.Promo q4 false (Slot.nu s) q5) => Tropic.Step.promo_sign _ _ _ _ q2 q36
                                                             have q38 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 2 q5 7 rfl rfl) q37
                                                             have q39 := @Iff.mp _ (Tropic.Good q4 true true q18) (Tropic.Op.leSub q4 q5 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                                                             have q40 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ (Tropic.spot_intro q4 q20 0 q18 7 rfl rfl) q39
                                                             have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q40
                                                             have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q20 0 q18 7 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 (Slot.nu s) 7 rfl rfl) _ _ (Tropic.spot_intro q4 q20 2 q5 7 rfl rfl)
                                                               (Tropic.Op.subRow q4 q5 (Slot.nu s))
                                                             have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Slot.nu s) _ q42) _ q41
                                                             have q45 := fun (q1 : ¬0 ≤ Slot.nu s) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ q43 0 (@Tropic.checked q4 q20 _ 7 rfl rfl) q1
                                                             exact Classical.byContradiction q45)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := z.toSettings
                                                             let q3 := Scale.v q2.G
                                                             have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                             let q7 := Scale.v q2.h
                                                             let q8 := Tropic.Step.one q6
                                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3 q8) (@Iff.refl _) (And.right (And.right q4))
                                                             let q10 := Scale.v (d z)
                                                             have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                             let q12 := Scale.v q2.r
                                                             have q13 := Tropic.Step.cmp_link q6 q12 q2.bar q8 (@And.left _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                             let q15 := Tropic.Step.two q6
                                                             let q16 := HB.ell (Slot.I s)
                                                             let q17 := Tropic.Op.sub q6 q8 q16
                                                             have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q19 := Tropic.Op.sub q6 2 q3
                                                             let q20 := Tropic.Op.sub q6 2 q12
                                                             let q21 := Slot.t s * Slot.ell s
                                                             let q22 := (Slot.a s)⁻¹
                                                             let q23 := Slot.mu s / Slot.a s
                                                             let q24 := slotCap z
                                                             let q25 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                                             let q26 := floorWide z
                                                             let q27 := Tropic.Op.sub q6 (Scale.v ⊥) q25
                                                             let q28 := Tropic.Op.sub q6 (Slot.t s) q24
                                                             let q29 := Tropic.Op.sub q6 q22 q24
                                                             let q30 := HB.b (Slot.I s)
                                                             let q31 := Tropic.Op.sub q6 q30 q24
                                                             let q32 := Tropic.Op.sub q6 (Slot.nu s) q23
                                                             let q33 := Tropic.Op.sub q6 q24 q8
                                                             let q34 := HB.a (Slot.I s)
                                                             let q35 : (Tropic.Basis q6) := { base := 35, env := Tropic.fork q6 17 (Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3)
                                                                                                (Tropic.fork q6 2 (fun h => q17) fun h => 2)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q19) fun h => q16) (Tropic.fork q6 6 (fun h =>
                                                                                                Tropic.Step.cost q6 q12) (Tropic.fork q6 7 (fun h => q12) fun h => q7)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                                                                                Tropic.Step.cost q6 q7) fun h => q20) (Tropic.fork q6 11 (fun h => Slot.t s) fun h => q21)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => q22)
                                                                                                fun h => q23) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 q24) (Tropic.fork q6 16 (fun h => q24) fun h => q25))))) (Tropic.fork q6 26
                                                               (Tropic.fork q6 21 (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => q26) fun h => Tropic.Step.cost q6 q26) (Tropic.fork q6 20 (fun h => q10) fun h => Tropic.Step.cost q6 q10))
                                                               (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q2.bar) fun h => Tropic.Op.sub q6 (Scale.v ⊥) 2) (Tropic.fork q6 24 (fun h => Scale.v ⊥) (Tropic.fork q6 25 (fun h => q27)
                                                               fun h => q28)))) (Tropic.fork q6 30 (Tropic.fork q6 28 (Tropic.fork q6 27 (fun h => q29) fun h => Tropic.Op.sub q6 (Slot.nu s) q3) (Tropic.fork q6 29 (fun h => Slot.nu s)
                                                               fun h => q31)) (Tropic.fork q6 32 (Tropic.fork q6 31 (fun h => q30) fun h => q32) (Tropic.fork q6 33 (fun h => q33) (Tropic.fork q6 34 (fun h => Tropic.Op.sub q6 q30 q34)
                                                               fun h => q34))))) }
                                                             have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q35 4 q19 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 3 2 35 rfl rfl)
                                                               (Tropic.Op.subRow q6 2 q3)
                                                             have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl)
                                                               (Tropic.Op.subRow q6 q8 q16)
                                                             have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) _ (Tropic.Lin.rzTimes _ _ _ q37 2)
                                                             have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 35 rfl rfl) q8 _
                                                               (@Tropic.spot_intro q6 _ 0 q8 35 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _ q38
                                                             have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q35 _ _ (@Tropic.Mag.ofOne q6 q35 _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl))) _ (@Tropic.Mag.marked q6 q35 _ q12 _
                                                               (@Tropic.spot_intro q6 q35 6 _ 35 rfl rfl) (@Tropic.Mag.rightMark q6 _ q7 q12 (@Tropic.Mag.rootMark q6 _)))
                                                             have q43 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q35 3 2 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                                             have q44 := Tropic.Lin.rzPlus _ _ _ q43 _ (@Tropic.Lin.rzPlus q6 q35 _ (@Tropic.Lin.rzTimes q6 q35 _ (@Tropic.Lin.rzNeg q6 q35 _ q37) 2) _ (@Tropic.Lin.radd q6 q35 q20 _
                                                               (@Tropic.spot_intro q6 q35 10 q20 35 rfl rfl) q12 _ (Tropic.spot_intro q6 q35 7 q12 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 3 2 35 rfl rfl) (@Tropic.Op.subRow q6 _ q12)))
                                                             have q47 := fun (q45 : ¬Tropic.Good q6 true false q17) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q6 q16 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q16)
                                                               (@Tropic.Step.sign_cover q6 q17 q45))
                                                             have q48 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) (Classical.byContradiction q47)
                                                             have q49 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 2)) q48 2
                                                             have q50 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q44) _ q49
                                                             have q52 := @Iff.mp _ (Tropic.Good q6 true true q20) (Tropic.Op.leSub q6 2 q12) (Scale.two_le q2.r)
                                                             have q53 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q35 10 q20 35 rfl rfl) q52
                                                             have q56 := fun (q42 : ¬Tropic.Promo q6 true q16 q12) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q35 7 q12 35 rfl rfl) q42 :);
                                                               have q54 := (Tropic.Lin.plus q6 q35 true q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) q53 :);
                                                               (Tropic.Lin.finish q6 q35 true q16 true (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 35 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 35 3)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q54) 1 (@Tropic.checked q6 q35 _ 35 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q16)
                                                               (@HB.ell_pos _)) :)
                                                             have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
                                                             let q59 := Tropic.Step.zero q6
                                                             have q61 := fun (q58 : Tropic.Good q6 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q59 q16) (HB.ell_pos (Slot.I s))
                                                               (Tropic.Step.of_zero q6 q16 true q58)
                                                             have q62 := Tropic.spot_intro q6 q35 6 (Tropic.Step.cost q6 q12) 35 rfl rfl
                                                             have q63 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q7 q12)
                                                             have q64 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q35 7 q12 35 rfl rfl) _ _ q62 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_link _ q15 _ _ q57 q61) q63
                                                             have q67 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q7 q8) (@Iff.refl _) (@And.left _ _ (And.right q4))
                                                             have q68 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q35 8 q7 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 9 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q7)
                                                               (Tropic.Step.cmp_z _ _ _ _ q67) q63
                                                             have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q35 _ q7 _ (@Tropic.spot_intro q6 q35 9 _ 35 rfl rfl) (@Tropic.Mag.leftMark q6 _ q7 q12
                                                               (@Tropic.Mag.rootMark q6 _))) _ q68
                                                             have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q35 _ _ (@Tropic.Mag.ofOne q6 q35 _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl))) _ q69
                                                             have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 8 q7 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                               (And.right q4))) q13 _ q70 (@Tropic.checked q6 q35 _ 35 rfl rfl)
                                                             have q73 := fun (q40 : Tropic.Cmp q6 q15 q3 q16) => have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.plus q6 q35 _ _ (@Tropic.Mag.weak q6 q35 _ q15 q16 _
                                                               (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) q12 _ (Tropic.spot_intro q6 q35 7 q12 35 rfl rfl) q57 q61 q63) _ (@Tropic.Mag.weak q6 q35 _ q15 q3 _
                                                               (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) q16 _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) q40 (@Tropic.Step.cmp_z q6 q7 q3 q8 q9) q63)) :);
                                                               have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) q9 q13 _
                                                               (Tropic.Mag.plus _ _ _ _ q41 _ q65) (@Tropic.checked q6 q35 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q71) :)
                                                             have q74 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) q73
                                                             have q75 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) q74 2
                                                             have q76 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q39) _ q75
                                                             have q78 := Tropic.spot_intro q6 q35 15 (Tropic.Step.cost q6 q24) 35 rfl rfl
                                                             let q79 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q24) q26) q10) q12
                                                             have q80 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q79)
                                                             have q81 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q80)
                                                             have q82 := Tropic.Mag.marked _ _ _ _ _ q78 (Tropic.Mag.rightMark _ _ _ _ q81)
                                                             let q83 := Scale.v q2.u
                                                             have q84 := @Iff.mp _ (¬Tropic.Cmp q6 q83 q24 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             have q85 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) _ _ q78 (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q84)
                                                               (Tropic.Mag.twoMark q6 q79)
                                                             have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q35 _ _ (@Tropic.Mag.ofOne q6 q35 _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q82 _ q85)
                                                             have q89 := Tropic.spot_intro q6 q35 29 (Slot.nu s) 35 rfl rfl
                                                             have q90 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q35 32 q32 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 14 q23 35 rfl rfl) _ _ q89 (Tropic.Op.subRow q6 (Slot.nu s) q23)
                                                             have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q35 _ (@Tropic.Lin.radd q6 q35 q31 _ (@Tropic.spot_intro q6 q35 30 q31 35 rfl rfl) q24 _
                                                               (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) q30 _ (@Tropic.spot_intro q6 q35 31 q30 35 rfl rfl) (@Tropic.Op.subRow q6 q30 q24)) 2) _ q90
                                                             have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 28 _ 35 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 29 _ 35 rfl rfl) (@Tropic.Op.subRow q6 _ q3))) _ q91
                                                             have q93 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzTimes q6 q35 _ (@Tropic.Lin.radd q6 q35 q33 _ (Tropic.spot_intro q6 q35 33 q33 35 rfl rfl) q8 _
                                                               (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) q24 _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) (@Tropic.Op.subRow q6 q24 q8)) 2)
                                                             have q94 := Tropic.Lin.rzPlus _ _ _ q92 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q93)
                                                             have q100 := Tropic.Lin.ofZero _ _ true q30 _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 34 _ 35 rfl rfl) q34 _
                                                               (@Tropic.spot_intro q6 q35 35 q34 35 rfl rfl) q30 _ (Tropic.spot_intro q6 q35 31 q30 35 rfl rfl) (@Tropic.Op.subRow q6 q30 q34)))
                                                             have q103 := fun (q101 : ¬Tropic.Good q6 true false q22) => @Iff.mp (0 < q34) (¬Tropic.Good q6 true true q34) (Tropic.Op.ltNot q6 q59 q34) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                               (@Tropic.Step.inv_good q6 q34 q22 rfl _ _) (@Tropic.Step.sign_cover q6 q22 q101))
                                                             have q104 := Iff.mp (Tropic.Step.inv_good q6 q34 q22 rfl true false) (Classical.byContradiction q103)
                                                             have q105 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q6 q35 35 q34 35 rfl rfl) q104
                                                             have q108 := fun (q106 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q30 q34)) => Iff.mp (Tropic.Op.ltNot q6 q34 q30) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                               (@Tropic.Op.leSub q6 q30 q34) (@Tropic.Step.sign_cover q6 _ q106))
                                                             have q109 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro q6 q35 34 _ 35 rfl rfl) (Classical.byContradiction q108)
                                                             have q110 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 35)) q105 (Tropic.Pack.spot (Nat.pow 35 34)) q109
                                                             have q112 := fun (q99 : ¬Tropic.Good q6 true false q30) => Tropic.Lin.finish q6 q35 true q30 false (Tropic.Pack.spot (Nat.pow 35 31)) (Tropic.spot_intro q6 q35 31 q30 35 rfl rfl)
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 34)) (Tropic.Pack.spot (Nat.pow 35 35))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 35 31))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 35)) (Tropic.Pack.spot (Nat.pow 35 34)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q110) 0
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl) q99
                                                             have q113 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q35 31 q30 35 rfl rfl) (Classical.byContradiction q112)
                                                             have q114 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 31)) q113 2
                                                             have q117 := @Iff.mp _ (Tropic.Good q6 true true q31) (Tropic.Op.leSub q6 q30 q24) (@And.left _ _ hs)
                                                             have q118 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q35 30 q31 35 rfl rfl) q117
                                                             have q119 := Tropic.Lin.times q6 q35 true q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))) q118 2
                                                             have q121 := Tropic.spot_intro q6 q35 11 (Slot.t s) 35 rfl rfl
                                                             have q124 := fun (q122 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q59 (Slot.t s)) (Slot.t_pos s)
                                                               (Tropic.Step.of_zero q6 (Slot.t s) true q122)
                                                             have q125 := Tropic.Step.prod_nz q6 (Slot.t s) q16 q21 rfl q124 q61
                                                             have q126 := Tropic.Mag.ofMul _ _ _ _ q121 _ _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 12 q21 35 rfl rfl) rfl q125
                                                             have q129 := fun (q127 : Tropic.Good q6 false false q22) => @Iff.mp (0 < q34) (¬Tropic.Good q6 true true q34) (Tropic.Op.ltNot q6 q59 q34) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                               (@Tropic.Step.inv_good q6 q34 q22 rfl _ _) (@Tropic.Step.of_zero q6 q22 _ q127))
                                                             have q130 := Tropic.Step.prod_nz q6 q21 q22 q23 (Tropic.Op.divRow q6 q21 q34) q125 q129
                                                             have q131 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 12 q21 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 13 q22 35 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q35 14 q23 35 rfl rfl) (Tropic.Op.divRow q6 q21 q34) q130
                                                             have q132 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q79 _ q126) _ (Tropic.Mag.ofUnit _ _ q79 _ q131)
                                                             have q134 := Tropic.spot_intro q6 q35 24 (Scale.v ⊥) 35 rfl rfl
                                                             have q135 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q35 25 q27 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 17 q25 35 rfl rfl) _ _ q134 (Tropic.Op.subRow q6 (Scale.v ⊥) q25)
                                                             have q136 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 23 _ 35 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q35 3 2 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 24 _ 35 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q135
                                                             have q137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q35 _ q43 _ (@Tropic.Lin.rzTimes q6 q35 _ (@Tropic.Lin.rzNeg q6 q35 _ q37) 2)) _ q136
                                                             have q138 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q137) _ q49
                                                             have q139 := Tropic.spot_intro q6 q35 23 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 35 rfl rfl
                                                             have q140 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                                                             have q142 := @Iff.mp _ (Tropic.Good q6 false false q27) (Tropic.Op.eqSub q6 (Scale.v ⊥) q25) rfl
                                                             have q143 := Tropic.Lin.ofGood q6 q35 true q16 true q27 (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.spot_intro q6 q35 25 q27 35 rfl rfl) (Tropic.Step.of_zero _ _ true q142)
                                                             have q147 := fun (q133 : ¬Tropic.Promo q6 true q16 q25) => have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q35 17 q25 35 rfl rfl) q133 :);
                                                               have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) q141 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))) q143 :);
                                                               have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q139 q140) _ q144 :);
                                                               (Tropic.Lin.finish q6 q35 true q16 true (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2)))
                                                                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 35 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot
                                                                  (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot
                                                                  (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 35 23)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))))))
                                                                  (Tropic.Lin.plus _ _ _ _ _ q138 _ q145) 1 (@Tropic.checked q6 q35 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q59 q16) (HB.ell_pos (Slot.I s))) :)
                                                             have q148 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q147)
                                                             have q149 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q35 17 q25 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) (@And.left _ _
                                                               (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q15 _ _ q148 q61) (Tropic.Mag.twoMark q6 q79)
                                                             have q150 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q35 q79 _ q85 2) _ q149
                                                             have q151 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q82 2) _ q150
                                                             have q154 := @Iff.mp _ (Tropic.Good q6 true true q28) (Tropic.Op.leSub q6 (Slot.t s) q24) (And.right (@And.right _ _ hs))
                                                             have q155 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q6 q35 26 q28 35 rfl rfl) q154
                                                             have q159 := fun (q152 : ¬Tropic.Promo q6 true (Slot.t s) q24) => have q153 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) q152 :);
                                                               have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) q153 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))) q155 :);
                                                               have q157 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q35 _ _ _ (@Tropic.Lin.radd q6 q35 q28 _ (@Tropic.spot_intro q6 q35 26 q28 35 rfl rfl) q24 _
                                                               (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) _ _ q121 (@Tropic.Op.subRow q6 _ q24))) _ q156 :);
                                                               (Tropic.Lin.finish q6 q35 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 35 11)) q121 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26))
                                                                  (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))))) q157 0 (@Tropic.checked q6 q35 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q59 (Slot.t s)) (Slot.t_pos s)) :)
                                                             have q160 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q159)
                                                             have q161 := Tropic.Mag.weak _ _ _ q15 _ _ q121 _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) q160 q124 (Tropic.Mag.twoMark q6 q79)
                                                             have q166 := @Iff.mp _ (Tropic.Good q6 true true q29) (Tropic.Op.leSub q6 q22 q24) (And.left (@And.right _ _ hs))
                                                             have q167 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q6 q35 27 q29 35 rfl rfl) q166
                                                             have q172 := fun (q170 : Tropic.Good q6 true true q22) => @Iff.mp (0 < q34) (¬Tropic.Good q6 true true q34) (Tropic.Op.ltNot q6 q59 q34) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                               (@Tropic.Step.inv_good q6 q34 q22 rfl _ _) q170)
                                                             have q174 := fun (q164 : ¬Tropic.Cmp q6 q15 q22 q24) => have q165 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) q164 :);
                                                               have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) q165 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27))) q167 :);
                                                               have q169 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q35 _ q22 _ (@Tropic.Lin.radd q6 q35 q29 _ (@Tropic.spot_intro q6 q35 27 q29 35 rfl rfl) q24 _
                                                               (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) q22 _ (Tropic.spot_intro q6 q35 13 q22 35 rfl rfl) (@Tropic.Op.subRow q6 q22 q24))) _ q168 :);
                                                               (Tropic.Lin.finish q6 q35 true q22 true (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro q6 q35 13 q22 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27))))) q169 0 (@Tropic.checked q6 q35 _ 35 rfl rfl) q172 :)
                                                             have q175 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 13 q22 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) (Classical.byContradiction q174) q129
                                                               (Tropic.Mag.twoMark q6 q79)
                                                             have q180 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q26 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             have q181 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl)
                                                             have q182 := Tropic.spot_intro q6 q35 19 (Tropic.Step.cost q6 q26) 35 rfl rfl
                                                             have q183 := Tropic.Mag.marked _ _ _ _ _ q182 (@Tropic.Mag.rightMark q6 q79 _ q26 (Tropic.Mag.leftMark _ _ _ _ q80))
                                                             have q184 := @Iff.mp _ (¬Tropic.Cmp q6 q83 q26 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q185 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q35 18 q26 35 rfl rfl) _ _ q182 (Tropic.Step.cost_lb q6 q26) (Tropic.Step.cmp_z _ _ _ _ q184)
                                                               (Tropic.Mag.twoMark q6 q79)
                                                             have q186 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q79 _ q181) _ (Tropic.Mag.plus _ _ _ _ q183 _ q185)
                                                             have q187 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 18 q26 35 rfl rfl) q180 q13 _ q186
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl)
                                                             have q188 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q10 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q189 := Tropic.spot_intro q6 q35 21 (Tropic.Step.cost q6 q10) 35 rfl rfl
                                                             have q190 := Tropic.Mag.marked _ _ _ _ _ q189 (@Tropic.Mag.rightMark q6 q79 _ q10 q80)
                                                             have q191 := @Iff.mp _ (¬Tropic.Cmp q6 q83 q10 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                             have q192 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q35 20 q10 35 rfl rfl) _ _ q189 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q191)
                                                               (Tropic.Mag.twoMark q6 q79)
                                                             have q193 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q79 _ q181) _ (Tropic.Mag.plus _ _ _ _ q190 _ q192)
                                                             have q194 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 20 q10 35 rfl rfl) q188 q13 _ q193
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl)
                                                             have q197 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q79 _ q181) _ (@Tropic.Mag.plus q6 q35 q79 _ (@Tropic.Mag.marked q6 q35 q79 q7 _
                                                               (@Tropic.spot_intro q6 q35 9 _ 35 rfl rfl) (@Tropic.Mag.leftMark q6 q79 q7 q24 q81)) _ (@Tropic.Mag.weak q6 q35 q79 q15 q7 _ (Tropic.spot_intro q6 q35 8 q7 35 rfl rfl) _ _
                                                               (@Tropic.spot_intro q6 q35 9 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Mag.twoMark q6 q79)))
                                                             have q198 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 8 q7 35 rfl rfl) q67 q13 _ q197
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl)
                                                             have q203 := @Iff.mp _ (Tropic.Good q6 true true q32) (Tropic.Op.leSub q6 (Slot.nu s) q23) (And.right (Slot.nu_bounds s))
                                                             have q204 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q35 32 q32 35 rfl rfl) q203
                                                             have q217 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 q33 _ (Tropic.spot_intro q6 q35 33 q33 35 rfl rfl) q8 _
                                                               (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) q24 _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) (@Tropic.Op.subRow q6 q24 q8))) _ (@Tropic.Lin.rzNeg q6 q35 _ q37)
                                                             have q222 := fun (q220 : ¬Tropic.Good q6 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q59 q16) (HB.ell_pos (Slot.I s))
                                                               (Tropic.Step.sign_cover _ _ q220)
                                                             have q223 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) (Classical.byContradiction q222)
                                                             have q224 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) (Classical.byContradiction q47)
                                                             have q225 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 5)) q223 (Tropic.Pack.spot (Nat.pow 35 2)) q224
                                                             have q228 := fun (q226 : Tropic.Good q6 true true q33) => @Iff.mp (1 < q24) _ (Tropic.Op.ltNot q6 q8 q24) (@And.left _ _ (@gaps_slotCap z)) (@Iff.mpr _ _
                                                               (@Tropic.Op.leSub q6 q24 q8) q226)
                                                             have q230 := fun (q216 : ¬Tropic.Cmp q6 q15 q33 q24) => have q218 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) q216 :);
                                                               have q219 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q217) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) q218 :);
                                                               (Tropic.Lin.finish q6 q35 true q33 true (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.spot_intro q6 q35 33 q33 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 35 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 35 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot
                                                                  (Nat.pow 35 2)))) (Tropic.Lin.plus _ _ _ _ _ q219 _ q225) 0 (@Tropic.checked q6 q35 _ 35 rfl rfl) q228 :)
                                                             have q234 := fun (q231 : Tropic.Good q6 false false q33) => have q232 := (@Iff.mpr _ (Tropic.Good q6 true true q33) (Tropic.Op.leSub q6 q24 q8)
                                                               (Tropic.Step.of_zero _ _ true q231) :); (@Iff.mp (1 < q24) _ (Tropic.Op.ltNot q6 q8 q24) (And.left (gaps_slotCap z)) q232 :)
                                                             have q235 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 33 q33 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) (Classical.byContradiction q230) q234
                                                               (Tropic.Mag.twoMark q6 q79)
                                                             have q252 := fun (q250 : Tropic.Good q6 true true q17) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q6 q16 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q16) q250)
                                                             have q254 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) (Classical.byContradiction q222)
                                                             have q257 := Tropic.checked q6 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot
                                                               (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot
                                                               (Nat.pow 35 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) 1))) 35 rfl rfl
                                                             have q259 := fun (q249 : ¬Tropic.Cmp q6 q15 q17 q8) => have q253 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) q249 :);
                                                               have q255 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q253 (Tropic.Pack.spot (Nat.pow 35 5)) q254 :);
                                                               have q256 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q35 _ q17 _ (@Tropic.Lin.rzNeg q6 q35 _ q37)) _ q255 :);
                                                               (Tropic.Lin.finish q6 q35 true q17 true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot (Nat.pow 35 5)))) q256 0 q257 q252 :)
                                                             have q263 := fun (q260 : Tropic.Good q6 false false q17) => have q261 := (@Iff.mpr _ (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q8 q16)
                                                               (Tropic.Step.of_zero _ _ true q260) :); (@Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q6 q16 q8) (Slot.ell_lt s) q261 :)
                                                             have q264 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) (Classical.byContradiction q259) q263
                                                               (Tropic.Mag.twoMark q6 q7)
                                                             have q266 := fun (q1 : ¬Slot.nu s ≤ q3) => have q97 := (fun (q95 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (Slot.nu s) q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3)
                                                               (@Tropic.Step.sign_cover q6 _ q95)) :); have q98 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q6 q35 28 _ 35 rfl rfl) (Classical.byContradiction q97) :);
                                                               have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 28)) q98 _ q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q94) _ q115 :);
                                                               have q241 := (fun (q77 : Tropic.Cmp q6 q15 q3 q19) => have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q35 4 q19 35 rfl rfl) q77 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q79) :); have q162 := (Tropic.Step.cmp_link _ _ _ _ q77
                                                               (Tropic.Step.cmp_z _ _ _ _ q9) :); have q200 := (fun (q120 : Tropic.Cmp q6 q15 q19 q23) => have q163 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q6 q35 4 q19 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 14 q23 35 rfl rfl) q120 q162 (Tropic.Mag.twoMark q6 q79) :);
                                                               have q176 := (Tropic.Mag.plus _ _ _ _ q161 _ (Tropic.Mag.plus _ _ _ _ q163 _ q175) :); have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q35 q79 _
                                                               (@Tropic.Mag.weak q6 q35 q79 q15 q16 _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) q25 _ (Tropic.spot_intro q6 q35 17 q25 35 rfl rfl) q148 q61
                                                               (Tropic.Mag.twoMark q6 q79)) _ q87) _ q176 :); have q178 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q151) _ q177 :);
                                                               have q179 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) q9 q13 _ q178
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl) :); have q195 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q179 q187) q194 :); have q196 := (Tropic.Mag.joinOut _ _ _ _ q195
                                                               (@Tropic.Mag.forceOut q6 q35 q79 q10 q8 _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 22 _ 35 rfl rfl) q11 q13 _
                                                               (@Tropic.Mag.weak q6 q35 q79 q12 _ _ (@Tropic.spot_intro q6 q35 22 _ 35 rfl rfl) q8 _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) (@And.left _ _ q4)
                                                               (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q6 q79 _ q12 (Tropic.Mag.rootMark q6 q79))) (@Tropic.checked q6 q35 _ 35 rfl rfl)) :); (Tropic.Mag.finish _ _
                                                               (Tropic.Mag.joinOut _ _ _ _ q196 q198) :) :); have q201 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q35 14 q23 35 rfl rfl) q200 :);
                                                               have q202 := (Tropic.Lin.plus _ _ _ _ _ q119 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) q201 :); have q212 := (fun (q209 : Tropic.Good q6 true false q19) =>
                                                               have q210 := (Tropic.Step.sign_zero _ _ q209 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q3) (@Scale.two_le _)) :); (Tropic.Step.cmp_link _ _ _ _ q77
                                                               (Tropic.Step.cmp_z _ _ _ _ q9) q210 :) :); have q214 := (fun (q88 : ¬Tropic.Cmp q6 q15 q19 q33) => have q205 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                               (Tropic.spot_intro q6 q35 33 q33 35 rfl rfl) q88 :); have q206 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))) q205 2 :);
                                                               have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 32))) q204 _ q206 :); have q208 := (Tropic.Lin.plus _ _ _ _ _ q116 _
                                                               (Tropic.Lin.plus _ _ _ _ _ q202 _ q207) :); (Tropic.Lin.finish q6 q35 true q19 false (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q6 q35 4 q19 35 rfl rfl)
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 28))
                                                               (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 35 30)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 35 32)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.times (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) 2)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 35 28)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 31)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 35 30))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 32)))
                                                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))) 2)))) q208 0 (@Tropic.checked q6 q35 _ 35 rfl rfl) q212 :) :); have q215 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q6 q35 4 q19 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 33 q33 35 rfl rfl) (Classical.byContradiction q214) q162 (Tropic.Mag.twoMark q6 q79) :);
                                                               have q236 := (Tropic.Mag.plus _ _ _ _ q87 _ (Tropic.Mag.plus _ _ _ _ q215 _ q235) :); have q237 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q86 _ q236) (@Tropic.checked q6 q35 _ 35 rfl rfl) :);
                                                               have q238 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q237 q187) q194 :); have q239 := (Tropic.Mag.joinOut _ _ _ _ q238 (@Tropic.Mag.forceOut q6 q35 q79 q10 q8 _
                                                               (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 22 _ 35 rfl rfl) q11 q13 _ (@Tropic.Mag.weak q6 q35 q79 q12 _ _
                                                               (@Tropic.spot_intro q6 q35 22 _ 35 rfl rfl) q8 _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) (@And.left _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                               (@Tropic.Mag.rightMark q6 q79 _ q12 (Tropic.Mag.rootMark q6 q79))) (@Tropic.checked q6 q35 _ 35 rfl rfl)) :); (Tropic.Mag.finish _ _
                                                               (Tropic.Mag.joinOut _ _ _ _ q239 q198) :) :); have q242 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q35 4 q19 35 rfl rfl) q241 :); have q247 := (fun
                                                               (q14 : ¬Tropic.Cmp q6 q15 q3 q17) => have q243 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) q14 :);
                                                               have q244 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) q243 2 :); have q245 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                               (Nat.pow 35 4)) q242 _ q244 :); (Tropic.Lin.finish q6 q35 false q3 true (Tropic.Pack.spot (Nat.pow 35 1)) (@Tropic.spot_intro q6 _ 1 q3 35 rfl rfl) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 35 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot
                                                               (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
                                                               (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) 2))
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) 2))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q245) 0
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q9) :) :); have q248 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) (Classical.byContradiction q247) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q7) :);
                                                               have q265 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 35 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q248 _ q264)
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q265 :)
                                                             exact Classical.byContradiction q266)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                             let q5 := Slot.mu t / Slot.b t
                                                             let q6 := HB.b (Slot.I t)
                                                             let q8 := Tropic.Step.zero q4
                                                             have q10 := fun (q7 : ¬Tropic.Good q4 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q4 true true (Slot.t t)) (Tropic.Op.ltNot q4 q8 (Slot.t t)) (Slot.t_pos t)
                                                               (Tropic.Step.sign_cover _ _ q7)
                                                             have q13 := fun (q11 : ¬Tropic.Good q4 true false (HB.ell (Slot.I t))) => @Iff.mp (0 < HB.ell (Slot.I t)) (¬Tropic.Good q4 true true (HB.ell (Slot.I t))) (Tropic.Op.ltNot q4 q8
                                                               (HB.ell (Slot.I t))) (HB.ell_pos (Slot.I t)) (Tropic.Step.sign_cover _ _ q11)
                                                             have q14 := Tropic.Step.prod_sign q4 (Slot.t t) (HB.ell (Slot.I t)) (Slot.t t * Slot.ell t) rfl false false (Classical.byContradiction q10) (Classical.byContradiction q13)
                                                             let q15 := Tropic.Op.inv q4 q6
                                                             let q17 := HB.a (Slot.I t)
                                                             let q18 := Tropic.Op.sub q4 q5 (Slot.nu t)
                                                             let q19 := Tropic.Op.sub q4 q6 q17
                                                             let q20 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q18) (Tropic.fork q4 1 (fun h => Slot.nu t) fun h => q5)) (Tropic.fork q4 3
                                                               (fun h => q19) (Tropic.fork q4 4 (fun h => q17) fun h => q6)) }
                                                             have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q20 3 q19 7 rfl rfl) _ _ (Tropic.spot_intro q4 q20 4 q17 7 rfl rfl) _ _ (Tropic.spot_intro q4 q20 5 q6 7 rfl rfl)
                                                               (Tropic.Op.subRow q4 q6 q17)
                                                             have q22 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q21)
                                                             have q23 := Tropic.Step.inv_good q4 q17 ((Slot.a t)⁻¹) rfl true false
                                                             have q26 := fun (q24 : ¬Tropic.Good q4 true false (Slot.a t)⁻¹) => @Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 q8 q17) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                               (@Tropic.Step.inv_good q4 q17 _ rfl _ _) (@Tropic.Step.sign_cover q4 _ q24))
                                                             have q27 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q20 4 q17 7 rfl rfl) (Iff.mp q23 (Classical.byContradiction q26))
                                                             have q30 := fun (q28 : ¬Tropic.Good q4 true false q19) => Iff.mp (Tropic.Op.ltNot q4 q17 q6) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 q17)
                                                               (@Tropic.Step.sign_cover q4 q19 q28))
                                                             have q31 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q20 3 q19 7 rfl rfl) (Classical.byContradiction q30)
                                                             have q32 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 4)) q27 (Tropic.Pack.spot (Nat.pow 7 3)) q31
                                                             have q34 := fun (q16 : ¬Tropic.Good q4 true false q6) => Tropic.Lin.finish q4 q20 true q6 false (Tropic.Pack.spot (Nat.pow 7 5)) (@Tropic.spot_intro q4 _ 5 q6 7 rfl rfl)
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 7 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q32) 0
                                                               (@Tropic.checked q4 q20 _ 7 rfl rfl) q16
                                                             have q35 := Iff.mpr (Tropic.Step.inv_good q4 q6 q15 rfl true false) (Classical.byContradiction q34)
                                                             have q36 := Tropic.Step.prod_sign q4 (Slot.t t * Slot.ell t) q15 q5 (Tropic.Op.divRow q4 (Slot.t t * Slot.ell t) q6) false false q14 q35
                                                             have q37 := fun (q2 : Tropic.Promo q4 false (Slot.nu t) q5) => Tropic.Step.promo_sign _ _ _ _ q2 q36
                                                             have q38 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 2 q5 7 rfl rfl) q37
                                                             have q39 := @Iff.mp _ (Tropic.Good q4 true true q18) (Tropic.Op.leSub q4 q5 (Slot.nu t)) (And.left (Slot.nu_bounds t))
                                                             have q40 := Tropic.Lin.ofGood _ _ _ (Slot.nu t) _ _ _ (Tropic.spot_intro q4 q20 0 q18 7 rfl rfl) q39
                                                             have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q40
                                                             have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q20 0 q18 7 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 (Slot.nu t) 7 rfl rfl) _ _ (Tropic.spot_intro q4 q20 2 q5 7 rfl rfl)
                                                               (Tropic.Op.subRow q4 q5 (Slot.nu t))
                                                             have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Slot.nu t) _ q42) _ q41
                                                             have q45 := fun (q1 : ¬0 ≤ Slot.nu t) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ q43 0 (@Tropic.checked q4 q20 _ 7 rfl rfl) q1
                                                             exact Classical.byContradiction q45)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := z.toSettings
                                                             let q3 := Scale.v q2.G
                                                             have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                             let q7 := Scale.v q2.h
                                                             let q8 := Tropic.Step.one q6
                                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3 q8) (@Iff.refl _) (And.right (And.right q4))
                                                             let q10 := Scale.v (d z)
                                                             have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                             let q12 := Scale.v q2.r
                                                             have q13 := Tropic.Step.cmp_link q6 q12 q2.bar q8 (@And.left _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                             let q15 := Tropic.Step.two q6
                                                             let q16 := HB.ell (Slot.I t)
                                                             let q17 := Tropic.Op.sub q6 q8 q16
                                                             have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q19 := Tropic.Op.sub q6 2 q3
                                                             let q20 := Tropic.Op.sub q6 2 q12
                                                             let q21 := Slot.t t * Slot.ell t
                                                             let q22 := (Slot.a t)⁻¹
                                                             let q23 := Slot.mu t / Slot.a t
                                                             let q24 := slotCap z
                                                             let q25 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                                             let q26 := floorWide z
                                                             let q27 := Tropic.Op.sub q6 (Scale.v ⊥) q25
                                                             let q28 := Tropic.Op.sub q6 (Slot.t t) q24
                                                             let q29 := Tropic.Op.sub q6 q22 q24
                                                             let q30 := HB.b (Slot.I t)
                                                             let q31 := Tropic.Op.sub q6 q30 q24
                                                             let q32 := Tropic.Op.sub q6 (Slot.nu t) q23
                                                             let q33 := Tropic.Op.sub q6 q24 q8
                                                             let q34 := HB.a (Slot.I t)
                                                             let q35 : (Tropic.Basis q6) := { base := 35, env := Tropic.fork q6 17 (Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3)
                                                                                                (Tropic.fork q6 2 (fun h => q17) fun h => 2)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q19) fun h => q16) (Tropic.fork q6 6 (fun h =>
                                                                                                Tropic.Step.cost q6 q12) (Tropic.fork q6 7 (fun h => q12) fun h => q7)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                                                                                Tropic.Step.cost q6 q7) fun h => q20) (Tropic.fork q6 11 (fun h => Slot.t t) fun h => q21)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => q22)
                                                                                                fun h => q23) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 q24) (Tropic.fork q6 16 (fun h => q24) fun h => q25))))) (Tropic.fork q6 26
                                                               (Tropic.fork q6 21 (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => q26) fun h => Tropic.Step.cost q6 q26) (Tropic.fork q6 20 (fun h => q10) fun h => Tropic.Step.cost q6 q10))
                                                               (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q2.bar) fun h => Tropic.Op.sub q6 (Scale.v ⊥) 2) (Tropic.fork q6 24 (fun h => Scale.v ⊥) (Tropic.fork q6 25 (fun h => q27)
                                                               fun h => q28)))) (Tropic.fork q6 30 (Tropic.fork q6 28 (Tropic.fork q6 27 (fun h => q29) fun h => Tropic.Op.sub q6 (Slot.nu t) q3) (Tropic.fork q6 29 (fun h => Slot.nu t)
                                                               fun h => q31)) (Tropic.fork q6 32 (Tropic.fork q6 31 (fun h => q30) fun h => q32) (Tropic.fork q6 33 (fun h => q33) (Tropic.fork q6 34 (fun h => Tropic.Op.sub q6 q30 q34)
                                                               fun h => q34))))) }
                                                             have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q35 4 q19 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 3 2 35 rfl rfl)
                                                               (Tropic.Op.subRow q6 2 q3)
                                                             have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl)
                                                               (Tropic.Op.subRow q6 q8 q16)
                                                             have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) _ (Tropic.Lin.rzTimes _ _ _ q37 2)
                                                             have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 35 rfl rfl) q8 _
                                                               (@Tropic.spot_intro q6 _ 0 q8 35 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _ q38
                                                             have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q35 _ _ (@Tropic.Mag.ofOne q6 q35 _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl))) _ (@Tropic.Mag.marked q6 q35 _ q12 _
                                                               (@Tropic.spot_intro q6 q35 6 _ 35 rfl rfl) (@Tropic.Mag.rightMark q6 _ q7 q12 (@Tropic.Mag.rootMark q6 _)))
                                                             have q43 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q35 3 2 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                                             have q44 := Tropic.Lin.rzPlus _ _ _ q43 _ (@Tropic.Lin.rzPlus q6 q35 _ (@Tropic.Lin.rzTimes q6 q35 _ (@Tropic.Lin.rzNeg q6 q35 _ q37) 2) _ (@Tropic.Lin.radd q6 q35 q20 _
                                                               (@Tropic.spot_intro q6 q35 10 q20 35 rfl rfl) q12 _ (Tropic.spot_intro q6 q35 7 q12 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 3 2 35 rfl rfl) (@Tropic.Op.subRow q6 _ q12)))
                                                             have q47 := fun (q45 : ¬Tropic.Good q6 true false q17) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q6 q16 q8) (Slot.ell_lt t) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q16)
                                                               (@Tropic.Step.sign_cover q6 q17 q45))
                                                             have q48 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) (Classical.byContradiction q47)
                                                             have q49 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 2)) q48 2
                                                             have q50 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q44) _ q49
                                                             have q52 := @Iff.mp _ (Tropic.Good q6 true true q20) (Tropic.Op.leSub q6 2 q12) (Scale.two_le q2.r)
                                                             have q53 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q35 10 q20 35 rfl rfl) q52
                                                             have q56 := fun (q42 : ¬Tropic.Promo q6 true q16 q12) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q35 7 q12 35 rfl rfl) q42 :);
                                                               have q54 := (Tropic.Lin.plus q6 q35 true q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) q53 :);
                                                               (Tropic.Lin.finish q6 q35 true q16 true (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 35 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 35 3)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q54) 1 (@Tropic.checked q6 q35 _ 35 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q16)
                                                               (@HB.ell_pos _)) :)
                                                             have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
                                                             let q59 := Tropic.Step.zero q6
                                                             have q61 := fun (q58 : Tropic.Good q6 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q59 q16) (HB.ell_pos (Slot.I t))
                                                               (Tropic.Step.of_zero q6 q16 true q58)
                                                             have q62 := Tropic.spot_intro q6 q35 6 (Tropic.Step.cost q6 q12) 35 rfl rfl
                                                             have q63 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q7 q12)
                                                             have q64 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q35 7 q12 35 rfl rfl) _ _ q62 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_link _ q15 _ _ q57 q61) q63
                                                             have q67 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q7 q8) (@Iff.refl _) (@And.left _ _ (And.right q4))
                                                             have q68 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q35 8 q7 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 9 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q7)
                                                               (Tropic.Step.cmp_z _ _ _ _ q67) q63
                                                             have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q35 _ q7 _ (@Tropic.spot_intro q6 q35 9 _ 35 rfl rfl) (@Tropic.Mag.leftMark q6 _ q7 q12
                                                               (@Tropic.Mag.rootMark q6 _))) _ q68
                                                             have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q35 _ _ (@Tropic.Mag.ofOne q6 q35 _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl))) _ q69
                                                             have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 8 q7 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                               (And.right q4))) q13 _ q70 (@Tropic.checked q6 q35 _ 35 rfl rfl)
                                                             have q73 := fun (q40 : Tropic.Cmp q6 q15 q3 q16) => have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.plus q6 q35 _ _ (@Tropic.Mag.weak q6 q35 _ q15 q16 _
                                                               (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) q12 _ (Tropic.spot_intro q6 q35 7 q12 35 rfl rfl) q57 q61 q63) _ (@Tropic.Mag.weak q6 q35 _ q15 q3 _
                                                               (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) q16 _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) q40 (@Tropic.Step.cmp_z q6 q7 q3 q8 q9) q63)) :);
                                                               have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) q9 q13 _
                                                               (Tropic.Mag.plus _ _ _ _ q41 _ q65) (@Tropic.checked q6 q35 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q71) :)
                                                             have q74 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) q73
                                                             have q75 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) q74 2
                                                             have q76 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q39) _ q75
                                                             have q78 := Tropic.spot_intro q6 q35 15 (Tropic.Step.cost q6 q24) 35 rfl rfl
                                                             let q79 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q24) q26) q10) q12
                                                             have q80 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q79)
                                                             have q81 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q80)
                                                             have q82 := Tropic.Mag.marked _ _ _ _ _ q78 (Tropic.Mag.rightMark _ _ _ _ q81)
                                                             let q83 := Scale.v q2.u
                                                             have q84 := @Iff.mp _ (¬Tropic.Cmp q6 q83 q24 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             have q85 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) _ _ q78 (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q84)
                                                               (Tropic.Mag.twoMark q6 q79)
                                                             have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q35 _ _ (@Tropic.Mag.ofOne q6 q35 _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q82 _ q85)
                                                             have q89 := Tropic.spot_intro q6 q35 29 (Slot.nu t) 35 rfl rfl
                                                             have q90 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q35 32 q32 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 14 q23 35 rfl rfl) _ _ q89 (Tropic.Op.subRow q6 (Slot.nu t) q23)
                                                             have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q35 _ (@Tropic.Lin.radd q6 q35 q31 _ (@Tropic.spot_intro q6 q35 30 q31 35 rfl rfl) q24 _
                                                               (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) q30 _ (@Tropic.spot_intro q6 q35 31 q30 35 rfl rfl) (@Tropic.Op.subRow q6 q30 q24)) 2) _ q90
                                                             have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 28 _ 35 rfl rfl) q3 _
                                                               (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 29 _ 35 rfl rfl) (@Tropic.Op.subRow q6 _ q3))) _ q91
                                                             have q93 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzTimes q6 q35 _ (@Tropic.Lin.radd q6 q35 q33 _ (Tropic.spot_intro q6 q35 33 q33 35 rfl rfl) q8 _
                                                               (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) q24 _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) (@Tropic.Op.subRow q6 q24 q8)) 2)
                                                             have q94 := Tropic.Lin.rzPlus _ _ _ q92 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q93)
                                                             have q100 := Tropic.Lin.ofZero _ _ true q30 _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 34 _ 35 rfl rfl) q34 _
                                                               (@Tropic.spot_intro q6 q35 35 q34 35 rfl rfl) q30 _ (Tropic.spot_intro q6 q35 31 q30 35 rfl rfl) (@Tropic.Op.subRow q6 q30 q34)))
                                                             have q103 := fun (q101 : ¬Tropic.Good q6 true false q22) => @Iff.mp (0 < q34) (¬Tropic.Good q6 true true q34) (Tropic.Op.ltNot q6 q59 q34) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                               (@Tropic.Step.inv_good q6 q34 q22 rfl _ _) (@Tropic.Step.sign_cover q6 q22 q101))
                                                             have q104 := Iff.mp (Tropic.Step.inv_good q6 q34 q22 rfl true false) (Classical.byContradiction q103)
                                                             have q105 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q6 q35 35 q34 35 rfl rfl) q104
                                                             have q108 := fun (q106 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q30 q34)) => Iff.mp (Tropic.Op.ltNot q6 q34 q30) (HB.lt (Slot.I t)) (@Iff.mpr _ _
                                                               (@Tropic.Op.leSub q6 q30 q34) (@Tropic.Step.sign_cover q6 _ q106))
                                                             have q109 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro q6 q35 34 _ 35 rfl rfl) (Classical.byContradiction q108)
                                                             have q110 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 35)) q105 (Tropic.Pack.spot (Nat.pow 35 34)) q109
                                                             have q112 := fun (q99 : ¬Tropic.Good q6 true false q30) => Tropic.Lin.finish q6 q35 true q30 false (Tropic.Pack.spot (Nat.pow 35 31)) (Tropic.spot_intro q6 q35 31 q30 35 rfl rfl)
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 34)) (Tropic.Pack.spot (Nat.pow 35 35))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 35 31))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 35)) (Tropic.Pack.spot (Nat.pow 35 34)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q110) 0
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl) q99
                                                             have q113 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q35 31 q30 35 rfl rfl) (Classical.byContradiction q112)
                                                             have q114 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 31)) q113 2
                                                             have q117 := @Iff.mp _ (Tropic.Good q6 true true q31) (Tropic.Op.leSub q6 q30 q24) (@And.left _ _ ht)
                                                             have q118 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q35 30 q31 35 rfl rfl) q117
                                                             have q119 := Tropic.Lin.times q6 q35 true q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))) q118 2
                                                             have q121 := Tropic.spot_intro q6 q35 11 (Slot.t t) 35 rfl rfl
                                                             have q124 := fun (q122 : Tropic.Good q6 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) (Tropic.Op.ltNot q6 q59 (Slot.t t)) (Slot.t_pos t)
                                                               (Tropic.Step.of_zero q6 (Slot.t t) true q122)
                                                             have q125 := Tropic.Step.prod_nz q6 (Slot.t t) q16 q21 rfl q124 q61
                                                             have q126 := Tropic.Mag.ofMul _ _ _ _ q121 _ _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 12 q21 35 rfl rfl) rfl q125
                                                             have q129 := fun (q127 : Tropic.Good q6 false false q22) => @Iff.mp (0 < q34) (¬Tropic.Good q6 true true q34) (Tropic.Op.ltNot q6 q59 q34) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                               (@Tropic.Step.inv_good q6 q34 q22 rfl _ _) (@Tropic.Step.of_zero q6 q22 _ q127))
                                                             have q130 := Tropic.Step.prod_nz q6 q21 q22 q23 (Tropic.Op.divRow q6 q21 q34) q125 q129
                                                             have q131 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 12 q21 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 13 q22 35 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q35 14 q23 35 rfl rfl) (Tropic.Op.divRow q6 q21 q34) q130
                                                             have q132 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q79 _ q126) _ (Tropic.Mag.ofUnit _ _ q79 _ q131)
                                                             have q134 := Tropic.spot_intro q6 q35 24 (Scale.v ⊥) 35 rfl rfl
                                                             have q135 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q35 25 q27 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 17 q25 35 rfl rfl) _ _ q134 (Tropic.Op.subRow q6 (Scale.v ⊥) q25)
                                                             have q136 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 23 _ 35 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q35 3 2 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 24 _ 35 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q135
                                                             have q137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q35 _ q43 _ (@Tropic.Lin.rzTimes q6 q35 _ (@Tropic.Lin.rzNeg q6 q35 _ q37) 2)) _ q136
                                                             have q138 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q137) _ q49
                                                             have q139 := Tropic.spot_intro q6 q35 23 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 35 rfl rfl
                                                             have q140 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                                                             have q142 := @Iff.mp _ (Tropic.Good q6 false false q27) (Tropic.Op.eqSub q6 (Scale.v ⊥) q25) rfl
                                                             have q143 := Tropic.Lin.ofGood q6 q35 true q16 true q27 (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.spot_intro q6 q35 25 q27 35 rfl rfl) (Tropic.Step.of_zero _ _ true q142)
                                                             have q147 := fun (q133 : ¬Tropic.Promo q6 true q16 q25) => have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q35 17 q25 35 rfl rfl) q133 :);
                                                               have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) q141 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))) q143 :);
                                                               have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q139 q140) _ q144 :);
                                                               (Tropic.Lin.finish q6 q35 true q16 true (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2)))
                                                                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 35 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot
                                                                  (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot
                                                                  (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 35 23)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))))))
                                                                  (Tropic.Lin.plus _ _ _ _ _ q138 _ q145) 1 (@Tropic.checked q6 q35 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q59 q16) (HB.ell_pos (Slot.I t))) :)
                                                             have q148 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q147)
                                                             have q149 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q35 17 q25 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) (@And.left _ _
                                                               (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q15 _ _ q148 q61) (Tropic.Mag.twoMark q6 q79)
                                                             have q150 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q35 q79 _ q85 2) _ q149
                                                             have q151 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q82 2) _ q150
                                                             have q154 := @Iff.mp _ (Tropic.Good q6 true true q28) (Tropic.Op.leSub q6 (Slot.t t) q24) (And.right (@And.right _ _ ht))
                                                             have q155 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (Tropic.spot_intro q6 q35 26 q28 35 rfl rfl) q154
                                                             have q159 := fun (q152 : ¬Tropic.Promo q6 true (Slot.t t) q24) => have q153 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) q152 :);
                                                               have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) q153 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))) q155 :);
                                                               have q157 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q35 _ _ _ (@Tropic.Lin.radd q6 q35 q28 _ (@Tropic.spot_intro q6 q35 26 q28 35 rfl rfl) q24 _
                                                               (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) _ _ q121 (@Tropic.Op.subRow q6 _ q24))) _ q156 :);
                                                               (Tropic.Lin.finish q6 q35 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 35 11)) q121 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26))
                                                                  (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))))) q157 0 (@Tropic.checked q6 q35 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q59 (Slot.t t)) (Slot.t_pos t)) :)
                                                             have q160 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q159)
                                                             have q161 := Tropic.Mag.weak _ _ _ q15 _ _ q121 _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) q160 q124 (Tropic.Mag.twoMark q6 q79)
                                                             have q166 := @Iff.mp _ (Tropic.Good q6 true true q29) (Tropic.Op.leSub q6 q22 q24) (And.left (@And.right _ _ ht))
                                                             have q167 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q6 q35 27 q29 35 rfl rfl) q166
                                                             have q172 := fun (q170 : Tropic.Good q6 true true q22) => @Iff.mp (0 < q34) (¬Tropic.Good q6 true true q34) (Tropic.Op.ltNot q6 q59 q34) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                               (@Tropic.Step.inv_good q6 q34 q22 rfl _ _) q170)
                                                             have q174 := fun (q164 : ¬Tropic.Cmp q6 q15 q22 q24) => have q165 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) q164 :);
                                                               have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) q165 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27))) q167 :);
                                                               have q169 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q35 _ q22 _ (@Tropic.Lin.radd q6 q35 q29 _ (@Tropic.spot_intro q6 q35 27 q29 35 rfl rfl) q24 _
                                                               (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) q22 _ (Tropic.spot_intro q6 q35 13 q22 35 rfl rfl) (@Tropic.Op.subRow q6 q22 q24))) _ q168 :);
                                                               (Tropic.Lin.finish q6 q35 true q22 true (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro q6 q35 13 q22 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27))))) q169 0 (@Tropic.checked q6 q35 _ 35 rfl rfl) q172 :)
                                                             have q175 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 13 q22 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) (Classical.byContradiction q174) q129
                                                               (Tropic.Mag.twoMark q6 q79)
                                                             have q180 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q26 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                             have q181 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl)
                                                             have q182 := Tropic.spot_intro q6 q35 19 (Tropic.Step.cost q6 q26) 35 rfl rfl
                                                             have q183 := Tropic.Mag.marked _ _ _ _ _ q182 (@Tropic.Mag.rightMark q6 q79 _ q26 (Tropic.Mag.leftMark _ _ _ _ q80))
                                                             have q184 := @Iff.mp _ (¬Tropic.Cmp q6 q83 q26 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q185 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q35 18 q26 35 rfl rfl) _ _ q182 (Tropic.Step.cost_lb q6 q26) (Tropic.Step.cmp_z _ _ _ _ q184)
                                                               (Tropic.Mag.twoMark q6 q79)
                                                             have q186 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q79 _ q181) _ (Tropic.Mag.plus _ _ _ _ q183 _ q185)
                                                             have q187 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 18 q26 35 rfl rfl) q180 q13 _ q186
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl)
                                                             have q188 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q10 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                             have q189 := Tropic.spot_intro q6 q35 21 (Tropic.Step.cost q6 q10) 35 rfl rfl
                                                             have q190 := Tropic.Mag.marked _ _ _ _ _ q189 (@Tropic.Mag.rightMark q6 q79 _ q10 q80)
                                                             have q191 := @Iff.mp _ (¬Tropic.Cmp q6 q83 q10 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                             have q192 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q6 q35 20 q10 35 rfl rfl) _ _ q189 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q191)
                                                               (Tropic.Mag.twoMark q6 q79)
                                                             have q193 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q79 _ q181) _ (Tropic.Mag.plus _ _ _ _ q190 _ q192)
                                                             have q194 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 20 q10 35 rfl rfl) q188 q13 _ q193
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl)
                                                             have q197 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q79 _ q181) _ (@Tropic.Mag.plus q6 q35 q79 _ (@Tropic.Mag.marked q6 q35 q79 q7 _
                                                               (@Tropic.spot_intro q6 q35 9 _ 35 rfl rfl) (@Tropic.Mag.leftMark q6 q79 q7 q24 q81)) _ (@Tropic.Mag.weak q6 q35 q79 q15 q7 _ (Tropic.spot_intro q6 q35 8 q7 35 rfl rfl) _ _
                                                               (@Tropic.spot_intro q6 q35 9 _ 35 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Mag.twoMark q6 q79)))
                                                             have q198 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 8 q7 35 rfl rfl) q67 q13 _ q197
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl)
                                                             have q203 := @Iff.mp _ (Tropic.Good q6 true true q32) (Tropic.Op.leSub q6 (Slot.nu t) q23) (And.right (Slot.nu_bounds t))
                                                             have q204 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q35 32 q32 35 rfl rfl) q203
                                                             have q217 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 q33 _ (Tropic.spot_intro q6 q35 33 q33 35 rfl rfl) q8 _
                                                               (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) q24 _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) (@Tropic.Op.subRow q6 q24 q8))) _ (@Tropic.Lin.rzNeg q6 q35 _ q37)
                                                             have q222 := fun (q220 : ¬Tropic.Good q6 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q59 q16) (HB.ell_pos (Slot.I t))
                                                               (Tropic.Step.sign_cover _ _ q220)
                                                             have q223 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) (Classical.byContradiction q222)
                                                             have q224 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) (Classical.byContradiction q47)
                                                             have q225 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 5)) q223 (Tropic.Pack.spot (Nat.pow 35 2)) q224
                                                             have q228 := fun (q226 : Tropic.Good q6 true true q33) => @Iff.mp (1 < q24) _ (Tropic.Op.ltNot q6 q8 q24) (@And.left _ _ (@gaps_slotCap z)) (@Iff.mpr _ _
                                                               (@Tropic.Op.leSub q6 q24 q8) q226)
                                                             have q230 := fun (q216 : ¬Tropic.Cmp q6 q15 q33 q24) => have q218 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) q216 :);
                                                               have q219 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q217) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) q218 :);
                                                               (Tropic.Lin.finish q6 q35 true q33 true (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.spot_intro q6 q35 33 q33 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 35 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 35 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot
                                                                  (Nat.pow 35 2)))) (Tropic.Lin.plus _ _ _ _ _ q219 _ q225) 0 (@Tropic.checked q6 q35 _ 35 rfl rfl) q228 :)
                                                             have q234 := fun (q231 : Tropic.Good q6 false false q33) => have q232 := (@Iff.mpr _ (Tropic.Good q6 true true q33) (Tropic.Op.leSub q6 q24 q8)
                                                               (Tropic.Step.of_zero _ _ true q231) :); (@Iff.mp (1 < q24) _ (Tropic.Op.ltNot q6 q8 q24) (And.left (gaps_slotCap z)) q232 :)
                                                             have q235 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 33 q33 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 16 q24 35 rfl rfl) (Classical.byContradiction q230) q234
                                                               (Tropic.Mag.twoMark q6 q79)
                                                             have q252 := fun (q250 : Tropic.Good q6 true true q17) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q6 q16 q8) (Slot.ell_lt t) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q16) q250)
                                                             have q254 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) (Classical.byContradiction q222)
                                                             have q257 := Tropic.checked q6 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot
                                                               (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot
                                                               (Nat.pow 35 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) 1))) 35 rfl rfl
                                                             have q259 := fun (q249 : ¬Tropic.Cmp q6 q15 q17 q8) => have q253 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) q249 :);
                                                               have q255 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q253 (Tropic.Pack.spot (Nat.pow 35 5)) q254 :);
                                                               have q256 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q35 _ q17 _ (@Tropic.Lin.rzNeg q6 q35 _ q37)) _ q255 :);
                                                               (Tropic.Lin.finish q6 q35 true q17 true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot (Nat.pow 35 5)))) q256 0 q257 q252 :)
                                                             have q263 := fun (q260 : Tropic.Good q6 false false q17) => have q261 := (@Iff.mpr _ (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q8 q16)
                                                               (Tropic.Step.of_zero _ _ true q260) :); (@Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q6 q16 q8) (Slot.ell_lt t) q261 :)
                                                             have q264 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) (Classical.byContradiction q259) q263
                                                               (Tropic.Mag.twoMark q6 q7)
                                                             have q266 := fun (q1 : ¬Slot.nu t ≤ q3) => have q97 := (fun (q95 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (Slot.nu t) q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3)
                                                               (@Tropic.Step.sign_cover q6 _ q95)) :); have q98 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q6 q35 28 _ 35 rfl rfl) (Classical.byContradiction q97) :);
                                                               have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 28)) q98 _ q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q94) _ q115 :);
                                                               have q241 := (fun (q77 : Tropic.Cmp q6 q15 q3 q19) => have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q35 4 q19 35 rfl rfl) q77 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q79) :); have q162 := (Tropic.Step.cmp_link _ _ _ _ q77
                                                               (Tropic.Step.cmp_z _ _ _ _ q9) :); have q200 := (fun (q120 : Tropic.Cmp q6 q15 q19 q23) => have q163 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q6 q35 4 q19 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 14 q23 35 rfl rfl) q120 q162 (Tropic.Mag.twoMark q6 q79) :);
                                                               have q176 := (Tropic.Mag.plus _ _ _ _ q161 _ (Tropic.Mag.plus _ _ _ _ q163 _ q175) :); have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q35 q79 _
                                                               (@Tropic.Mag.weak q6 q35 q79 q15 q16 _ (Tropic.spot_intro q6 q35 5 q16 35 rfl rfl) q25 _ (Tropic.spot_intro q6 q35 17 q25 35 rfl rfl) q148 q61
                                                               (Tropic.Mag.twoMark q6 q79)) _ q87) _ q176 :); have q178 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q151) _ q177 :);
                                                               have q179 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) q9 q13 _ q178
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl) :); have q195 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q179 q187) q194 :); have q196 := (Tropic.Mag.joinOut _ _ _ _ q195
                                                               (@Tropic.Mag.forceOut q6 q35 q79 q10 q8 _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 22 _ 35 rfl rfl) q11 q13 _
                                                               (@Tropic.Mag.weak q6 q35 q79 q12 _ _ (@Tropic.spot_intro q6 q35 22 _ 35 rfl rfl) q8 _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) (@And.left _ _ q4)
                                                               (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q6 q79 _ q12 (Tropic.Mag.rootMark q6 q79))) (@Tropic.checked q6 q35 _ 35 rfl rfl)) :); (Tropic.Mag.finish _ _
                                                               (Tropic.Mag.joinOut _ _ _ _ q196 q198) :) :); have q201 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q35 14 q23 35 rfl rfl) q200 :);
                                                               have q202 := (Tropic.Lin.plus _ _ _ _ _ q119 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) q201 :); have q212 := (fun (q209 : Tropic.Good q6 true false q19) =>
                                                               have q210 := (Tropic.Step.sign_zero _ _ q209 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q3) (@Scale.two_le _)) :); (Tropic.Step.cmp_link _ _ _ _ q77
                                                               (Tropic.Step.cmp_z _ _ _ _ q9) q210 :) :); have q214 := (fun (q88 : ¬Tropic.Cmp q6 q15 q19 q33) => have q205 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                               (Tropic.spot_intro q6 q35 33 q33 35 rfl rfl) q88 :); have q206 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))) q205 2 :);
                                                               have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 32))) q204 _ q206 :); have q208 := (Tropic.Lin.plus _ _ _ _ _ q116 _
                                                               (Tropic.Lin.plus _ _ _ _ _ q202 _ q207) :); (Tropic.Lin.finish q6 q35 true q19 false (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q6 q35 4 q19 35 rfl rfl)
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 28))
                                                               (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 35 30)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 35 32)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.times (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) 2)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 35 28)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 31)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 35 30))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 32)))
                                                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))) 2)))) q208 0 (@Tropic.checked q6 q35 _ 35 rfl rfl) q212 :) :); have q215 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q6 q35 4 q19 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 33 q33 35 rfl rfl) (Classical.byContradiction q214) q162 (Tropic.Mag.twoMark q6 q79) :);
                                                               have q236 := (Tropic.Mag.plus _ _ _ _ q87 _ (Tropic.Mag.plus _ _ _ _ q215 _ q235) :); have q237 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q86 _ q236) (@Tropic.checked q6 q35 _ 35 rfl rfl) :);
                                                               have q238 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q237 q187) q194 :); have q239 := (Tropic.Mag.joinOut _ _ _ _ q238 (@Tropic.Mag.forceOut q6 q35 q79 q10 q8 _
                                                               (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 22 _ 35 rfl rfl) q11 q13 _ (@Tropic.Mag.weak q6 q35 q79 q12 _ _
                                                               (@Tropic.spot_intro q6 q35 22 _ 35 rfl rfl) q8 _ (Tropic.spot_intro q6 q35 0 q8 35 rfl rfl) (@And.left _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                               (@Tropic.Mag.rightMark q6 q79 _ q12 (Tropic.Mag.rootMark q6 q79))) (@Tropic.checked q6 q35 _ 35 rfl rfl)) :); (Tropic.Mag.finish _ _
                                                               (Tropic.Mag.joinOut _ _ _ _ q239 q198) :) :); have q242 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q35 4 q19 35 rfl rfl) q241 :); have q247 := (fun
                                                               (q14 : ¬Tropic.Cmp q6 q15 q3 q17) => have q243 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) q14 :);
                                                               have q244 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) q243 2 :); have q245 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                               (Nat.pow 35 4)) q242 _ q244 :); (Tropic.Lin.finish q6 q35 false q3 true (Tropic.Pack.spot (Nat.pow 35 1)) (@Tropic.spot_intro q6 _ 1 q3 35 rfl rfl) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 35 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot
                                                               (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
                                                               (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) 2))
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) 2))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q245) 0
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q9) :) :); have q248 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 1 q3 35 rfl rfl) _ _
                                                               (Tropic.spot_intro q6 q35 2 q17 35 rfl rfl) (Classical.byContradiction q247) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q7) :);
                                                               have q265 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 35 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q248 _ q264)
                                                               (@Tropic.checked q6 q35 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q265 :)
                                                             exact Classical.byContradiction q266))

end Params

namespace Plates
open HX Params
variable {p : Bool} (z : Plates p) [ColdPage z] [SectionPage z]
variable {s t : Slot} {x : ℝˢ}

set_option synthInstance.maxSize 4096

set_option maxHeartbeats 4000000 in
lemma ker_trim (hx : z.Width x) (hs : z.Live s) (l : t ≤ s)
    (h : t.mu =ₐ[z.G.v] s.mu) :
    (z.ev t x).ker = (z.ev s x).ker := by
  have inj := ((z.res_surj hs l).bijective (by
    rw [z.dim_X_mass hs,z.dim_X_mass (hs.mono l),
      show z.G.res t.mu = z.G.res s.mu by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := z.toParams
                                           let q3 := q2.toSettings
                                           let q4 := q3.G
                                           let q5 := Scale.res q4 (Slot.mu t)
                                           let q6 := Scale.res q4 (Slot.mu s)
                                           have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                           let q10 := Scale.v q4
                                           let q11 := Slot.t t * Slot.ell t
                                           let q12 := Tropic.Step.one q9
                                           let q13 := Scale.v q3.u
                                           let q14 := q3.bar
                                           have q15 := @Iff.mp _ (¬Tropic.Cmp q9 q13 q14 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                           let q16 := Scale.v q3.r
                                           have q17 := Tropic.Step.cmp_link q9 q16 q14 q12 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                           let q19 := Tropic.Step.zero q9
                                           have q21 := fun (q18 : Tropic.Good q9 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q9 true true (Slot.t t)) (Tropic.Op.ltNot q9 q19 (Slot.t t)) (Slot.t_pos t)
                                             (Tropic.Step.of_zero q9 (Slot.t t) true q18)
                                           let q23 := HB.ell (Slot.I t)
                                           have q25 := fun (q22 : Tropic.Good q9 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q9 true true q23) (Tropic.Op.ltNot q9 q19 q23) (HB.ell_pos (Slot.I t))
                                             (Tropic.Step.of_zero q9 q23 true q22)
                                           have q26 := Tropic.Step.prod_nz q9 (Slot.t t) q23 q11 rfl q21 q25
                                           let q27 := Scale.R.val q5
                                           let q28 := Slot.mu t - q27
                                           let q29 := Slot.t s * Slot.ell s
                                           let q30 := slotCap q2
                                           let q31 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                           let q32 := floorWide q2
                                           let q33 := Scale.v (d q2)
                                           let q34 := Scale.v q3.h
                                           have q35 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q36 := Tropic.Op.sub q9 (Scale.v ⊥) q31
                                           let q37 := Scale.R.val q6
                                           let q38 := Slot.mu s - q37
                                           let q39 := Tropic.Op.sub q9 q27 q37
                                           let q40 : (Tropic.Basis q9) := { base := 23, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q28) (Tropic.fork q9 1 (fun h => q12) fun h => q29))
                                                                              (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 (Slot.t t) q30) fun h => q30) (Tropic.fork q9 5 (fun h => Slot.t t) fun h => q11)))
                                                                              (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => q23) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q30) fun h => q31)) (Tropic.fork q9 11 (Tropic.fork q9 10
                                                                              (fun h => q32) fun h => Tropic.Step.cost q9 q32) (Tropic.fork q9 12 (fun h => q33) fun h => Tropic.Step.cost q9 q33)))) (Tropic.fork q9 20 (Tropic.fork q9 16
                                             (Tropic.fork q9 14 (fun h => q14) (Tropic.fork q9 15 (fun h => q34) fun h => Tropic.Step.cost q9 q34)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)
                                             (Tropic.fork q9 19 (fun h => 2) fun h => Tropic.Op.sub q9 q12 q23))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => Tropic.Op.sub q9 (Scale.v ⊥) 2) fun h => Scale.v ⊥)
                                             (Tropic.fork q9 23 (fun h => q36) fun h => Slot.mu t - Slot.mu s)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h => q27) fun h => q38) (Tropic.fork q9 27 (fun h => q39) fun h => q37)))) }
                                           have q41 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q40 5 (Slot.t t) 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 7 q23 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 6 q11 23 rfl rfl) (@Eq.refl
                                             (Hy ℝ) q11) q26
                                           let q42 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q10 q30) q32) q33) q16) q34
                                           have q43 := Tropic.Mag.leftMark q9 q42 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q10 q30) q32) q33) q16) q34 (Tropic.Mag.rootMark q9 q42)
                                           have q44 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q43)
                                           have q45 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q44)
                                           have q46 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q40 8 _ 23 rfl rfl) q45
                                           have q47 := @Iff.mp _ (¬Tropic.Cmp q9 q13 q30 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                           have q48 := Tropic.spot_intro q9 q40 8 (Tropic.Step.cost q9 q30) 23 rfl rfl
                                           let q49 := Tropic.Step.two q9
                                           have q50 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q9 q40 4 q30 23 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q9 q30) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q9 q42)
                                           have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q41) _ (Tropic.Mag.plus _ _ _ _ q46 _ q50)
                                           have q53 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q40 19 2 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) _ _ (Tropic.Op.castRow q9 2)
                                           have q54 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 _ _ (@Tropic.spot_intro q9 q40 20 _ 23 rfl rfl) q23 _ (Tropic.spot_intro q9 q40 7 q23 23 rfl rfl) q12 _
                                             (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) (@Tropic.Op.subRow q9 q12 q23))) 2
                                           have q55 := Tropic.spot_intro q9 q40 22 (Scale.v ⊥) 23 rfl rfl
                                           have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q40 23 q36 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 9 q31 23 rfl rfl) _ _ q55 (Tropic.Op.subRow q9 (Scale.v ⊥) q31)
                                           have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 _ _ (@Tropic.spot_intro q9 q40 21 _ 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 19 2 23 rfl rfl) _ _
                                             (@Tropic.spot_intro q9 q40 22 _ 23 rfl rfl) (@Tropic.Op.subRow q9 _ _))) _ q56
                                           have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q53 _ q54) _ q57
                                           have q61 := fun (q59 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q12 q23)) => @Iff.mp (q23 < 1) _ (Tropic.Op.ltNot q9 q23 q12) (Slot.ell_lt t) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q12 q23)
                                             (@Tropic.Step.sign_cover q9 _ q59))
                                           have q62 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q9 q40 20 _ 23 rfl rfl) (Classical.byContradiction q61)
                                           have q63 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 20)) q62 2
                                           have q64 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q58) _ q63
                                           have q65 := Tropic.spot_intro q9 q40 21 (Tropic.Op.sub q9 (Scale.v ⊥) 2) 23 rfl rfl
                                           have q66 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ _) Scale.v_bot)
                                           have q68 := @Iff.mp _ (Tropic.Good q9 false false q36) (Tropic.Op.eqSub q9 (Scale.v ⊥) q31) rfl
                                           have q69 := Tropic.Lin.ofGood q9 q40 true q23 true q36 (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.spot_intro q9 q40 23 q36 23 rfl rfl) (Tropic.Step.of_zero _ _ true q68)
                                           have q73 := fun (q52 : ¬Tropic.Promo q9 true q23 q31) => have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 9 q31 23 rfl rfl) q52 :); have q70 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 21))
                                             (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q65 q66) _ q70 :); (Tropic.Lin.finish q9 q40 true q23 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q9 q40 7 q23 23 rfl rfl) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 1)
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 23 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21))
                                                                                                      (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))))))
                                                                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 20)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))))))
                                                                                                      (Tropic.Lin.plus _ _ _ _ _ q64 _ q71) 1 (@Tropic.checked q9 q40 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q19 q23) (HB.ell_pos
                                             (Slot.I t))) :)
                                           have q74 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73)
                                           have q75 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q9 q40 9 q31 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                             (Tropic.Step.cmp_link _ q49 _ _ q74 q25) (Tropic.Mag.twoMark q9 q42)
                                           have q76 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q9 q40 7 q23 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 9 q31 23 rfl rfl) q74 q25 (Tropic.Mag.twoMark q9 q42)
                                           have q79 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t t) q30)) (Tropic.Op.leSub q9 (Slot.t t) q30) (@And.right _ _ (@And.right _ _ (@Live.mono q2 s t hs l)))
                                           have q80 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (@Tropic.spot_intro q9 q40 3 _ 23 rfl rfl) q79
                                           have q84 := fun (q77 : ¬Tropic.Cmp q9 q49 (Slot.t t) q30) => have q78 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q40 4 q30 23 rfl rfl) q77 :);
                                             have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ _
                                             (@Tropic.Lin.ofZero q9 q40 _ _ _ (@Tropic.Lin.radd q9 q40 _ _ (@Tropic.spot_intro q9 q40 3 _ 23 rfl rfl) q30 _ (Tropic.spot_intro q9 q40 4 q30 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 5
                                             (Slot.t t) 23 rfl rfl) (@Tropic.Op.subRow q9 _ q30))) _ q81 :); (Tropic.Lin.finish q9 q40 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q9 q40 5 (Slot.t t) 23 rfl rfl)
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4)))
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) q82 0 (@Tropic.checked q9 q40 _ 23 rfl rfl) (@Iff.mp _ _
                                             (Tropic.Op.ltNot q9 q19 (Slot.t t)) (Slot.t_pos t)) :)
                                           have q85 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 5 (Slot.t t) 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 4 q30 23 rfl rfl) (Classical.byContradiction q84) q21
                                             (Tropic.Mag.twoMark q9 q42)
                                           have q86 := Tropic.Mag.plus _ _ _ _ q75 _ (Tropic.Mag.plus _ _ _ _ q76 _ q85)
                                           have q88 := @Iff.mp _ (¬Tropic.Cmp q9 q30 q32 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                           have q89 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl)
                                           have q90 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q40 11 _ 23 rfl rfl) (@Tropic.Mag.rightMark q9 q42 _ q32 q44)
                                           have q91 := @Iff.mp _ (¬Tropic.Cmp q9 q13 q32 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                           have q92 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q9 q40 10 q32 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q40 11 _ 23 rfl rfl) (Tropic.Step.cost_lb q9 q32) (Tropic.Step.cmp_z _ _ _ _ q91)
                                             (Tropic.Mag.twoMark q9 q42)
                                           have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q89) _ (Tropic.Mag.plus _ _ _ _ q90 _ q92)
                                           have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 10 q32 23 rfl rfl) q88 q17 _ q93 (@Tropic.checked q9 q40 _ 23 rfl rfl)
                                           have q95 := @Iff.mp _ (¬Tropic.Cmp q9 q32 q33 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                           have q96 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q89) _ (@Tropic.Mag.plus q9 q40 q42 _ (@Tropic.Mag.marked q9 q40 q42 q33 _ (@Tropic.spot_intro q9 q40 13 _ 23 rfl rfl)
                                             (@Tropic.Mag.rightMark q9 q42 _ q33 (Tropic.Mag.leftMark _ _ _ _ q43))) _ (@Tropic.Mag.weak q9 q40 q42 q49 q33 _ (Tropic.spot_intro q9 q40 12 q33 23 rfl rfl) _ _
                                             (@Tropic.spot_intro q9 q40 13 _ 23 rfl rfl) (@Tropic.Step.cost_lb q9 q33) (@Tropic.Step.cmp_z q9 q32 q33 q12 q95) (Tropic.Mag.twoMark q9 q42)))
                                           have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 12 q33 23 rfl rfl) q95 q17 _ q96 (@Tropic.checked q9 q40 _ 23 rfl rfl)
                                           have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 14 q14 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                             (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.rightMark q9 q42 _ q16 q43)
                                           have q100 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 14 q14 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                             (@gaps_d q2))) q17 _ q99 (@Tropic.checked q9 q40 _ 23 rfl rfl)
                                           have q101 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                           have q102 := @Iff.mp _ (¬Tropic.Cmp q9 q16 q34 q12) (@Iff.refl _) (And.left (And.right q101))
                                           have q103 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q89) _ (@Tropic.Mag.plus q9 q40 q42 _ (@Tropic.Mag.marked q9 q40 q42 q34 _ (@Tropic.spot_intro q9 q40 16 _ 23 rfl rfl)
                                             (@Tropic.Mag.rightMark q9 q42 _ q34 (Tropic.Mag.rootMark q9 q42))) _ (@Tropic.Mag.weak q9 q40 q42 q49 q34 _ (Tropic.spot_intro q9 q40 15 q34 23 rfl rfl) _ _
                                             (@Tropic.spot_intro q9 q40 16 _ 23 rfl rfl) (@Tropic.Step.cost_lb q9 q34) (@Tropic.Step.cmp_z q9 q16 q34 q12 q102) (Tropic.Mag.twoMark q9 q42)))
                                           have q104 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 15 q34 23 rfl rfl) q102 q17 _ q103 (@Tropic.checked q9 q40 _ 23 rfl rfl)
                                           have q106 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q44)
                                           have q107 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q40 18 _ 23 rfl rfl) q106
                                           have q108 := @Iff.mp _ (¬Tropic.Cmp q9 q34 q10 q12) (@Iff.refl _) (@And.right _ _ (And.right q101))
                                           have q109 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q9 q40 17 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q40 18 _ 23 rfl rfl) (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q108)
                                             (Tropic.Mag.twoMark q9 q42)
                                           have q110 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q89) _ (Tropic.Mag.plus _ _ _ _ q107 _ q109)
                                           have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 17 q10 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                             (And.right q101))) q17 _ q110 (@Tropic.checked q9 q40 _ 23 rfl rfl)
                                           have q113 := fun (q7 : ¬Tropic.Cmp q9 q10 q11 q12) => have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 1 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 6 q11 23 rfl rfl) q7 q17 _
                                             (Tropic.Mag.plus _ _ _ _ q51 _ q86) (@Tropic.checked q9 q40 _ 23 rfl rfl) :); have q98 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q94) q97 :);
                                             have q105 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q100) q104 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q105 q111) :)
                                           have q114 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 (Slot.mu t)) (Classical.byContradiction q113)
                                           have q115 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q12 q28) (@Iff.refl _) q114
                                           have q117 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q40 0 q28 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 25 q27 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 6 q11 23 rfl rfl)
                                             (Tropic.Op.subRow q9 q11 q27)
                                           have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 _ _ (@Tropic.spot_intro q9 q40 24 _ 23 rfl rfl) q29 _ (Tropic.spot_intro q9 q40 2 q29 23 rfl rfl) q11 _
                                             (Tropic.spot_intro q9 q40 6 q11 23 rfl rfl) (@Tropic.Op.subRow q9 q11 q29))) _ q117
                                           have q123 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q40 27 q39 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 28 q37 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 25 q27 23 rfl rfl)
                                             (Tropic.Op.subRow q9 q27 q37)
                                           have q124 := Tropic.Lin.rzPlus _ _ _ q123 _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 _ _ (@Tropic.spot_intro q9 q40 24 _ 23 rfl rfl) q29 _
                                             (Tropic.spot_intro q9 q40 2 q29 23 rfl rfl) q11 _ (Tropic.spot_intro q9 q40 6 q11 23 rfl rfl) (@Tropic.Op.subRow q9 q11 q29)))
                                           have q125 := Tropic.Lin.rzPlus _ _ _ q117 _ (@Tropic.Lin.rzNeg q9 q40 _ (@Tropic.Lin.radd q9 q40 q38 _ (Tropic.spot_intro q9 q40 26 q38 23 rfl rfl) q37 _
                                             (Tropic.spot_intro q9 q40 28 q37 23 rfl rfl) q29 _ (Tropic.spot_intro q9 q40 2 q29 23 rfl rfl) (@Tropic.Op.subRow q9 q29 q37)))
                                           have q126 := Tropic.Lin.ofZero _ _ false q39 _ (Tropic.Lin.rzPlus _ _ _ q124 _ q125)
                                           have q127 := Tropic.spot_intro q9 q40 24 (Slot.mu t - Slot.mu s) 23 rfl rfl
                                           have q159 := fun (q157 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q19 (Slot.t s)) (Slot.t_pos s)
                                             (Tropic.Step.of_zero q9 (Slot.t s) true q157)
                                           let q161 := HB.ell (Slot.I s)
                                           have q163 := fun (q160 : Tropic.Good q9 false false q161) => @Iff.mp (0 < q161) (¬Tropic.Good q9 true true q161) (Tropic.Op.ltNot q9 q19 q161) (HB.ell_pos (Slot.I s))
                                             (Tropic.Step.of_zero q9 q161 true q160)
                                           have q164 := Tropic.Step.prod_nz q9 (Slot.t s) q161 q29 rfl q159 q163
                                           have q181 := fun (q179 : ¬Tropic.Good q9 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q19 (Slot.t s)) (Slot.t_pos s)
                                             (Tropic.Step.sign_cover _ _ q179)
                                           have q184 := fun (q182 : ¬Tropic.Good q9 true false q161) => @Iff.mp (0 < q161) (¬Tropic.Good q9 true true q161) (Tropic.Op.ltNot q9 q19 q161) (HB.ell_pos (Slot.I s))
                                             (Tropic.Step.sign_cover _ _ q182)
                                           have q185 := Tropic.Step.prod_sign q9 (Slot.t s) q161 q29 rfl false false (Classical.byContradiction q181) (Classical.byContradiction q184)
                                           have q187 := fun (q178 : Tropic.Good q9 true true q29) => Tropic.Step.prod_nz q9 (Slot.t s) q161 q29 rfl q159 q163 (Tropic.Step.sign_zero _ _ q185 q178)
                                           have q193 := Tropic.checked q9 q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 2)))))) 23 rfl rfl
                                           have q195 := fun (q1 : ¬q5 = q6) => have q131 := (fun (q129 : Tropic.Good q9 false false q39) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q5 q6) (@Iff.mpr _ _ (@Tropic.Op.eqSub q9 q27 q37) q129)) :);
                                             have q134 := (fun (q133 : q27 = q37) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q5 q6) q133) :); have q135 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 q5 q6) (Iff.mpr (@Iff.refl _) q134) :);
                                             have q137 := (fun (q132 : ¬Tropic.Cmp q9 q10 q12 q39) => @Iff.mp _ (¬¬Grow q10 1 (q27 - q37)) (@Iff.refl _) q135 (@Iff.mpr _ _ (@Iff.refl _) q132) :); have q138 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 27 q39 23 rfl rfl) (Classical.byContradiction q137) q17 (Tropic.Mag.rootMark q9 q10) :); have q141 := (fun
                                             (q128 : Tropic.Cmp q9 q49 q39 (Slot.mu t - Slot.mu s)) => have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 27 q39 23 rfl rfl) _ _ q127 q128 q131 (Tropic.Mag.twoMark q9 q10) :);
                                             have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ q127 _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ _ _ _ q128 q131) _
                                             (Tropic.Mag.plus _ _ _ _ q138 _ q139) (@Tropic.checked q9 q40 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q140 :) :); have q142 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q127 q141 :);
                                             have q143 := (Tropic.Lin.plus _ _ _ _ _ q126 (Tropic.Pack.spot (Nat.pow 23 24)) q142 :); have q146 := (fun (q144 : Tropic.Cmp q9 q49 q39 q28) => Tropic.Mag.finish _ _
                                             (@Tropic.Mag.forceOut q9 q40 q10 q10 q28 _ (Tropic.spot_intro q9 q40 0 q28 23 rfl rfl) q12 _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) q115 (@Tropic.Step.cmp_link q9 q49 q39 q28 q144 q131) _
                                             (@Tropic.Mag.plus q9 q40 q10 _ q138 _ (@Tropic.Mag.weak q9 q40 q10 q49 q39 _ (Tropic.spot_intro q9 q40 27 q39 23 rfl rfl) q28 _ (Tropic.spot_intro q9 q40 0 q28 23 rfl rfl) q144 q131
                                             (Tropic.Mag.twoMark q9 q10))) (@Tropic.checked q9 q40 _ 23 rfl rfl)) :); have q147 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q40 0 q28 23 rfl rfl) q146 :);
                                             have q151 := (fun (q122 : ¬Tropic.Cmp q9 q49 q39 q38) => have q148 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q40 26 q38 23 rfl rfl) q122 :);
                                             have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q147 (Tropic.Pack.spot (Nat.pow 23 26)) q148 :); (Tropic.Lin.finish q9 q40 false q39 false
                                             (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.spot_intro q9 q40 27 q39 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.spot (Nat.pow 23 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 26)) (Tropic.Pack.spot (Nat.pow 23 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Pack.plus (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 26)))) (Tropic.Lin.plus _ _ _ _ _ q143 _ q149) 0 (@Tropic.checked q9 q40 _ 23 rfl rfl) q131 :) :);
                                             have q152 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q151) q131 :); have q154 := (fun (q121 : ¬Tropic.Cmp q9 q10 q12 q38) => have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q9 q40 26 q38 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) q121 q152 _ (@Tropic.Mag.plus q9 q40 q10 _ q138 _ (@Tropic.Mag.weak q9 q40 q10 q49 q39 _
                                             (Tropic.spot_intro q9 q40 27 q39 23 rfl rfl) q38 _ (Tropic.spot_intro q9 q40 26 q38 23 rfl rfl) (Classical.byContradiction q151) q131 (Tropic.Mag.twoMark q9 q10)))
                                             (@Tropic.checked q9 q40 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q153 :) :); have q156 := (fun (q120 : Tropic.Cmp q9 q10 q29 q12) => @Iff.mp _ (¬Tropic.Cmp q9 q10 q12 q38) (@Iff.refl _)
                                             (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 _) q120) (Classical.byContradiction q154) :); have q169 := (fun (q119 : Tropic.Promo q9 true q29 q27) => have q165 := (Tropic.Step.cmp_link _ q49 _ _
                                             (Tropic.Step.promo_cmp _ _ _ _ q119) q164 :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q40 25 q27 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl)
                                             (@Scale.R.mod q4 q5) q165 (Tropic.Mag.rootMark q9 q10) :); have q167 := (Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q9 q40 2 q29 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 25 q27 23 rfl rfl)
                                             (Tropic.Step.promo_cmp _ _ _ _ q119) q164 (Tropic.Mag.twoMark q9 q10) :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) _ _
                                             (Tropic.spot_intro q9 q40 2 q29 23 rfl rfl) q156 q17 _ (Tropic.Mag.plus _ _ _ _ q166 _ q167) (@Tropic.checked q9 q40 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q168 :) :);
                                             have q170 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q40 25 q27 23 rfl rfl) q169 :); have q171 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q118)
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))) q170 :); have q175 := (fun (q172 : Tropic.Promo q9 false q29 (Slot.mu t - Slot.mu s)) => have q173 := (Tropic.Step.cmp_link _ q49 _ _
                                             (Tropic.Step.promo_cmp _ _ _ _ q172) q164 :); have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ q127 _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q173 _
                                             (@Tropic.Mag.plus q9 q40 q10 _ (@Tropic.Mag.strong q9 q40 q10 q10 q12 _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) q29 _ (Tropic.spot_intro q9 q40 2 q29 23 rfl rfl) q156 q17) _
                                             (@Tropic.Mag.weak q9 q40 q10 q49 q29 _ (Tropic.spot_intro q9 q40 2 q29 23 rfl rfl) _ _ q127 (Tropic.Step.promo_cmp _ _ _ _ q172) q164 (Tropic.Mag.twoMark q9 q10)))
                                             (@Tropic.checked q9 q40 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q174 :) :); have q189 := (fun (q116 : ¬Tropic.Promo q9 true q29 q28) => have q176 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                             (Tropic.spot_intro q9 q40 0 q28 23 rfl rfl) q116 :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q127 q175) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 23 0))) q176 :); (Tropic.Lin.finish q9 q40 true q29 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q9 q40 2 q29 23 rfl rfl) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))
                                             (Tropic.Lin.plus _ _ _ _ _ q171 _ q177) 0 (@Tropic.checked q9 q40 _ 23 rfl rfl) q187 :) :); have q190 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q189) :);
                                             have q191 := (Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 2 q29 23 rfl rfl) q156 q17 :); have q192 := (Tropic.Mag.weak _ _ _ q49 _ _
                                             (Tropic.spot_intro q9 q40 2 q29 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 0 q28 23 rfl rfl) q190 q164 (Tropic.Mag.twoMark q9 q10) :); have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q9 q40 0 q28 23 rfl rfl) _ _ (Tropic.spot_intro q9 q40 1 q12 23 rfl rfl) q115 (Tropic.Step.cmp_link _ q49 _ _ q190 q164) _ (Tropic.Mag.plus _ _ _ _ q191 _ q192) q193 :);
                                             (Tropic.Mag.finish _ _ q194 :)
                                           exact Classical.byContradiction q195)])).1
  rw [← z.res_ev hs l hx]
  ext a
  rw [Hom.mem_ker,Hom.mem_ker,Hom.comp_apply]
  rw [← (z.res s t).apply_zero]
  exact ⟨fun e => inj e,fun e => by rw [e]⟩

omit [ColdPage z] in
private lemma ker_empty (hs : z.Live s) (h : s.mu =ₐ[z.G.v] (0 : ℝˢ)) :
    (z.ev s x).ker = ⊤ := by
  have e : (⊤ : (z.X s).Sub) = ⊥ := by
    rw [← Obj.Sub.dim_eq_zero,Obj.Sub.dim_top,z.dim_X_mass hs,
      show z.G.res s.mu = 0 by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := z.toSettings
                                let q3 := q2.G
                                let q4 := Scale.res q3 (Slot.mu s)
                                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                let q8 := Scale.v q3
                                let q9 := Slot.t s * Slot.ell s
                                let q10 := Tropic.Step.one q7
                                let q12 := Tropic.Step.zero q7
                                let q13 := Scale.R.val q4
                                let q14 := Slot.mu s - q13
                                let q15 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q13 (@Scale.R.val q3 0)
                                let q16 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q14) (Tropic.fork q7 1 (fun h => q10) fun h => q15)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                                  Slot.mu s - 0) fun h => q9) (Tropic.fork q7 5 (fun h => q12) fun h => q13)) }
                                have q17 := Tropic.spot_intro q7 q16 3 (Slot.mu s - 0) 11 rfl rfl
                                have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q7 q16 5 q12 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q9 11 rfl rfl) (Tropic.Op.subRow q7 q9 q12)
                                have q19 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q12)
                                have q20 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q16 5 q12 11 rfl rfl) q19
                                have q26 := fun (q24 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q12 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7
                                  (Slot.t s) true q24)
                                let q28 := HB.ell (Slot.I s)
                                have q30 := fun (q27 : Tropic.Good q7 false false q28) => @Iff.mp (0 < q28) (¬Tropic.Good q7 true true q28) (Tropic.Op.ltNot q7 q12 q28) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q7 q28 true q27)
                                have q33 := fun (q31 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q12 (Slot.t s)) (Slot.t_pos s)
                                  (Tropic.Step.sign_cover _ _ q31)
                                have q36 := fun (q34 : ¬Tropic.Good q7 true false q28) => @Iff.mp (0 < q28) (¬Tropic.Good q7 true true q28) (Tropic.Op.ltNot q7 q12 q28) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q34)
                                have q37 := Tropic.Step.prod_sign q7 (Slot.t s) q28 q9 rfl false false (Classical.byContradiction q33) (Classical.byContradiction q36)
                                have q39 := fun (q23 : Tropic.Good q7 true true q9) => Tropic.Step.prod_nz q7 (Slot.t s) q28 q9 rfl q26 q30 (Tropic.Step.sign_zero _ _ q37 q23)
                                have q41 := fun (q11 : ¬Tropic.Promo q7 true q9 (Slot.mu s - 0)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q20 (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 11 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q11) :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q18) _ q21 :);
                                  (Tropic.Lin.finish q7 q16 true q9 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q7 _ 4 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                     (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 11 3))))) q22 0 (@Tropic.checked q7 q16 _ 11 rfl rfl) q39 :)
                                have q42 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41)
                                have q43 := Tropic.Step.prod_nz q7 (Slot.t s) q28 q9 rfl q26 q30
                                let q44 := Tropic.Step.two q7
                                have q45 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                have q46 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (d z.toParams)) q2.bar q10) (@Iff.refl _) (@And.right _ _ (@gaps_d _))
                                have q47 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q10 (And.left q45) (Tropic.Step.cmp_z _ _ _ _ q46)
                                have q49 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q7 q16 4 q9 11 rfl rfl) _ _ q17 q42 q43 (Tropic.Mag.twoMark q7 q8)
                                have q50 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q10 (Slot.mu s - 0)) (@Iff.refl _) h
                                have q51 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) 11 rfl rfl
                                have q53 := fun (q5 : ¬Tropic.Cmp q7 q8 q9 q10) => have q48 := (Tropic.Mag.strong _ _ q8 _ _ _ (Tropic.spot_intro q7 q16 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q9 11 rfl rfl) q5 q47 :);
                                  have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q7 q16 1 q10 11 rfl rfl) q50 (Tropic.Step.cmp_link _ q44 _ _ q42 q43) _ (Tropic.Mag.plus _ _ _ _ q48 _ q49) q51 :);
                                  (Tropic.Mag.finish _ _ q52 :)
                                have q54 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 (Slot.mu s)) (Classical.byContradiction q53)
                                have q55 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q10 q14) (@Iff.refl _) q54
                                have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q15 _ (Tropic.spot_intro q7 q16 2 q15 11 rfl rfl) q12 _ (Tropic.spot_intro q7 q16 5 q12 11 rfl rfl) q13 _
                                  (@Tropic.spot_intro q7 q16 6 q13 11 rfl rfl) (@Tropic.Op.subRow q7 q13 q12))) _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q14 _ (@Tropic.spot_intro q7 q16 0 q14 11 rfl rfl) q13 _
                                  (@Tropic.spot_intro q7 q16 6 q13 11 rfl rfl) q9 _ (Tropic.spot_intro q7 q16 4 q9 11 rfl rfl) (@Tropic.Op.subRow q7 q9 q13)))
                                have q58 := Tropic.Lin.ofGood _ _ false q15 false _ _ (Tropic.spot_intro q7 q16 5 q12 11 rfl rfl) rfl
                                have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q15 _ q57) (Tropic.Pack.spot (Nat.pow 11 5)) q58
                                have q64 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) q13 (@Scale.R.val q3 0)))
                                have q80 := fun (q1 : ¬q4 = 0) => have q63 := (fun (q62 : Tropic.Good q7 false false q13) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q4 _) q62) :); have q65 := (@Iff.mpr _ (¬Tropic.Good q7 false false q13) q64 q63 :);
                                  have q67 := (fun (q61 : ¬Tropic.Cmp q7 q8 q10 q15) => @Iff.mp _ (¬¬Grow q8 1 q15) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q4 0) q65) (@Iff.mpr _ _ (@Iff.refl _) q61) :);
                                  have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 2 q15 11 rfl rfl) (Classical.byContradiction q67) q47 (Tropic.Mag.rootMark q7 q8) :);
                                  have q71 := (fun (q60 : Tropic.Cmp q7 q44 q15 q9) => have q69 := (Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.plus q7 q16 q8 _ q49 _ (@Tropic.Mag.weak q7 q16 q8 q44 q15 _
                                  (Tropic.spot_intro q7 q16 2 q15 11 rfl rfl) q9 _ (Tropic.spot_intro q7 q16 4 q9 11 rfl rfl) q60 (@Tropic.Step.cmp_link q7 q8 q10 q15 (Classical.byContradiction q67) q47) (Tropic.Mag.twoMark q7 q8))) :);
                                  have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q7 q16 1 q10 11 rfl rfl) q50 (Tropic.Step.cmp_link _ q44 _ _ q42 q43) _ q69 (@Tropic.checked q7 q16 _ 11 rfl rfl) :);
                                  (Tropic.Mag.finish _ _ q70 :) :); have q72 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q16 4 q9 11 rfl rfl) q71 :); have q75 := (Tropic.Step.cmp_link _ _ _ _
                                  (Classical.byContradiction q67) q47 :); have q77 := (fun (q56 : ¬Tropic.Cmp q7 q44 q15 q14) => have q73 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 0 q14 11 rfl rfl) q56 :);
                                  have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q72 (Tropic.Pack.spot (Nat.pow 11 0)) q73 :); (Tropic.Lin.finish q7 q16 false q15 true (Tropic.Pack.spot
                                  (Nat.pow 11 2)) (Tropic.spot_intro q7 q16 2 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                  (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                  (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot
                                  (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q74) 0 (@Tropic.checked q7 q16 _ 11 rfl rfl) q75 :) :); have q78 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q77) q75 :);
                                  have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q55 q78 _ (@Tropic.Mag.plus q7 q16 q8 _ q68 _
                                  (@Tropic.Mag.weak q7 q16 q8 q44 q15 _ (Tropic.spot_intro q7 q16 2 q15 11 rfl rfl) q14 _ (Tropic.spot_intro q7 q16 0 q14 11 rfl rfl) (Classical.byContradiction q77) q75 (Tropic.Mag.twoMark q7 q8)))
                                  (@Tropic.checked q7 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :)
                                exact Classical.byContradiction q80),mul_zero]
  ext a
  rw [Hom.mem_ker, ← Obj.Sub.mem_bot, ← e]
  simp

set_option maxHeartbeats 4000000 in
private lemma ker_sorted (hs : z.Live s) (ht : z.Live t) (hx : z.Width x)
    (e : z.slotCode s = z.slotCode t) (k : s.t ≤ t.t) :
    (z.ev s x).ker = (z.ev t x).ker := by
  obtain ⟨a,b,m,_⟩ := z.near_slot hs ht e
  let l := max s.a t.a
  let r := min s.b t.b
  have al : s.a =ₐ[z.G.v] l := by unfold l; (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := z.toSettings
                                             let q3 := Scale.v q2.G
                                             let q4 := max (Slot.a s) (Slot.a t)
                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                             let q7 := Tropic.Op.sub q6 q4 (HB.a (Slot.I s))
                                             let q8 := Slot.a s - q4
                                             let q9 := Tropic.Step.one q6
                                             let q10 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => HB.a (Slot.I s)) (Tropic.fork q6 2 (fun h => q4) fun h => q8))
                                                                                (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Op.sub q6 q4 (HB.a (Slot.I t))) fun h => HB.a (Slot.I t)) (Tropic.fork q6 6 (fun h => Slot.a s - Slot.a t)
                                               fun h => q9)) }
                                             have q11 := Tropic.spot_intro q6 q10 1 (HB.a (Slot.I s)) 13 rfl rfl
                                             have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 0 q7 13 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro q6 q10 2 q4 13 rfl rfl) (Tropic.Op.subRow q6 q4 (HB.a (Slot.I s)))
                                             have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 3 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q4 13 rfl rfl) _ _ q11 (Tropic.Op.subRow q6 (HB.a (Slot.I s)) q4)
                                             have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ (Tropic.Lin.rzNeg _ _ _ q13)
                                             let q16 := Tropic.Step.two q6
                                             have q17 := Tropic.spot_intro q6 q10 6 (Slot.a s - Slot.a t) 13 rfl rfl
                                             have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 4 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 5 _ 13 rfl rfl) q4 _
                                               (Tropic.spot_intro q6 q10 2 q4 13 rfl rfl) (@Tropic.Op.subRow q6 q4 _)) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ q17 _ _ (@Tropic.spot_intro q6 q10 5 _ 13 rfl rfl) _ _ q11
                                               (@Tropic.Op.subRow q6 _ _)))
                                             have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q19
                                             let q23 := q2.bar
                                             have q24 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q23 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             have q25 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q23 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q24)
                                             have q32 := Tropic.Op.maxX q6 (HB.a (Slot.I s)) (HB.a (Slot.I t))
                                             have q46 := fun (q1 : ¬AlmostEq q3 (Slot.a s) q4) => have q22 := (fun (q21 : ¬Tropic.Cmp q6 q3 q9 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q22) q25 :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 7 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q10 3 q8 13 rfl rfl)
                                               (Classical.byContradiction q22) q25 (Tropic.Mag.rootMark q6 q3) :); have q42 := (fun (q15 : Tropic.Cmp q6 q16 q8 q7) => have q27 := (Tropic.Op.maxComp q6 (HB.a (Slot.I s)) (HB.a (Slot.I t))
                                               (Tropic.Step.cmp_link _ _ _ _ q15 q26) :); have q28 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q6 q10 4 _ 13 rfl rfl) (Tropic.Step.of_zero _ _ true q27) :); have q34 := (fun
                                               (q31 : Tropic.Good q6 true true q7) => Tropic.Step.cmp_link _ _ _ _ q15 q26 (Tropic.Step.sign_zero _ _ q32 q31) :); have q36 := (fun (q18 : ¬Tropic.Promo q6 false q7 (Slot.a s - Slot.a t)) =>
                                               have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q28 (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q18) :);
                                               have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q20) _ q29 :); (Tropic.Lin.finish q6 q10 true q7 true (Tropic.Pack.spot (Nat.pow 13 0))
                                               (Tropic.spot_intro q6 q10 0 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                               (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot
                                               (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 6)))) q30 0
                                               (@Tropic.checked q6 q10 _ 13 rfl rfl) q34 :) :); have q37 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36) :); have q38 := (Tropic.Step.cmp_link _ q16 _ _ q37
                                               (Tropic.Step.cmp_link _ _ _ _ q15 q26) :); have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.plus q6 q10 q3 _ (@Tropic.Mag.weak q6 q10 q3 q16 q8 _
                                               (Tropic.spot_intro q6 q10 3 q8 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q10 0 q7 13 rfl rfl) q15 q26 (@Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q10 q3 q16 q7 _
                                               (Tropic.spot_intro q6 q10 0 q7 13 rfl rfl) _ _ q17 q37 (Tropic.Step.cmp_link _ _ _ _ q15 q26) (@Tropic.Mag.twoMark q6 q3))) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _
                                               (Tropic.spot_intro q6 q10 7 q9 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) a) q38 _ q40 (@Tropic.checked q6 q10 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :);
                                               have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q10 0 q7 13 rfl rfl) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q14)
                                               (Tropic.Pack.spot (Nat.pow 13 0)) q43 :); (Tropic.Lin.finish q6 q10 false q8 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot
                                                                                            (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))) (Tropic.Pack.spot (Nat.pow 13 0))) q44 0
                                                                                            (@Tropic.checked q6 q10 _ 13 rfl rfl) q26 :)
                                             exact Classical.byContradiction q46)
  have br : s.b =ₐ[z.G.v] r := by unfold r; (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := z.toSettings
                                             let q3 := Scale.v q2.G
                                             let q4 := min (Slot.b s) (Slot.b t)
                                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                             let q8 := Tropic.Op.sub q7 (HB.b (Slot.I s)) q4
                                             let q9 := Tropic.Step.one q7
                                             let q10 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Slot.b s - Slot.b t) (Tropic.fork q7 1 (fun h => q9) fun h => q8)) (Tropic.fork q7 4
                                               (Tropic.fork q7 3 (fun h => q4) fun h => HB.b (Slot.I s)) (Tropic.fork q7 5 (fun h => Tropic.Op.sub q7 (HB.b (Slot.I t)) q4) fun h => HB.b (Slot.I t))) }
                                             have q11 := Tropic.spot_intro q7 q10 4 (HB.b (Slot.I s)) 13 rfl rfl
                                             have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q10 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q10 3 q4 13 rfl rfl) _ _ q11 (Tropic.Op.subRow q7 (HB.b (Slot.I s)) q4)
                                             have q13 := Tropic.spot_intro q7 q10 0 (Slot.b s - Slot.b t) 13 rfl rfl
                                             have q14 := Tropic.spot_intro q7 q10 6 (HB.b (Slot.I t)) 13 rfl rfl
                                             have q15 := Tropic.Op.subRow q7 (HB.b (Slot.I s)) (HB.b (Slot.I t))
                                             have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q10 _ _ (@Tropic.spot_intro q7 q10 5 _ 13 rfl rfl) q4 _ (Tropic.spot_intro q7 q10 3 q4 13 rfl rfl) _ _
                                               (@Tropic.spot_intro q7 q10 6 _ 13 rfl rfl) (@Tropic.Op.subRow q7 _ q4)) _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q11 q15)
                                             have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q16
                                             let q20 := q2.bar
                                             have q21 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q20 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             have q22 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q20 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q21)
                                             have q25 := Tropic.spot_intro q7 q10 5 (Tropic.Op.sub q7 (HB.b (Slot.I t)) q4) 13 rfl rfl
                                             have q31 := Tropic.Op.minX q7 (HB.b (Slot.I s)) (HB.b (Slot.I t))
                                             have q38 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q9 (Slot.b s - Slot.b t)) (@Iff.refl _) b
                                             have q41 := Tropic.checked q7 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 13 2)))))) 13 rfl rfl
                                             have q43 := fun (q1 : ¬AlmostEq q3 (Slot.b s) q4) => have q19 := (fun (q18 : ¬Tropic.Cmp q7 q3 q9 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q19) q22 :); have q24 := (Tropic.Op.minComp q7 (HB.b (Slot.I s)) (HB.b (Slot.I t)) q23 :); have q26 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q25
                                               (Tropic.Step.of_zero _ _ true q24) :); have q33 := (fun (q30 : Tropic.Good q7 true true q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22
                                               (Tropic.Step.sign_zero _ _ q31 q30) :); have q35 := (fun (q5 : ¬Tropic.Promo q7 true q8 (Slot.b s - Slot.b t)) => have q27 := (Tropic.Lin.ofNotPromo q7 q10 q8 true (Slot.b s - Slot.b t)
                                               (Tropic.Pack.spot (Nat.pow 13 0)) q13 q5 :); have q28 := (Tropic.Lin.plus q7 q10 true q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q26 (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 13 0))) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q17) _ q28 :); (Tropic.Lin.finish q7 q10 true q8 true (Tropic.Pack.spot (Nat.pow 13 2))
                                               (@Tropic.spot_intro q7 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                               (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
                                               (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q29 0
                                               (@Tropic.checked q7 q10 _ 13 rfl rfl) q33 :) :); have q36 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35) :); have q37 := (Tropic.Step.cmp_link _
                                               (Tropic.Step.two q7) _ _ q36 q23 :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q10 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q10 2 q8 13 rfl rfl)
                                               (Classical.byContradiction q19) q22 (Tropic.Mag.rootMark q7 q3) :); have q40 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q7) _ _ (Tropic.spot_intro q7 q10 2 q8 13 rfl rfl) _ _ q13 q36 q23
                                               (Tropic.Mag.twoMark q7 q3) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q7 q10 1 q9 13 rfl rfl) q38 q37 _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) q41 :);
                                               (Tropic.Mag.finish _ _ q42 :)
                                             exact Classical.byContradiction q43)

  rcases lt_or_ge l r with lt|ge
  · have c : s.Cell l r := ⟨le_max_left ..,lt.le,min_le_left ..⟩
    have d : s.trim l r ≤ t := by
      rw [Slot.le_def,HB.subset,s.trim_t]
      change (t.a ≤ (s.trim l r).a ∧ (s.trim l r).b ≤ t.b) ∧ _
      rw [(c.trim lt).1,(c.trim lt).2]
      exact ⟨⟨le_max_right ..,min_le_right ..⟩,k⟩
    have cl : s.Cell s.a l := ⟨le_rfl,c.1,lt.le.trans c.2.2⟩
    have cr : s.Cell r s.b := ⟨c.1.trans lt.le,c.2.2,le_rfl⟩
    have n : (s.trim l r).mu =ₐ[z.G.v] s.mu := by
      rw [c.trim_mu lt,← s.muOn_full]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := z.toParams
       let q3 := q2.toSettings
       let q4 := Scale.v q3.G
       let q5 := Slot.muOn s (Slot.a s) (Slot.b s)
       have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
       let q10 := Tropic.Step.two q8
       let q11 := Slot.muOn s r (Slot.b s)
       let q12 := Slot.t s / Slot.a s
       let q13 := q12 * (Slot.b s - r)
       let q14 := Tropic.Step.one q8
       let q15 := Slot.muOn s l r - q5
       let q16 := HB.a (Slot.I s)
       let q17 := Tropic.Op.inv q8 q16
       let q18 := slotCap q2
       let q19 := |q11|
       let q20 := Tropic.Op.sub q8 q19 (Tropic.Op.neg q8 q11)
       let q21 := floorWide q2
       let q22 := Scale.v (Params.d q2)
       let q23 := q3.bar
       let q24 := Scale.v q3.h
       let q25 := Tropic.Op.sub q8 q11 q13
       let q26 := Tropic.Step.zero q8
       let q27 := Tropic.Op.sub q8 q19 q11
       let q28 := Slot.muOn s (Slot.a s) l
       let q29 := Tropic.Op.sub q8 (q28 + Slot.muOn s l r) (Slot.muOn s (Slot.a s) r)
       let q30 := Tropic.Op.sub q8 (Slot.muOn s (Slot.a s) r + q11) q5
       let q31 := l - Slot.a s
       let q32 := q12 * q31
       let q33 := Tropic.Op.sub q8 q28 q32
       let q34 := Tropic.Op.sub q8 (Slot.t t) q18
       let q35 := Tropic.Op.sub q8 (Slot.t s) (Slot.t t)
       let q36 := Tropic.Op.sub q8 q17 q18
       let q37 : (Tropic.Basis q8) := { base := 51, env := Tropic.fork q8 20 (Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Slot.b s - r) fun h => q14) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3
                                          (fun h => Slot.t s) fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q12) fun h => q13) (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 q18) (Tropic.fork q8 8 (fun h => q18) fun h =>
                                          Slot.t t)))) (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q20) fun h => q11) (Tropic.fork q8 12 (fun h => q21) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 q21) fun h =>
                                          q22))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => Tropic.Step.cost q8 q22) (Tropic.fork q8 16 (fun h => q23) fun h => q24)) (Tropic.fork q8 18 (fun h => Tropic.Step.cost q8 q24)
                                          (Tropic.fork q8 19 (fun h => q4) fun h => Tropic.Step.cost q8 q4))))) (Tropic.fork q8 31 (Tropic.fork q8 25 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q25) fun h => Tropic.Op.neg q8 q11)
         (Tropic.fork q8 23 (fun h => q26) (Tropic.fork q8 24 (fun h => q27) fun h => q19))) (Tropic.fork q8 28 (Tropic.fork q8 26 (fun h => q5) (Tropic.fork q8 27 (fun h => Slot.muOn s l r) fun h => q28)) (Tropic.fork q8 29 (fun h =>
         q28 + Slot.muOn s l r) (Tropic.fork q8 30 (fun h => q29) fun h => Slot.muOn s (Slot.a s) r)))) (Tropic.fork q8 36 (Tropic.fork q8 33 (Tropic.fork q8 32 (fun h => Slot.muOn s (Slot.a s) r + q11) fun h => q30) (Tropic.fork q8 34
         (fun h => q33) (Tropic.fork q8 35 (fun h => q32) fun h => q31))) (Tropic.fork q8 39 (Tropic.fork q8 37 (fun h => q16) (Tropic.fork q8 38 (fun h => l) fun h => Slot.a s - l)) (Tropic.fork q8 40 (fun h => q34) (Tropic.fork q8 41
         (fun h => q35) fun h => q36))))) }
       have q39 := @Iff.mp _ (Tropic.Good q8 true true q25) (Tropic.Op.leSub q8 q11 q13) (Slot.Cell.mu_le cr)
       have q40 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q37 21 q25 51 rfl rfl) q39
       have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q37 24 q27 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 11 q11 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 25 q19 51 rfl rfl) (Tropic.Op.subRow q8 q19 q11)
       have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q8 q37 _ (@Tropic.Lin.radd q8 q37 q20 _ (Tropic.spot_intro q8 q37 10 q20 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q37 22 _ 51 rfl rfl) q19 _
         (Tropic.spot_intro q8 q37 25 q19 51 rfl rfl) (@Tropic.Op.subRow q8 q19 _)))
       have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q37 _ _ (@Tropic.spot_intro q8 q37 22 _ 51 rfl rfl) q11 _ (@Tropic.spot_intro q8 q37 11 q11 51 rfl rfl) q26 _ (@Tropic.spot_intro q8 q37 23 q26 51 rfl rfl)
         (@Tropic.Op.negRow q8 q11)) _ q46
       have q48 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q26)
       have q49 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q8 q37 23 q26 51 rfl rfl) q48
       have q50 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q47) (Tropic.Pack.spot (Nat.pow 51 23)) q49
       have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q37 _ (@Tropic.Lin.radd q8 q37 _ _ (@Tropic.spot_intro q8 q37 22 _ 51 rfl rfl) q11 _ (Tropic.spot_intro q8 q37 11 q11 51 rfl rfl) q26 _
         (Tropic.spot_intro q8 q37 23 q26 51 rfl rfl) (@Tropic.Op.negRow q8 q11))) _ (@Tropic.Lin.rzPlus q8 q37 _ (@Tropic.Lin.rzNeg q8 q37 _ q45) _ (@Tropic.Lin.radd q8 q37 q20 _ (Tropic.spot_intro q8 q37 10 q20 51 rfl rfl) _ _
         (@Tropic.spot_intro q8 q37 22 _ 51 rfl rfl) q19 _ (Tropic.spot_intro q8 q37 25 q19 51 rfl rfl) (@Tropic.Op.subRow q8 q19 _)))
       have q55 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q26)
       have q56 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q8 q37 23 q26 51 rfl rfl) q55
       have q57 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q54) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))) q56
       have q58 := Tropic.Lin.ofGood _ _ true q27 false _ _ (Tropic.spot_intro q8 q37 11 q11 51 rfl rfl) (Slot.muOn_nonneg s (And.left (And.right cr)))
       have q59 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 11)) q58 2
       have q67 := fun (q53 : ¬Tropic.Good q8 false false q27) => have q60 := (Tropic.Step.of_zero _ q20 true (@Tropic.Op.maxComp q8 q11 _ q53) :); have q61 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _
         (Tropic.spot_intro q8 q37 10 q20 51 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10))) q61 :); have q65 := (fun (q63 : Tropic.Good q8 true true q27) =>
         have q64 := (Tropic.Step.sign_zero _ q27 (@Tropic.Op.maxX q8 q11 _) q63 :); (q53 q64 :) :);
         (Tropic.Lin.finish q8 q37 true q27 true (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.spot_intro q8 q37 24 q27 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 51 22)) (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
            (Nat.pow 51 24)) (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 22)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 25)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 11)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 51 10))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q62) 0 (@Tropic.checked q8 q37 _ 51 rfl rfl) q65 :)
       have q68 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q67)
       have q69 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q8 q37 24 q27 51 rfl rfl) q68
       have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q37 _ (@Tropic.Lin.radd q8 q37 q15 _ (Tropic.spot_intro q8 q37 2 q15 51 rfl rfl) q5 _ (@Tropic.spot_intro q8 q37 26 q5 51 rfl rfl) _ _
         (@Tropic.spot_intro q8 q37 27 _ 51 rfl rfl) (@Tropic.Op.subRow q8 _ q5)) 2) _ (@Tropic.Lin.rzTimes q8 q37 _ (@Tropic.Lin.radd q8 q37 q28 _ (@Tropic.spot_intro q8 q37 28 q28 51 rfl rfl) _ _
         (@Tropic.spot_intro q8 q37 27 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q37 29 _ 51 rfl rfl) rfl) 2)
       have q74 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q37 _ (@Tropic.Lin.radd q8 q37 q29 _ (@Tropic.spot_intro q8 q37 30 q29 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q37 31 _ 51 rfl rfl) _ _
         (@Tropic.spot_intro q8 q37 29 _ 51 rfl rfl) (@Tropic.Op.subRow q8 _ _))) 2
       have q75 := Tropic.Lin.rzPlus _ _ _ q74 _ (@Tropic.Lin.rzTimes q8 q37 _ (@Tropic.Lin.radd q8 q37 _ _ (@Tropic.spot_intro q8 q37 31 _ 51 rfl rfl) q11 _ (Tropic.spot_intro q8 q37 11 q11 51 rfl rfl) _ _
         (@Tropic.spot_intro q8 q37 32 _ 51 rfl rfl) rfl) 2)
       have q76 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q37 _ (@Tropic.Lin.radd q8 q37 q30 _ (@Tropic.spot_intro q8 q37 33 q30 51 rfl rfl) q5 _ (@Tropic.spot_intro q8 q37 26 q5 51 rfl rfl) _ _
         (@Tropic.spot_intro q8 q37 32 _ 51 rfl rfl) (@Tropic.Op.subRow q8 _ q5))) 2
       have q77 := Tropic.Lin.rzPlus _ _ _ q76 _ (@Tropic.Lin.rzNeg q8 q37 _ (@Tropic.Lin.radd q8 q37 _ _ (@Tropic.spot_intro q8 q37 22 _ 51 rfl rfl) q11 _ (Tropic.spot_intro q8 q37 11 q11 51 rfl rfl) q26 _
         (Tropic.spot_intro q8 q37 23 q26 51 rfl rfl) (@Tropic.Op.negRow q8 q11)))
       have q78 := Tropic.Lin.rzPlus _ _ _ q77 _ (@Tropic.Lin.rzPlus q8 q37 _ (@Tropic.Lin.rzNeg q8 q37 _ q45) _ (@Tropic.Lin.radd q8 q37 q20 _ (Tropic.spot_intro q8 q37 10 q20 51 rfl rfl) _ _
         (@Tropic.spot_intro q8 q37 22 _ 51 rfl rfl) q19 _ (Tropic.spot_intro q8 q37 25 q19 51 rfl rfl) (@Tropic.Op.subRow q8 q19 _)))
       have q79 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q73 _ q75) _ q78
       have q80 := Tropic.Lin.ofGood _ _ false q15 true _ _ (Tropic.spot_intro q8 q37 23 q26 51 rfl rfl) rfl
       have q82 := Tropic.spot_intro q8 q37 39 (Slot.a s - l) 51 rfl rfl
       have q84 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q37 _ (@Tropic.Lin.radd q8 q37 q31 _ (Tropic.spot_intro q8 q37 36 q31 51 rfl rfl) q16 _ (@Tropic.spot_intro q8 q37 37 q16 51 rfl rfl) l _
         (@Tropic.spot_intro q8 q37 38 l 51 rfl rfl) (@Tropic.Op.subRow q8 l q16))) _ (@Tropic.Lin.rzNeg q8 q37 _ (@Tropic.Lin.radd q8 q37 _ _ q82 l _ (@Tropic.spot_intro q8 q37 38 l 51 rfl rfl) q16 _
         (@Tropic.spot_intro q8 q37 37 q16 51 rfl rfl) (@Tropic.Op.subRow q8 q16 l)))
       have q89 := @Iff.mp _ (Tropic.Good q8 true true q33) (Tropic.Op.leSub q8 q28 q32) (Slot.Cell.mu_le cl)
       have q90 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q8 q37 34 q33 51 rfl rfl) q89
       let q96 := Scale.v q3.u
       have q97 := @Iff.mp _ (¬Tropic.Cmp q8 q96 q23 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
       let q98 := Scale.v q3.r
       have q99 := Tropic.Step.cmp_link q8 q98 q23 q14 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q97)
       have q107 := fun (q105 : ¬Tropic.Good q8 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q26 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q105)
       have q110 := fun (q108 : ¬Tropic.Good q8 true false q17) => @Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q26 q16) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q16 q17 rfl _ _)
         (@Tropic.Step.sign_cover q8 q17 q108))
       have q111 := Tropic.Step.prod_sign q8 (Slot.t s) q17 q12 (Tropic.Op.divRow q8 (Slot.t s) q16) false false (Classical.byContradiction q107) (Classical.byContradiction q110)
       let q122 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q4 q18) q21) q22) q98) q24
       have q123 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q122)
       have q124 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q123)
       have q125 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q124)
       have q129 := fun (q127 : Tropic.Good q8 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q26 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q8 (Slot.t s) true q127)
       have q132 := fun (q130 : Tropic.Good q8 false false q17) => @Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q26 q16) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q16 q17 rfl _ _)
         (@Tropic.Step.of_zero q8 q17 _ q130))
       have q133 := Tropic.Step.prod_nz q8 (Slot.t s) q17 q12 (Tropic.Op.divRow q8 (Slot.t s) q16) q129 q132
       have q134 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q37 3 (Slot.t s) 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 4 q17 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 5 q12 51 rfl rfl) (Tropic.Op.divRow q8 (Slot.t s) q16) q133
       have q136 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q124)
       have q137 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q37 7 _ 51 rfl rfl) q136
       have q138 := @Iff.mp _ (¬Tropic.Cmp q8 q96 q18 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
       have q139 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q8 q37 8 q18 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q37 7 _ 51 rfl rfl) (Tropic.Step.cost_lb q8 q18) (Tropic.Step.cmp_z _ _ _ _ q138) (Tropic.Mag.twoMark q8 q122)
       have q140 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q137 2) _ (Tropic.Mag.times _ _ _ _ q139 2)
       have q144 := @Iff.mp _ (Tropic.Good q8 true true q34) (Tropic.Op.leSub q8 (Slot.t t) q18) (@And.right _ _ (@And.right _ _ ht))
       have q145 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (Tropic.spot_intro q8 q37 40 q34 51 rfl rfl) q144
       have q149 := fun (q142 : ¬Tropic.Promo q8 true (Slot.t t) q18) => have q143 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q37 8 q18 51 rfl rfl) q142 :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 51 8))) q143 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 40))) q145 :); have q147 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q37 _ _ _ (@Tropic.Lin.radd q8 q37 q34 _
         (@Tropic.spot_intro q8 q37 40 q34 51 rfl rfl) q18 _ (Tropic.spot_intro q8 q37 8 q18 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 9 (Slot.t t) 51 rfl rfl) (@Tropic.Op.subRow q8 _ q18))) _ q146 :);
         (Tropic.Lin.finish q8 q37 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.spot_intro q8 q37 9 (Slot.t t) 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 40))
            (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 40))))) q147 0
            (@Tropic.checked q8 q37 _ 51 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q26 _) (@Slot.t_pos t)) :)
       have q150 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q149)
       have q153 := fun (q151 : Tropic.Good q8 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q8 true true (Slot.t t)) (Tropic.Op.ltNot q8 q26 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q8 (Slot.t t) true q151)
       have q154 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q8 q37 9 (Slot.t t) 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 8 q18 51 rfl rfl) q150 q153 (Tropic.Mag.twoMark q8 q122)
       have q157 := @Iff.mp _ (Tropic.Good q8 true true q35) (Tropic.Op.leSub q8 (Slot.t s) (Slot.t t)) k
       have q158 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q8 q37 41 q35 51 rfl rfl) q157
       have q162 := fun (q155 : ¬Tropic.Cmp q8 q10 (Slot.t s) (Slot.t t)) => have q156 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q37 9 (Slot.t t) 51 rfl rfl) q155 :); have q159 := (Tropic.Lin.plus _ _ _ _
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9))) q156 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 41))) q158 :); have q160 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q37 _ _ _ (@Tropic.Lin.radd q8 q37 q35 _
         (@Tropic.spot_intro q8 q37 41 q35 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 9 (Slot.t t) 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 3 (Slot.t s) 51 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ q159 :);
         (Tropic.Lin.finish q8 q37 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.spot_intro q8 q37 3 (Slot.t s) 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 41))
            (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 41))))) q160 0
            (@Tropic.checked q8 q37 _ 51 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q26 (Slot.t s)) (Slot.t_pos s)) :)
       have q163 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q37 3 (Slot.t s) 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 9 (Slot.t t) 51 rfl rfl) (Classical.byContradiction q162) q129 (Tropic.Mag.twoMark q8 q122)
       have q166 := @Iff.mp _ (Tropic.Good q8 true true q36) (Tropic.Op.leSub q8 q17 q18) (@And.left _ _ (@And.right _ _ hs))
       have q167 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q8 q37 42 q36 51 rfl rfl) q166
       have q172 := fun (q170 : Tropic.Good q8 true true q17) => @Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q26 q16) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q16 q17 rfl _ _) q170)
       have q174 := fun (q164 : ¬Tropic.Cmp q8 q10 q17 q18) => have q165 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q37 8 q18 51 rfl rfl) q164 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 51 8))) q165 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 42))) q167 :); have q169 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q37 _ q17 _ (@Tropic.Lin.radd q8 q37 q36 _
         (@Tropic.spot_intro q8 q37 42 q36 51 rfl rfl) q18 _ (Tropic.spot_intro q8 q37 8 q18 51 rfl rfl) q17 _ (Tropic.spot_intro q8 q37 4 q17 51 rfl rfl) (@Tropic.Op.subRow q8 q17 q18))) _ q168 :);
         (Tropic.Lin.finish q8 q37 true q17 true (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.spot_intro q8 q37 4 q17 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 42)) (Tropic.Pack.spot
            (Nat.pow 51 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 42))))) q169 0
            (@Tropic.checked q8 q37 _ 51 rfl rfl) q172 :)
       have q175 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q37 4 q17 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 8 q18 51 rfl rfl) (Classical.byContradiction q174) q132 (Tropic.Mag.twoMark q8 q122)
       have q176 := Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q163 _ q175)
       have q180 := @Iff.mp _ (¬Tropic.Cmp q8 q18 q21 q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
       have q181 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q37 1 q14 51 rfl rfl)
       have q182 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q37 13 _ 51 rfl rfl) (@Tropic.Mag.rightMark q8 q122 _ q21 q124)
       have q183 := @Iff.mp _ (¬Tropic.Cmp q8 q96 q21 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
       have q184 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q8 q37 12 q21 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q37 13 _ 51 rfl rfl) (Tropic.Step.cost_lb q8 q21) (Tropic.Step.cmp_z _ _ _ _ q183) (Tropic.Mag.twoMark q8 q122)
       have q185 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q122 _ q181) _ (Tropic.Mag.plus _ _ _ _ q182 _ q184)
       have q186 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q37 1 q14 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 12 q21 51 rfl rfl) q180 q99 _ q185 (@Tropic.checked q8 q37 _ 51 rfl rfl)
       have q187 := @Iff.mp _ (¬Tropic.Cmp q8 q21 q22 q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
       have q188 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q122 _ q181) _ (@Tropic.Mag.plus q8 q37 q122 _ (@Tropic.Mag.marked q8 q37 q122 q22 _ (@Tropic.spot_intro q8 q37 15 _ 51 rfl rfl) (@Tropic.Mag.rightMark q8 q122 _ q22
         (Tropic.Mag.leftMark _ _ _ _ q123))) _ (@Tropic.Mag.weak q8 q37 q122 q10 q22 _ (Tropic.spot_intro q8 q37 14 q22 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q37 15 _ 51 rfl rfl) (@Tropic.Step.cost_lb q8 q22)
         (@Tropic.Step.cmp_z q8 q21 q22 q14 q187) (Tropic.Mag.twoMark q8 q122)))
       have q189 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q37 1 q14 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 14 q22 51 rfl rfl) q187 q99 _ q188 (@Tropic.checked q8 q37 _ 51 rfl rfl)
       have q191 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q37 16 q23 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 1 q14 51 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q97)
         (@Tropic.Mag.rightMark q8 q122 _ q98 q123)
       have q192 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q37 1 q14 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 16 q23 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q99 _ q191
         (@Tropic.checked q8 q37 _ 51 rfl rfl)
       have q193 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
       have q194 := @Iff.mp _ (¬Tropic.Cmp q8 q98 q24 q14) (@Iff.refl _) (And.left (And.right q193))
       have q195 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q122 _ q181) _ (@Tropic.Mag.plus q8 q37 q122 _ (@Tropic.Mag.marked q8 q37 q122 q24 _ (@Tropic.spot_intro q8 q37 18 _ 51 rfl rfl) (@Tropic.Mag.rightMark q8 q122 _ q24
         (Tropic.Mag.rootMark q8 q122))) _ (@Tropic.Mag.weak q8 q37 q122 q10 q24 _ (Tropic.spot_intro q8 q37 17 q24 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q37 18 _ 51 rfl rfl) (@Tropic.Step.cost_lb q8 q24)
         (@Tropic.Step.cmp_z q8 q98 q24 q14 q194) (Tropic.Mag.twoMark q8 q122)))
       have q196 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q37 1 q14 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 17 q24 51 rfl rfl) q194 q99 _ q195 (@Tropic.checked q8 q37 _ 51 rfl rfl)
       have q198 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q37 20 _ 51 rfl rfl) q125
       have q199 := @Iff.mp _ (¬Tropic.Cmp q8 q24 q4 q14) (@Iff.refl _) (@And.right _ _ (And.right q193))
       have q200 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q8 q37 19 q4 51 rfl rfl) _ _ (@Tropic.spot_intro q8 q37 20 _ 51 rfl rfl) (Tropic.Step.cost_lb q8 q4) (Tropic.Step.cmp_z _ _ _ _ q199) (Tropic.Mag.twoMark q8 q122)
       have q201 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q122 _ q181) _ (Tropic.Mag.plus _ _ _ _ q198 _ q200)
       have q202 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q37 1 q14 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 19 q4 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q193))) q99 _ q201
         (@Tropic.checked q8 q37 _ 51 rfl rfl)
       have q209 := Tropic.Op.eqSub q8 (q28 + Slot.muOn s l r) (Slot.muOn s (Slot.a s) r)
       have q210 := @Iff.mp _ (Tropic.Good q8 false false q29) q209 (Slot.muOn_add s (Slot.a s) l r)
       have q211 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q37 30 q29 51 rfl rfl) q210
       have q212 := Tropic.Lin.times q8 q37 false q15 (Tropic.Pack.spot (Nat.pow 51 30)) q211 2
       have q213 := @Iff.mp _ (Tropic.Good q8 false false q30) (@Tropic.Op.eqSub q8 _ q5) (Slot.muOn_add s (Slot.a s) r (Slot.b s))
       have q214 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q37 33 q30 51 rfl rfl) q213
       have q215 := Tropic.Lin.times q8 q37 false q15 (Tropic.Pack.spot (Nat.pow 51 33)) q214 2
       have q216 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q37 24 q27 51 rfl rfl) (Classical.byContradiction q67)
       have q240 := Tropic.spot_intro q8 q37 0 (Slot.b s - r) 51 rfl rfl
       have q241 := @Iff.mp _ (¬Tropic.Cmp q8 q4 q14 (Slot.b s - r)) (@Iff.refl _) br
       have q242 := Tropic.checked q8 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 51 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))) (Tropic.Pack.plus
         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8)))) 2)))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 51 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 6)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 51 11))))))))) 51 rfl rfl
       have q247 := fun (q1 : ¬AlmostEq q4 (Slot.muOn s l r) q5) => have q95 := (fun (q94 : ¬Tropic.Cmp q8 q4 q14 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q94) :); have q100 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q95) q99 :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q37 1 q14 51 rfl rfl) _ _ (Tropic.spot_intro q8 q37 2 q15 51 rfl rfl) (Classical.byContradiction q95) q99 q125 :);
         have q135 := (Tropic.Mag.plus _ _ _ _ q126 _ (Tropic.Mag.ofUnit _ _ q122 _ q134) :); have q204 := (fun (q81 : Tropic.Cmp q8 q10 q15 q28) => have q102 := (fun (q93 : Tropic.Good q8 true true q28) =>
         have q101 := (Tropic.Step.sign_zero q8 q28 (Slot.muOn_nonneg s (And.left (And.right cl))) q93 :); (Tropic.Step.cmp_link _ _ _ _ q81 q100 q101 :) :); have q104 := (fun (q87 : ¬Tropic.Promo q8 true q28 q32) =>
         have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q37 35 q32 51 rfl rfl) q87 :); have q91 := (Tropic.Lin.plus q8 q37 true q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 35))) q88 (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 51 34))) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q37 _ q28 _ (@Tropic.Lin.radd q8 q37 q33 _ (@Tropic.spot_intro q8 q37 34 q33 51 rfl rfl) q32 _
         (@Tropic.spot_intro q8 q37 35 q32 51 rfl rfl) q28 _ (Tropic.spot_intro q8 q37 28 q28 51 rfl rfl) (@Tropic.Op.subRow q8 q28 q32))) _ q91 :); (Tropic.Lin.finish q8 q37 true q28 true (Tropic.Pack.spot (Nat.pow 51 28))
         (Tropic.spot_intro q8 q37 28 q28 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 34)) (Tropic.Pack.spot (Nat.pow 51 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 28))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 34))))) q92 0 (@Tropic.checked q8 q37 _ 51 rfl rfl) q102 :) :); have q114 := (fun
         (q86 : Tropic.Good q8 true true q31) => have q112 := (Tropic.Step.prod_sign q8 q12 q31 q32 rfl false true q111 q86 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q104) q112 :) :); have q116 := (fun
         (q83 : ¬Tropic.Cmp q8 q10 q31 (Slot.a s - l)) => have q85 := (Tropic.Lin.plus q8 q37 true q31 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 36)) (Tropic.Pack.spot
         (Nat.pow 51 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 38))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 39)) (Tropic.Pack.spot (Nat.pow 51 38))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 51 37)))))) (Tropic.Lin.ofZero _ _ true q31 _ q84) (Tropic.Pack.spot (Nat.pow 51 39)) (Tropic.Lin.ofSmall _ _ true _ false _ _ q82 q83) :); (Tropic.Lin.finish q8 q37 true q31 true (Tropic.Pack.spot
         (Nat.pow 51 36)) (Tropic.spot_intro q8 q37 36 q31 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 36)) (Tropic.Pack.spot (Nat.pow 51 37)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 38))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 39)) (Tropic.Pack.spot (Nat.pow 51 38))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 51 37)))))) (Tropic.Pack.spot (Nat.pow 51 39))) q85 0 (@Tropic.checked q8 q37 _ 51 rfl rfl) q114 :) :); have q118 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q104) :); have q120 := (fun
         (q117 : Tropic.Good q8 false false q31) => Tropic.Step.cmp_link _ q10 _ _ q118 (Tropic.Step.cmp_link _ _ _ _ q81 q100) (Tropic.Step.prod_right q8 q12 q31 q32 rfl q117) :); have q121 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q116) q120 :); have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q37 q122 _ (@Tropic.Mag.ofMul q8 q37 q12 _ (Tropic.spot_intro q8 q37 5 q12 51 rfl rfl) q31 _
         (Tropic.spot_intro q8 q37 36 q31 51 rfl rfl) q32 _ (Tropic.spot_intro q8 q37 35 q32 51 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q10 q28 q32 q118 (Tropic.Step.cmp_link _ _ _ _ q81 q100)))) _ q140 :);
         have q177 := (Tropic.Mag.plus _ _ _ _ q176 _ (@Tropic.Mag.plus q8 q37 q122 _ (@Tropic.Mag.weak q8 q37 q122 q10 q15 _ (Tropic.spot_intro q8 q37 2 q15 51 rfl rfl) q28 _ (Tropic.spot_intro q8 q37 28 q28 51 rfl rfl) q81 q100
         (Tropic.Mag.twoMark q8 q122)) _ (@Tropic.Mag.plus q8 q37 q122 _ (@Tropic.Mag.weak q8 q37 q122 q10 q31 _ (Tropic.spot_intro q8 q37 36 q31 51 rfl rfl) _ _ q82 (Classical.byContradiction q116) q120 (Tropic.Mag.twoMark q8 q122)) _
         (@Tropic.Mag.weak q8 q37 q122 q10 q28 _ (Tropic.spot_intro q8 q37 28 q28 51 rfl rfl) q32 _ (Tropic.spot_intro q8 q37 35 q32 51 rfl rfl) q118 (Tropic.Step.cmp_link _ _ _ _ q81 q100) (Tropic.Mag.twoMark q8 q122)))) :);
         have q178 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q135 _ q141) _ q177 :); have q179 := (Tropic.Mag.forceOut _ _ _ _ _ _ q82 _ _ (Tropic.spot_intro q8 q37 1 q14 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) al) q121 _ q178
         (@Tropic.checked q8 q37 _ 51 rfl rfl) :); have q190 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q179 q186) q189 :); have q197 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q190 q192) q196 :);
         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q197 q202) :) :); have q205 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q37 28 q28 51 rfl rfl) q204 :); have q206 := (Tropic.Lin.times _ _ _ _
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 28))) q205 2 :); have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))) q80 _ q206 :); have q208 := (Tropic.Lin.plus _ _ _ _ _
         (Tropic.Lin.ofZero _ _ false q15 _ q79) _ q207 :); have q221 := (fun (q72 : ¬Tropic.Cmp q8 q10 q15 q20) => have q217 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q37 10 q20 51 rfl rfl) q72 :);
         have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 24)) q216 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10))) q217 :); have q219 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q212 _ q215) _ q218 :);
         (Tropic.Lin.finish q8 q37 false q15 false (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.spot_intro q8 q37 2 q15 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.spot (Nat.pow 51 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 27)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 51 28)) (Tropic.Pack.spot (Nat.pow 51 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 29)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 51 30)) (Tropic.Pack.spot (Nat.pow 51 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 29))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 31))
         (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 32)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 51 33)) (Tropic.Pack.spot (Nat.pow 51 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 32))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 22)) (Tropic.Pack.spot
         (Nat.pow 51 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot (Nat.pow 51 11)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 25)))))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 28))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
         (Nat.pow 51 30)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 33)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))))) (Tropic.Lin.plus _ _ _ _ _ q208 _ q219) 1
         (@Tropic.checked q8 q37 _ 51 rfl rfl) q100 :) :); have q224 := (fun (q71 : Tropic.Good q8 true true q20) => have q222 := (Tropic.Step.sign_zero _ q20 (@Tropic.Op.maxY q8 q11 _) q71 :); (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q221) q100 q222 :) :); have q226 := (fun (q44 : ¬Tropic.Cmp q8 q10 q20 q11) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q37 11 q11 51 rfl rfl) q44 :);
         have q52 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) q51 2 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))) q69 :);
         (Tropic.Lin.finish q8 q37 true q20 true (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.spot_intro q8 q37 10 q20 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 51 22)) (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot
         (Nat.pow 51 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 25)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 51 25))))))) (Tropic.Pack.spot (Nat.pow 51 23))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24)))))
         (Tropic.Lin.plus _ _ _ _ _ q50 _ q70) 0 (@Tropic.checked q8 q37 _ 51 rfl rfl) q224 :) :); have q227 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q221) q100 :); have q230 := (fun
         (q43 : Tropic.Good q8 true true q11) => have q228 := (Tropic.Step.sign_zero q8 q11 (Slot.muOn_nonneg s (And.left (And.right cr))) q43 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q226) q227 q228 :) :);
         have q232 := (fun (q9 : ¬Tropic.Cmp q8 q10 q11 q13) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q37 6 q13 51 rfl rfl) q9 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 51 6))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ q11 _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 21 _ 51 rfl rfl) q13 _
         (@Tropic.spot_intro q8 _ 6 q13 51 rfl rfl) q11 _ (@Tropic.spot_intro q8 _ 11 q11 51 rfl rfl) (@Tropic.Op.subRow q8 q11 q13))) _ q41 :); (Tropic.Lin.finish q8 q37 true q11 true (Tropic.Pack.spot (Nat.pow 51 11))
         (@Tropic.spot_intro q8 _ 11 q11 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))))) q42 0 (@Tropic.checked q8 q37 _ 51 rfl rfl) q230 :) :); have q233 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q226) q227 :); have q236 := (fun (q6 : Tropic.Good q8 false false (Slot.b s - r)) => have q234 := (Tropic.Step.prod_right q8 q12 (Slot.b s - r) q13 rfl q6 :); (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q232) q233 q234 :) :); have q237 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q37 q122 _ (@Tropic.Mag.ofMul q8 q37 q12 _ (Tropic.spot_intro q8 q37 5 q12 51 rfl rfl) _ _
         (@Tropic.spot_intro q8 q37 0 _ 51 rfl rfl) q13 _ (Tropic.spot_intro q8 q37 6 q13 51 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q10 q11 q13 (Classical.byContradiction q232) q233))) _ q140 :); have q238 := (Tropic.Mag.plus _ _ _ _ q176 _
         (@Tropic.Mag.plus q8 q37 q122 _ (@Tropic.Mag.weak q8 q37 q122 q10 q15 _ (Tropic.spot_intro q8 q37 2 q15 51 rfl rfl) q20 _ (Tropic.spot_intro q8 q37 10 q20 51 rfl rfl) (Classical.byContradiction q221) q100
         (Tropic.Mag.twoMark q8 q122)) _ (@Tropic.Mag.plus q8 q37 q122 _ (@Tropic.Mag.weak q8 q37 q122 q10 q20 _ (Tropic.spot_intro q8 q37 10 q20 51 rfl rfl) q11 _ (Tropic.spot_intro q8 q37 11 q11 51 rfl rfl)
         (Classical.byContradiction q226) q227 (Tropic.Mag.twoMark q8 q122)) _ (@Tropic.Mag.weak q8 q37 q122 q10 q11 _ (Tropic.spot_intro q8 q37 11 q11 51 rfl rfl) q13 _ (Tropic.spot_intro q8 q37 6 q13 51 rfl rfl)
         (Classical.byContradiction q232) q233 (Tropic.Mag.twoMark q8 q122)))) :); have q239 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q135 _ q237) _ q238 :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _ q240 _ _
         (Tropic.spot_intro q8 q37 1 q14 51 rfl rfl) q241 q236 _ q239 q242 :); have q244 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q243 q186) q189 :); have q245 := (Tropic.Mag.joinOut _ _ _ _
         (Tropic.Mag.joinOut _ _ _ _ q244 q192) q196 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q245 q202) :)
       exact Classical.byContradiction q247)
    exact (z.ker_trim hx hs (s.trim_le l r) n).symm.trans (z.ker_trim hx ht d (by (set_option backward.isDefEq.respectTransparency false in
                                                                                   let q2 := z.toSettings
                                                                                   let q3 := Scale.v q2.G
                                                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                   let q7 := Tropic.Step.two q6
                                                                                   let q8 := Slot.mu (Slot.trim s l r) - Slot.mu t
                                                                                   let q9 := Slot.mu (Slot.trim s l r) - Slot.mu s
                                                                                   have q10 := Tropic.Op.subRow q6 (Slot.t s * Slot.ell s) (Slot.t t * Slot.ell t)
                                                                                   let q11 := Tropic.Step.one q6
                                                                                   let q12 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => q11) fun h => q8))
                                                                                                                      (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Slot.t t * Slot.ell t) fun h => Slot.t (Slot.trim s l r) * Slot.ell
                                                                                     (Slot.trim s l r)) (Tropic.fork q6 5 (fun h => Slot.mu s - Slot.mu t) fun h => Slot.t s * Slot.ell s)) }
                                                                                   have q13 := Tropic.spot_intro q6 q12 5 (Slot.mu s - Slot.mu t) 13 rfl rfl
                                                                                   have q14 := Tropic.spot_intro q6 q12 3 (Slot.t t * Slot.ell t) 13 rfl rfl
                                                                                   have q15 := Tropic.spot_intro q6 q12 6 (Slot.t s * Slot.ell s) 13 rfl rfl
                                                                                   have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q10)
                                                                                   have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q12 q9 _ (@Tropic.spot_intro q6 q12 0 q9 13 rfl rfl) _ _ q15 _ _
                                                                                     (@Tropic.spot_intro q6 q12 4 _ 13 rfl rfl) (@Tropic.Op.subRow q6 _ _))
                                                                                   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ q8 _ (@Tropic.spot_intro q6 _ 2 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 13 rfl rfl) _ _
                                                                                     (@Tropic.spot_intro q6 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                                                                   let q22 := q2.bar
                                                                                   have q23 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q22 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                   have q24 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q22 q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q23)
                                                                                   have q34 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q11 q9) (@Iff.refl _) n
                                                                                   have q37 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
                                                                                     (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                                                                                   have q39 := fun (q1 : ¬AlmostEq q3 (Slot.mu (Slot.trim s l r)) (Slot.mu t)) => have q21 := (fun (q20 : ¬Tropic.Cmp q6 q3 q11 q8) => q1 (@Iff.mpr _ _
                                                                                     (@Iff.refl _) q20) :); have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 :); have q27 := (fun (q19 : Tropic.Cmp q6 q7 q8
                                                                                     (Slot.mu s - Slot.mu t)) => have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q6 q12 1 q11 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) m)
                                                                                     (Tropic.Step.cmp_link _ _ _ _ q19 q25) _ (@Tropic.Mag.plus q6 q12 q3 _ (@Tropic.Mag.weak q6 q12 q3 q3 q11 _
                                                                                     (Tropic.spot_intro q6 q12 1 q11 13 rfl rfl) q8 _ (@Tropic.spot_intro q6 q12 2 q8 13 rfl rfl) (Classical.byContradiction q21) q24
                                                                                     (@Tropic.Mag.rootMark q6 q3)) _ (@Tropic.Mag.weak q6 q12 q3 q7 q8 _ (@Tropic.spot_intro q6 q12 2 q8 13 rfl rfl) _ _ q13 q19 q25
                                                                                     (@Tropic.Mag.twoMark q6 q3))) (@Tropic.checked q6 q12 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :); have q32 := (fun
                                                                                     (q4 : ¬Tropic.Cmp q6 q7 q8 q9) => have q28 := (Tropic.Lin.ofSmall q6 q12 false q8 false q9 (Tropic.Pack.spot (Nat.pow 13 0))
                                                                                     (Tropic.spot_intro q6 q12 0 q9 13 rfl rfl) q4 :); have q29 := (Tropic.Lin.plus q6 q12 false q8 (Tropic.Pack.spot (Nat.pow 13 5))
                                                                                     (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q27) (Tropic.Pack.spot (Nat.pow 13 0)) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _
                                                                                     (Tropic.Lin.ofZero _ _ false q8 _ q18) _ q29 :); (Tropic.Lin.finish q6 q12 false q8 false (Tropic.Pack.spot (Nat.pow 13 2))
                                                                                     (@Tropic.spot_intro q6 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                                                                                     (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))))
                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0)))) q30 0
                                                                                     (@Tropic.checked q6 q12 _ 13 rfl rfl) q25 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q25 :);
                                                                                     have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q8 13 rfl rfl)
                                                                                     (Classical.byContradiction q21) q24 (Tropic.Mag.rootMark q6 q3) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 2 q8 13 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q6 q12 0 q9 13 rfl rfl) (Classical.byContradiction q32) q25 (Tropic.Mag.twoMark q6 q3) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                     (Tropic.spot_intro q6 q12 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q11 13 rfl rfl) q34 q33 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) q37 :);
                                                                                     (Tropic.Mag.finish _ _ q38 :)
                                                                                   exact Classical.byContradiction q39)))
  · have n : s.mu =ₐ[z.G.v] (0 : ℝˢ) := by
      have h := s.full.mu_le; rw [s.muOn_full] at h; (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := z.toParams
                                                      let q3 := q2.toSettings
                                                      let q4 := Scale.v q3.G
                                                      have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                      let q8 := Slot.b s - Slot.a s
                                                      let q9 := HB.a (Slot.I s)
                                                      let q10 := Tropic.Step.one q7
                                                      let q11 := Slot.mu s - 0
                                                      let q12 := (Slot.a s)⁻¹
                                                      let q13 := Slot.t s / Slot.a s * q8
                                                      let q14 := slotCap q2
                                                      let q15 := floorWide q2
                                                      let q16 := Scale.v (d q2)
                                                      let q17 := q3.bar
                                                      let q18 := Scale.v q3.h
                                                      let q19 := Tropic.Op.sub q7 r l
                                                      let q20 := Tropic.Op.sub q7 (Slot.t t) q14
                                                      let q21 := Tropic.Op.sub q7 (Slot.t s) (Slot.t t)
                                                      let q22 := Tropic.Op.sub q7 q12 q14
                                                      let q23 := Tropic.Step.zero q7
                                                      let q24 := Slot.t s * Slot.ell s
                                                      let q25 := Tropic.Op.sub q7 q24 q13
                                                      let q26 : (Tropic.Basis q7) := { base := 25, env := Tropic.fork q7 15 (Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Slot.b s - r) fun h => q10)
                                                                                         (Tropic.fork q7 2 (fun h => q11) fun h => Slot.t s)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q12) fun h => Slot.t s / Slot.a s) (Tropic.fork q7 6
                                                                                         (fun h => q8) fun h => q13))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q14) fun h => q14)
                                                                                         (Tropic.fork q7 10 (fun h => q15) fun h => Tropic.Step.cost q7 q15)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q16) fun h =>
                                                                                         Tropic.Step.cost q7 q16) (Tropic.fork q7 14 (fun h => q17) fun h => q18)))) (Tropic.fork q7 23 (Tropic.fork q7 19 (Tropic.fork q7 17 (Tropic.fork q7 16
                                                        (fun h => Tropic.Step.cost q7 q18) fun h => q4) (Tropic.fork q7 18 (fun h => Tropic.Step.cost q7 q4) fun h => Slot.a s - l)) (Tropic.fork q7 21 (Tropic.fork q7 20 (fun h => l) fun h =>
                                                        q9) (Tropic.fork q7 22 (fun h => r) fun h => HB.b (Slot.I s)))) (Tropic.fork q7 27 (Tropic.fork q7 25 (Tropic.fork q7 24 (fun h => q19) fun h => q20) (Tropic.fork q7 26 (fun h =>
                                                        Slot.t t) fun h => q21)) (Tropic.fork q7 29 (Tropic.fork q7 28 (fun h => q22) fun h => q23) (Tropic.fork q7 30 (fun h => q24) fun h => q25)))) }
                                                      have q27 := Tropic.spot_intro q7 q26 19 (Slot.a s - l) 25 rfl rfl
                                                      have q28 := Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro q7 q26 20 l 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 21 q9 25 rfl rfl) (Tropic.Op.subRow q7 q9 l)
                                                      have q29 := Tropic.spot_intro q7 q26 0 (Slot.b s - r) 25 rfl rfl
                                                      have q30 := Tropic.spot_intro q7 q26 23 (HB.b (Slot.I s)) 25 rfl rfl
                                                      have q31 := Tropic.Lin.radd _ _ _ _ q29 _ _ (Tropic.spot_intro q7 q26 22 r 25 rfl rfl) _ _ q30 (Tropic.Op.subRow q7 (HB.b (Slot.I s)) r)
                                                      have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ q31
                                                      have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q26 24 q19 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 20 l 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 22 r 25 rfl rfl)
                                                        (Tropic.Op.subRow q7 r l)
                                                      have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q8 _ (@Tropic.spot_intro q7 q26 6 q8 25 rfl rfl) q9 _
                                                        (Tropic.spot_intro q7 q26 21 q9 25 rfl rfl) _ _ q30 (@Tropic.Op.subRow q7 _ q9)))
                                                      have q35 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q34)
                                                      have q40 := fun (q37 : Tropic.Good q7 false false q8) => have q38 := (@Iff.mpr _ (Tropic.Good q7 true true q8) (Tropic.Op.leSub q7 (HB.b (Slot.I s)) q9)
                                                        (Tropic.Step.of_zero q7 q8 true q37) :); (Iff.mp (Tropic.Op.ltNot q7 q9 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) q38 :)
                                                      let q41 := Tropic.Step.two q7
                                                      let q45 := Scale.v q3.u
                                                      have q46 := @Iff.mp _ (¬Tropic.Cmp q7 q45 q17 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                      let q47 := Scale.v q3.r
                                                      have q48 := Tropic.Step.cmp_link q7 q47 q17 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q46)
                                                      let q49 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q4 q14) q15) q16) q47) q18
                                                      have q50 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q49)
                                                      have q51 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q50)
                                                      have q52 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q51)
                                                      have q54 := Tropic.spot_intro q7 q26 5 (Slot.t s / Slot.a s) 25 rfl rfl
                                                      have q57 := fun (q55 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q23 (Slot.t s)) (Slot.t_pos s)
                                                        (Tropic.Step.of_zero q7 (Slot.t s) true q55)
                                                      have q60 := fun (q58 : Tropic.Good q7 false false q12) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q23 q9) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                        (@Tropic.Step.inv_good q7 q9 q12 rfl _ _) (@Tropic.Step.of_zero q7 q12 _ q58))
                                                      have q61 := Tropic.Step.prod_nz q7 (Slot.t s) q12 (Slot.t s / Slot.a s) (Tropic.Op.divRow q7 (Slot.t s) q9) q57 q60
                                                      have q62 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q26 3 (Slot.t s) 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 4 q12 25 rfl rfl) _ _ q54 (Tropic.Op.divRow q7 (Slot.t s) q9) q61
                                                      have q64 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q51)
                                                      have q65 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q26 8 _ 25 rfl rfl) q64
                                                      have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q26 q49 _ (@Tropic.Mag.ofMul q7 q26 _ _ q54 q8 _ (@Tropic.spot_intro q7 q26 6 q8 25 rfl rfl) q13 _
                                                        (@Tropic.spot_intro q7 q26 7 q13 25 rfl rfl) rfl (@Tropic.Step.prod_nz q7 _ q8 q13 rfl q61 q40))) _ (Tropic.Mag.times _ _ _ _ q65 2)
                                                      have q67 := @Iff.mp _ (¬Tropic.Cmp q7 q45 q14 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                      have q68 := Tropic.spot_intro q7 q26 8 (Tropic.Step.cost q7 q14) 25 rfl rfl
                                                      have q69 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q7 q26 9 q14 25 rfl rfl) _ _ q68 (Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Mag.twoMark q7 q49)
                                                      have q73 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (@Tropic.Lin.rzPlus q7 q26 _ (@Tropic.Lin.radd q7 q26 q20 _ (@Tropic.spot_intro q7 q26 25 q20 25 rfl rfl) q14 _
                                                        (Tropic.spot_intro q7 q26 9 q14 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 26 _ 25 rfl rfl) (@Tropic.Op.subRow q7 _ q14)) _ (@Tropic.Lin.radd q7 q26 q21 _
                                                        (@Tropic.spot_intro q7 q26 27 q21 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 26 _ 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 3 (Slot.t s) 25 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
                                                      have q76 := @Iff.mp _ (Tropic.Good q7 true true q20) (Tropic.Op.leSub q7 (Slot.t t) q14) (@And.right _ _ (@And.right _ _ ht))
                                                      have q77 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q26 25 q20 25 rfl rfl) q76
                                                      have q78 := @Iff.mp _ (Tropic.Good q7 true true q21) (Tropic.Op.leSub q7 (Slot.t s) (Slot.t t)) k
                                                      have q79 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q26 27 q21 25 rfl rfl) q78
                                                      have q80 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 25))) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 27))) q79
                                                      have q82 := fun (q72 : ¬Tropic.Promo q7 true (Slot.t s) q14) => have q74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 9 q14 25 rfl rfl) q72 :);
                                                        have q75 := (Tropic.Lin.plus _ _ _ _ _ q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q74 :);
                                                        (Tropic.Lin.finish q7 q26 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q7 q26 3 (Slot.t s) 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 25)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 26))))
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 27)) (Tropic.Pack.spot (Nat.pow 25 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 27)))))
                                                           (Tropic.Lin.plus _ _ _ _ _ q75 _ q80) 0 (@Tropic.checked q7 q26 _ 25 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q23 (Slot.t s)) (Slot.t_pos s)) :)
                                                      have q83 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q82)
                                                      have q84 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q7 q26 3 (Slot.t s) 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 9 q14 25 rfl rfl) q83 q57 (Tropic.Mag.twoMark q7 q49)
                                                      have q87 := @Iff.mp _ (Tropic.Good q7 true true q22) (Tropic.Op.leSub q7 q12 q14) (@And.left _ _ (@And.right _ _ hs))
                                                      have q88 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q26 28 q22 25 rfl rfl) q87
                                                      have q93 := fun (q91 : Tropic.Good q7 true true q12) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q23 q9) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                        (@Tropic.Step.inv_good q7 q9 q12 rfl _ _) q91)
                                                      have q95 := fun (q85 : ¬Tropic.Cmp q7 q41 q12 q14) => have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q26 9 q14 25 rfl rfl) q85 :);
                                                        have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q86 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 28))) q88 :);
                                                        have q90 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q26 _ q12 _ (@Tropic.Lin.radd q7 q26 q22 _ (@Tropic.spot_intro q7 q26 28 q22 25 rfl rfl) q14 _
                                                        (Tropic.spot_intro q7 q26 9 q14 25 rfl rfl) q12 _ (Tropic.spot_intro q7 q26 4 q12 25 rfl rfl) (@Tropic.Op.subRow q7 q12 q14))) _ q89 :);
                                                        (Tropic.Lin.finish q7 q26 true q12 true (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q7 q26 4 q12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 25 28)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 28))))) q90 0 (@Tropic.checked q7 q26 _ 25 rfl rfl) q93 :)
                                                      have q96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 4 q12 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 9 q14 25 rfl rfl) (Classical.byContradiction q95) q60
                                                        (Tropic.Mag.twoMark q7 q49)
                                                      have q98 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q26 31 q25 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 7 q13 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 30 q24 25 rfl rfl)
                                                        (Tropic.Op.subRow q7 q24 q13)
                                                      have q99 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q11 _ (Tropic.spot_intro q7 q26 2 q11 25 rfl rfl) q23 _
                                                        (@Tropic.spot_intro q7 q26 29 q23 25 rfl rfl) q24 _ (@Tropic.spot_intro q7 q26 30 q24 25 rfl rfl) (@Tropic.Op.subRow q7 q24 q23))) _ q98
                                                      have q100 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q23)
                                                      have q101 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q26 29 q23 25 rfl rfl) q100
                                                      have q102 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q99) (Tropic.Pack.spot (Nat.pow 25 29)) q101
                                                      have q104 := @Iff.mp (Slot.mu s ≤ q13) (Tropic.Good q7 true true q25) (Tropic.Op.leSub q7 q24 q13) h
                                                      have q105 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q26 31 q25 25 rfl rfl) q104
                                                      have q108 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q23)
                                                      have q109 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q7 q26 29 q23 25 rfl rfl) q108
                                                      let q115 := HB.ell (Slot.I s)
                                                      have q117 := fun (q114 : Tropic.Good q7 false false q115) => @Iff.mp (0 < q115) (¬Tropic.Good q7 true true q115) (Tropic.Op.ltNot q7 q23 q115) (HB.ell_pos (Slot.I s))
                                                        (Tropic.Step.of_zero q7 q115 true q114)
                                                      have q118 := Tropic.Step.prod_nz q7 (Slot.t s) q115 q24 rfl q57 q117
                                                      have q121 := fun (q119 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q23 (Slot.t s)) (Slot.t_pos s)
                                                        (Tropic.Step.sign_cover _ _ q119)
                                                      have q124 := fun (q122 : ¬Tropic.Good q7 true false q115) => @Iff.mp (0 < q115) (¬Tropic.Good q7 true true q115) (Tropic.Op.ltNot q7 q23 q115) (HB.ell_pos (Slot.I s))
                                                        (Tropic.Step.sign_cover _ _ q122)
                                                      have q125 := Tropic.Step.prod_sign q7 (Slot.t s) q115 q24 rfl false false (Classical.byContradiction q121) (Classical.byContradiction q124)
                                                      have q128 := fun (q126 : ¬Tropic.Good q7 true false q12) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q23 q9) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                        (@Tropic.Step.inv_good q7 q9 q12 rfl _ _) (@Tropic.Step.sign_cover q7 q12 q126))
                                                      have q129 := Tropic.Step.prod_sign q7 q24 q12 (Slot.mu s / Slot.a s) (Tropic.Op.divRow q7 q24 q9) false false q125 (Classical.byContradiction q128)
                                                      have q132 := fun (q113 : Tropic.Good q7 true true q24) => have q130 := (Tropic.Step.prod_sign q7 q24 q12 (Slot.mu s / Slot.a s) (Tropic.Op.divRow q7 q24 q9) true false q113
                                                        (Classical.byContradiction q128) :); (Tropic.Step.prod_nz q7 q24 q12 (Slot.mu s / Slot.a s) (Tropic.Op.divRow q7 q24 q9) q118 q60 (Tropic.Step.sign_zero _ _ q129 q130) :)
                                                      have q134 := fun (q107 : ¬Tropic.Promo q7 true q24 q11) => have q110 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 2 q11 25 rfl rfl) q107 :);
                                                        have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 29))) q109 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) q110 :);
                                                        have q112 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q26 _ q24 _ (@Tropic.Lin.radd q7 q26 q11 _ (Tropic.spot_intro q7 q26 2 q11 25 rfl rfl) q23 _
                                                        (Tropic.spot_intro q7 q26 29 q23 25 rfl rfl) q24 _ (Tropic.spot_intro q7 q26 30 q24 25 rfl rfl) (@Tropic.Op.subRow q7 q24 q23))) _ q111 :);
                                                        (Tropic.Lin.finish q7 q26 true q24 true (Tropic.Pack.spot (Nat.pow 25 30)) (Tropic.spot_intro q7 q26 30 q24 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 30)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 25 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) q112 0 (@Tropic.checked q7 q26 _ 25 rfl rfl) q132 :)
                                                      have q135 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q134)
                                                      have q137 := fun (q97 : ¬Tropic.Cmp q7 q41 q11 q13) => have q103 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q26 7 q13 25 rfl rfl) q97 :);
                                                        have q106 := (Tropic.Lin.plus q7 q26 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 31))) q105 :);
                                                        (Tropic.Lin.finish q7 q26 true q11 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q7 q26 2 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 30)))))
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 31)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 30))))) (Tropic.Pack.spot
                                                           (Nat.pow 25 29))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 31)))))
                                                           (Tropic.Lin.plus _ _ _ _ _ q102 _ q106) 0 (@Tropic.checked q7 q26 _ 25 rfl rfl) q135 :)
                                                      have q143 := @Iff.mp _ (¬Tropic.Cmp q7 q14 q15 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                      have q144 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q26 1 q10 25 rfl rfl)
                                                      have q145 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q26 11 _ 25 rfl rfl) (@Tropic.Mag.rightMark q7 q49 _ q15 q51)
                                                      have q146 := @Iff.mp _ (¬Tropic.Cmp q7 q45 q15 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                      have q147 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q7 q26 10 q15 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 11 _ 25 rfl rfl) (Tropic.Step.cost_lb q7 q15)
                                                        (Tropic.Step.cmp_z _ _ _ _ q146) (Tropic.Mag.twoMark q7 q49)
                                                      have q148 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q144) _ (Tropic.Mag.plus _ _ _ _ q145 _ q147)
                                                      have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 1 q10 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 10 q15 25 rfl rfl) q143 q48 _ q148
                                                        (@Tropic.checked q7 q26 _ 25 rfl rfl)
                                                      have q150 := @Iff.mp _ (¬Tropic.Cmp q7 q15 q16 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                      have q151 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q144) _ (@Tropic.Mag.plus q7 q26 q49 _ (@Tropic.Mag.marked q7 q26 q49 q16 _ (@Tropic.spot_intro q7 q26 13 _ 25 rfl rfl)
                                                        (@Tropic.Mag.rightMark q7 q49 _ q16 (Tropic.Mag.leftMark _ _ _ _ q50))) _ (@Tropic.Mag.weak q7 q26 q49 q41 q16 _ (Tropic.spot_intro q7 q26 12 q16 25 rfl rfl) _ _
                                                        (@Tropic.spot_intro q7 q26 13 _ 25 rfl rfl) (@Tropic.Step.cost_lb q7 q16) (@Tropic.Step.cmp_z q7 q15 q16 q10 q150) (Tropic.Mag.twoMark q7 q49)))
                                                      have q152 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 1 q10 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 12 q16 25 rfl rfl) q150 q48 _ q151
                                                        (@Tropic.checked q7 q26 _ 25 rfl rfl)
                                                      have q154 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 14 q17 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 1 q10 25 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                        (Tropic.Step.cmp_z _ _ _ _ q46) (@Tropic.Mag.rightMark q7 q49 _ q47 q50)
                                                      have q155 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 1 q10 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 14 q17 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                        (@gaps_d q2))) q48 _ q154 (@Tropic.checked q7 q26 _ 25 rfl rfl)
                                                      have q156 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                      have q157 := @Iff.mp _ (¬Tropic.Cmp q7 q47 q18 q10) (@Iff.refl _) (And.left (And.right q156))
                                                      have q158 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q144) _ (@Tropic.Mag.plus q7 q26 q49 _ (@Tropic.Mag.marked q7 q26 q49 q18 _ (@Tropic.spot_intro q7 q26 16 _ 25 rfl rfl)
                                                        (@Tropic.Mag.rightMark q7 q49 _ q18 (Tropic.Mag.rootMark q7 q49))) _ (@Tropic.Mag.weak q7 q26 q49 q41 q18 _ (Tropic.spot_intro q7 q26 15 q18 25 rfl rfl) _ _
                                                        (@Tropic.spot_intro q7 q26 16 _ 25 rfl rfl) (@Tropic.Step.cost_lb q7 q18) (@Tropic.Step.cmp_z q7 q47 q18 q10 q157) (Tropic.Mag.twoMark q7 q49)))
                                                      have q159 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 1 q10 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 15 q18 25 rfl rfl) q157 q48 _ q158
                                                        (@Tropic.checked q7 q26 _ 25 rfl rfl)
                                                      have q161 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q26 18 _ 25 rfl rfl) q52
                                                      have q162 := @Iff.mp _ (¬Tropic.Cmp q7 q18 q4 q10) (@Iff.refl _) (@And.right _ _ (And.right q156))
                                                      have q163 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q7 q26 17 q4 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 18 _ 25 rfl rfl) (Tropic.Step.cost_lb q7 q4)
                                                        (Tropic.Step.cmp_z _ _ _ _ q162) (Tropic.Mag.twoMark q7 q49)
                                                      have q164 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q144) _ (Tropic.Mag.plus _ _ _ _ q161 _ q163)
                                                      have q165 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 1 q10 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 17 q4 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                        (And.right q156))) q48 _ q164 (@Tropic.checked q7 q26 _ 25 rfl rfl)
                                                      have q169 := @Iff.mp _ (Tropic.Good q7 true true q19) (Tropic.Op.leSub q7 r l) ge
                                                      have q170 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q26 24 q19 25 rfl rfl) q169
                                                      have q174 := fun (q172 : Tropic.Good q7 true true q8) => Iff.mp (Tropic.Op.ltNot q7 q9 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (Tropic.Op.leSub q7 (HB.b (Slot.I s)) q9) q172)
                                                      have q179 := @Iff.mp _ (¬Tropic.Cmp q7 q4 q10 (Slot.b s - r)) (@Iff.refl _) br
                                                      have q180 := Tropic.checked q7 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 25 8))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 25 9)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))))) 25 rfl rfl
                                                      have q185 := fun (q1 : ¬AlmostEq q4 (Slot.mu s) 0) => have q44 := (fun (q43 : ¬Tropic.Cmp q7 q4 q10 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q43) :);
                                                        have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 1 q10 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 2 q11 25 rfl rfl) (Classical.byContradiction q44) q48 q52 :);
                                                        have q63 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.ofUnit _ _ q49 _ q62) :); have q138 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q48 :);
                                                        have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 2 q11 25 rfl rfl) _ _ (Tropic.spot_intro q7 q26 7 q13 25 rfl rfl) (Classical.byContradiction q137) q138
                                                        (Tropic.Mag.twoMark q7 q49) :); have q140 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q96 _ q139) :); have q167 := (fun (q36 : Tropic.Promo q7 false q8
                                                        (Slot.a s - l)) => have q42 := (Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q40 :); have q70 := (Tropic.Mag.weak _ _ _ q41 _ _
                                                        (Tropic.spot_intro q7 q26 6 q8 25 rfl rfl) _ _ q27 (Tropic.Step.promo_cmp _ _ _ _ q36) q40 (Tropic.Mag.twoMark q7 q49) :); have q71 := (Tropic.Mag.plus _ _ _ _
                                                        (Tropic.Mag.times _ _ _ _ q69 2) _ q70 :); have q141 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q63 _ q66) _ (Tropic.Mag.plus _ _ _ _ q71 _ q140) :);
                                                        have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q7 q26 1 q10 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) al) q42 _ q141 (@Tropic.checked q7 q26 _ 25 rfl rfl) :);
                                                        have q153 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q142 q149) q152 :); have q160 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q153 q155) q159 :);
                                                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q160 q165) :) :); have q168 := (Tropic.Lin.plus _ _ _ _ _ q35 (Tropic.Pack.spot (Nat.pow 25 19))
                                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q27 q167) :); have q176 := (fun (q5 : ¬Tropic.Promo q7 true q8 (Slot.b s - r)) => have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q29 q5) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 24))) q170 :); (Tropic.Lin.finish q7 q26 true q8 true
                                                        (Tropic.Pack.spot (Nat.pow 25 6)) (@Tropic.spot_intro q7 _ 6 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 25 24)) (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 23))))))) (Tropic.Pack.spot (Nat.pow 25 19))) (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 24))))) (Tropic.Lin.plus _ _ _ _ _ q168 _ q171) 0
                                                        (@Tropic.checked q7 q26 _ 25 rfl rfl) q174 :) :); have q177 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q176) :); have q178 := (Tropic.Mag.plus _ _ _ _
                                                        (Tropic.Mag.plus _ _ _ _ q63 _ q66) _ (@Tropic.Mag.plus q7 q26 q49 _ (@Tropic.Mag.plus q7 q26 q49 _ (Tropic.Mag.times _ _ _ _ q69 2) _ (@Tropic.Mag.weak q7 q26 q49 q41 q8 _
                                                        (Tropic.spot_intro q7 q26 6 q8 25 rfl rfl) _ _ q29 q177 q40 (Tropic.Mag.twoMark q7 q49))) _ q140) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _
                                                        (Tropic.spot_intro q7 q26 1 q10 25 rfl rfl) q179 (Tropic.Step.cmp_link _ q41 _ _ q177 q40) _ q178 q180 :); have q182 := (Tropic.Mag.joinOut _ _ _ _
                                                        (Tropic.Mag.joinOut _ _ _ _ q181 q149) q152 :); have q183 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q182 q155) q159 :);
                                                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q183 q165) :)
                                                      exact Classical.byContradiction q185)
    rw [z.ker_empty hs n,z.ker_empty ht (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := z.toSettings
                                             let q3 := Scale.v q2.G
                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                             let q7 := Tropic.Step.two q6
                                             let q8 := Slot.mu t - 0
                                             have q9 := Tropic.Op.subRow q6 (Slot.t s * Slot.ell s) (Slot.t t * Slot.ell t)
                                             let q10 := Tropic.Step.one q6
                                             let q11 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Slot.mu s - Slot.mu t) (Tropic.fork q6 1 (fun h => q10) fun h => q8)) (Tropic.fork q6 4
                                               (Tropic.fork q6 3 (fun h => Tropic.Step.zero q6) fun h => Slot.t t * Slot.ell t) (Tropic.fork q6 5 (fun h => Slot.t s * Slot.ell s) fun h => Slot.mu s - 0)) }
                                             have q12 := Tropic.spot_intro q6 q11 0 (Slot.mu s - Slot.mu t) 13 rfl rfl
                                             have q13 := Tropic.spot_intro q6 q11 4 (Slot.t t * Slot.ell t) 13 rfl rfl
                                             have q14 := Tropic.spot_intro q6 q11 5 (Slot.t s * Slot.ell s) 13 rfl rfl
                                             have q15 := Tropic.spot_intro q6 q11 6 (Slot.mu s - 0) 13 rfl rfl
                                             have q16 := Tropic.spot_intro q6 q11 3 (Tropic.Step.zero q6) 13 rfl rfl
                                             have q17 := Tropic.Op.subRow q6 (Slot.t s * Slot.ell s) (Tropic.Step.zero q6)
                                             have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q14 q17)
                                             have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q9) _ q18
                                             have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ q8 _ (@Tropic.spot_intro q6 _ 2 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 13 rfl rfl)
                                               (@Tropic.Op.subRow q6 _ _)) _ q19
                                             let q24 := q2.bar
                                             have q25 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q24 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             have q26 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q24 q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q25)
                                             have q28 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q10 (Slot.mu s - 0)) (@Iff.refl _) n
                                             have q31 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 13 2)))))) 13 rfl rfl
                                             have q40 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q10 (Slot.mu s - Slot.mu t)) (@Iff.refl _) m
                                             have q42 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 13 2)))))) 13 rfl rfl
                                             have q44 := fun (q1 : ¬AlmostEq q3 (Slot.mu t) 0) => have q23 := (fun (q22 : ¬Tropic.Cmp q6 q3 q10 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q27 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q23) q26 :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q8 13 rfl rfl)
                                               (Classical.byContradiction q23) q26 (Tropic.Mag.rootMark q6 q3) :); have q33 := (fun (q21 : Tropic.Cmp q6 q7 q8 (Slot.mu s - 0)) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q6 q11 2 q8 13 rfl rfl) _ _ q15 q21 q27 (Tropic.Mag.twoMark q6 q3) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q6 q11 1 q10 13 rfl rfl) q28
                                               (Tropic.Step.cmp_link _ _ _ _ q21 q27) _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) q31 :); (Tropic.Mag.finish _ _ q32 :) :); have q34 := (Tropic.Lin.ofSmall q6 q11 false q8 false (Slot.mu s - 0)
                                               (Tropic.Pack.spot (Nat.pow 13 6)) q15 q33 :); have q38 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 (Slot.mu s - Slot.mu t)) => have q35 := (Tropic.Lin.plus q6 q11 false q8 (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q12 q4) (Tropic.Pack.spot (Nat.pow 13 6)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _
                                               (Tropic.Lin.ofZero _ _ false q8 _ q20) _ q35 :); (Tropic.Lin.finish q6 q11 false q8 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q6 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))))
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 6)))) q36 0 (@Tropic.checked q6 q11 _ 13 rfl rfl) q27 :) :);
                                               have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q27 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 2 q8 13 rfl rfl) _ _ q12
                                               (Classical.byContradiction q38) q27 (Tropic.Mag.twoMark q6 q3) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q6 q11 1 q10 13 rfl rfl) q40 q39 _
                                               (Tropic.Mag.plus _ _ _ _ q29 _ q41) q42 :); (Tropic.Mag.finish _ _ q43 :)
                                             exact Classical.byContradiction q44))]

lemma ker_same_slot (hs : z.Live s) (ht : z.Live t) (hx : z.Width x)
    (e : z.slotCode s = z.slotCode t) :
    (z.ev s x).ker = (z.ev t x).ker := by
  rcases le_total s.t t.t with k|k
  · exact z.ker_sorted hs ht hx e k
  · exact (z.ker_sorted ht hs hx e.symm k).symm

end Plates
end OAI.NumberTheory.RankCircuits.Square
