-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.MaxRange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA.Scale

def capMesh (G : Scale) (t : MeshIndex) := meshWeight t * G.v

variable {G : Scale}

theorem legal_capMesh : Legal G.capMesh := by unfold capMesh meshWeight; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 / ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
  ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty horizonN) J) ‹Plot x›))))) (legal_auto horizonH J)))) (legal_auto (v G) J))

theorem capMesh_nonneg (t : MeshIndex) : 0 ≤ G.capMesh t := by
  unfold capMesh; (set_option backward.isDefEq.respectTransparency false in
                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                   let q4 := Tropic.Step.one q3
                   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 0 2 11 rfl rfl
                   have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 1 q4 11 rfl rfl
                   have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                   have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 (v G))
                   have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                   have q14 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 3 (v G) 11 rfl rfl
                   have q16 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 2 (Tropic.Op.sub q3 2
                     (v G)) 11 rfl rfl
                   have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (v G))) (Tropic.Op.leSub q3 2 (v G)) (two_le G)
                   have q20 := fun (q1 : ¬0 ≤ meshWeight t * v G) => have q13 := (fun (q11 : Tropic.Good q3 true false (v G)) => have q12 := (Tropic.Step.prod_sign q3 (meshWeight t) (v G) (meshWeight t * v G) rfl false false (And.left
                     (meshWeight_bounds t)) q11 :); (q1 q12 :) :); have q15 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q14 (Tropic.Step.sign_cover _ _ q13) :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 11 3))) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 q17) :);
                     (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) true q4 true (Tropic.Pack.spot
                        (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                        (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q18) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                   exact Classical.byContradiction q20)

theorem capMesh_mod (t : MeshIndex) : G.Mod (G.capMesh t) := by
  unfold capMesh; (set_option backward.isDefEq.respectTransparency false in
                   let q2 := meshWeight t
                   let q3 := q2 * v G
                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                   let q7 := Tropic.Step.one q6
                   have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                   let q13 := Tropic.Step.two q6
                   have q14 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (v G))) (Tropic.fork q6 3 (fun h => v G)
                     (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q7)) }) 3 (v G) 11 rfl rfl
                   have q15 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (v G))) (Tropic.fork q6 3 (fun h => v G)
                     (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q7)) }) 2 (Tropic.Step.cost q6 (v G)) 11 rfl rfl
                   have q19 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (v G))) (Tropic.fork q6 3 (fun h => v G)
                     (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q7)) }) 5 (Tropic.Op.sub q6 q2 q7) 11 rfl rfl
                   have q20 := @Iff.mp (q2 ≤ 1) (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 q7)) (Tropic.Op.leSub q6 q2 q7) (And.right (meshWeight_bounds t))
                   have q21 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (v G))) (Tropic.fork q6 3 (fun h => v G)
                     (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q7)) }) 0 q7 11 rfl rfl
                   have q33 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (v G))) (Tropic.fork q6 3 (fun h => v G)
                     (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q7)) }) 4 q2 11 rfl rfl
                   have q36 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (v G))) (Tropic.fork q6 3 (fun h => v G)
                     (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q7)) }) 1 q3 11 rfl rfl
                   have q37 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (v G))) (Tropic.fork q6 3 (fun h => v G) (Tropic.fork q6 4
                     (fun h => q2) fun h => Tropic.Op.sub q6 q2 q7)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 11 4))))))) 11 rfl rfl
                   have q39 := fun (q1 : ¬Mod G q3) => have q12 := (fun (q10 : Tropic.Good q6 false false (v G)) => Tropic.Step.cmp_z q6 (v G) q3 q7 q1 (Tropic.Step.prod_right q6 q2 (v G) q3 rfl q10) :);
                     have q16 := (Tropic.Mag.weak _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Step.cost_lb q6 (v G)) q12 (Tropic.Mag.twoMark q6 (v G)) :); have q17 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _
                     (@Tropic.spot_intro q6 _ 2 _ 11 rfl rfl) (@Tropic.Mag.rootMark q6 _)) _ q16 :); have q27 := (fun (q24 : Tropic.Good q6 true true q2) => have q25 := (Tropic.Step.sign_zero q6 q2 (And.left (meshWeight_bounds t)) q24 :);
                     (Tropic.Step.cmp_z q6 (v G) q3 q7 q1 (Tropic.Step.prod_left q6 q2 (v G) q3 rfl q25) :) :); have q29 := (fun (q18 : ¬Tropic.Cmp q6 q13 q2 q7) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q19 q20) :); have q23 := (Tropic.Lin.plus _ _ _ _ _
                     (@Tropic.Lin.ofZero q6 _ _ q2 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 0 q7 11 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 4 q2 11 rfl rfl)
                     (@Tropic.Op.subRow q6 q2 q7))) _ q22 :); (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (v G)))
                                                                                         (Tropic.fork q6 3 (fun h => v G) (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q7)) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 4))
                     (@Tropic.spot_intro q6 _ 4 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q23 0 (@Tropic.checked q6 _ _ 11 rfl rfl) q27 :) :); have q32 := (fun
                     (q30 : Tropic.Good q6 false false q2) => Tropic.Step.cmp_z q6 (v G) q3 q7 q1 (Tropic.Step.prod_left q6 q2 (v G) q3 rfl q30) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ q21 (Classical.byContradiction q29) q32
                     (Tropic.Mag.twoMark q6 (v G)) :); have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofMul q6 _ q2 _ (@Tropic.spot_intro q6 _ 4 q2 11 rfl rfl) _ _ q14 q3 _
                     (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) rfl (@Tropic.Step.cmp_z q6 _ q3 q7 q1))) _ q34 :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q36 q1 q9 _ (Tropic.Mag.plus _ _ _ _ q17 _ q35) q37 :);
                     (Tropic.Mag.finish _ _ q38 :)
                   exact Classical.byContradiction q39)

theorem capMesh_res_surject {x : G.R} (hx : 0 ≤ x) (h : x ≤ G.res G.v) :
    ∃ t, G.res (G.capMesh t) = x := by
  obtain ⟨t,e⟩ := probeMesh_surject hx h
  refine ⟨t, ?_⟩
  unfold probeMesh probeDial res' at e
  unfold capMesh
  rw [res_mul (by (set_option backward.isDefEq.respectTransparency false in
                   let q2 := meshWeight t
                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                   let q6 := Tropic.Step.one q5
                   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                   have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 2 (Tropic.Op.sub q5 q2 q6) 7 rfl rfl
                   have q11 := @Iff.mp (q2 ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6)) (Tropic.Op.leSub q5 q2 q6) (And.right (meshWeight_bounds t))
                   have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 0 q6 7 rfl rfl
                   have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 1 q2 7 rfl rfl
                   have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                   have q24 := fun (q1 : ¬Mod G q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => have q16 := (Tropic.Step.sign_zero q5 q2 (And.left (meshWeight_bounds t)) q15 :); (Tropic.Step.cmp_z q5 (v G) q2 q6 q1 q16 :) :);
                     have q19 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9)
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q10 q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _
                     (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q13 :); (Tropic.Lin.finish q5
                     ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q14 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q12
                     (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (v G)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q20 q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                   exact Classical.byContradiction q24)) (by (set_option backward.isDefEq.respectTransparency false in
                                                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                              have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                              have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => v G) fun h => Tropic.Step.cost q4 (v G)) }) 0
                                                                (Tropic.Step.one q4) 7 rfl rfl
                                                              have q8 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.ofOne _ _ _ q7)
                                                              have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => v G) fun h => Tropic.Step.cost q4 (v G)) }) 2
                                                                (Tropic.Step.cost q4 (v G)) 7 rfl rfl
                                                              have q10 := Tropic.Mag.marked _ _ _ _ _ q9 (Tropic.Mag.rootMark q4 (v G))
                                                              have q14 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => v G) fun h => Tropic.Step.cost q4 (v G)) }) 1
                                                                (v G) 7 rfl rfl
                                                              have q15 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => v G) fun h => Tropic.Step.cost q4 (v G)) })
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 7 1))))))) 7 rfl rfl
                                                              have q17 := fun (q1 : ¬Mod G (v G)) => have q11 := (Tropic.Step.cmp_z q4 (v G) (v G) (Tropic.Step.one q4) q1 :); have q12 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _
                                                                (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ _ q9 (Tropic.Step.cost_lb q4 (v G)) q11 (Tropic.Mag.twoMark q4 (v G)) :); have q13 := (Tropic.Mag.plus _ _ _ _ q8 _
                                                                (Tropic.Mag.plus _ _ _ _ q10 _ q12) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q14 q1 q6 _ q13 q15 :); (Tropic.Mag.finish _ _ q16 :)
                                                              exact Classical.byContradiction q17))]
  simpa only [zero_add, sub_zero] using e

end OAI.NumberTheory.RankCircuits.NSA.Scale
