-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Flag
public import OAI.NumberTheory.RankCircuits.Flags.Layer

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₁ : HX.Sig G} {D : HX G κ₁} {V : C.Obj}

variable {W : D.Obj}

section
variable (X : V.Flag) (Y : W.Flag) (h : V.Sub → W.Sub → G.R)

def diff (t) := h (X.cut t) (Y.cut t) - h ((0 : V.Flag).cut t) ((0 : W.Flag).cut t)

theorem legal_diff : Legal (@diff G κ C κ₁ D) := by unfold diff; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                      fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Scale.legal_sub J_5) (Plot.app (Plot.app (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) (Plot.app
                                                      (Plot.app (Plot.app (legal_cut J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5)
                                                      (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                      (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) a_5)) (Plot.app (Plot.app (Plot.app (legal_cut J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app
                                                      (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app
                                                      (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_5))) (Plot.app (Plot.app (Plot.app (Plot.asLegal a_4 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5))) (Plot.app (Plot.app (Plot.app (legal_cut J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5)
  (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (legal_zero J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
  (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))) a_5)) (Plot.app (Plot.app (Plot.app (legal_cut J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app
  (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (legal_zero J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app
  (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) a_5))

theorem diff_on {a b} (hx : X.Within a b) (hy : Y.Within a b)
    (l : a ≤ 0) (r : 0 ≤ b) : VanishesOutside (X.diff Y h) a b := by
  intro t k
  unfold diff
  rcases le_or_gt t a with e | e
  · simp [hx.low e,hy.low e,e.trans l]
  · have g : b < t := not_le.mp fun f => k ⟨e,f⟩
    simp [hx.high g,hy.high g,not_le.mpr (r.trans_lt g)]

def crossDensity (lh : Legal h) : Piece G :=
  ⟨_,by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_diff I) (legal_auto V I)) (legal_auto W I)) (legal_auto X I)) (legal_auto Y I)) (lh I),
    let ⟨_,m,_,x⟩ := X.exists_box
    let ⟨_,n,_,y⟩ := Y.exists_box
    ⟨_,m.max n,diff_on X Y h (x.mono (by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1 _ qi2 _
                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                          let q4 := Tropic.Op.sub q3 qi1 (max qi1 qi2)
                                          have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi1) fun h => qi1) (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h =>
                                            q4) }) 0 (Tropic.Op.sub q3 (max qi1 qi2) qi1) 9 rfl rfl
                                          have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi1) fun h => qi1) (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h =>
                                            q4) }) 1 qi1 9 rfl rfl
                                          have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi1) fun h => qi1) (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h =>
                                            q4) }) 2 (max qi1 qi2) 9 rfl rfl
                                          have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (max qi1 qi2) qi1)
                                          have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 9 rfl rfl) _ _ q7 qi1 _ q6 (@Tropic.Op.subRow q3 qi1 _))
                                          have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                          have q11 := Tropic.Lin.ofGood _ _ true q4 false _ _ q5 (Tropic.Op.maxX q3 qi1 qi2)
                                          have q12 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 9 0)) q11
                                          have q17 := fun (q1 : ¬qi1 ≤ max qi1 qi2) => have q15 := (fun (q13 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 qi1 _) q13) :);
                                            (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi1) fun h => qi1) (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h =>
                                               q4) }) true q4 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q12 0 (@Tropic.checked q3 _ _ 9 rfl rfl) q15 :)
                                          exact Classical.byContradiction q17))) (y.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                              rename_i qi1 _ qi2 _
                                                                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                              let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                              let q4 := Tropic.Op.sub q3 qi2 (max qi1 qi2)
                                                                                              have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi2) fun h =>
                                                                                                                                   qi2) (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h => q4) }) 0 (Tropic.Op.sub q3
                                                                                                (max qi1 qi2) qi2) 9 rfl rfl
                                                                                              have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi2) fun h =>
                                                                                                                                   qi2) (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h => q4) }) 1 qi2 9 rfl rfl
                                                                                              have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi2) fun h =>
                                                                                                                                   qi2) (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h => q4) }) 2 (max qi1 qi2) 9 rfl rfl
                                                                                              have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (max qi1 qi2) qi2)
                                                                                              have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 9 rfl rfl) _ _ q7 qi2 _ q6
                                                                                                (@Tropic.Op.subRow q3 qi2 _))
                                                                                              have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                                              have q11 := Tropic.Lin.ofGood _ _ true q4 false _ _ q5 (Tropic.Op.maxY q3 qi1 qi2)
                                                                                              have q12 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 9 0)) q11
                                                                                              have q17 := fun (q1 : ¬qi2 ≤ max qi1 qi2) => have q15 := (fun (q13 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _
                                                                                                (@Tropic.Op.leSub q3 qi2 _) q13) :);
                                                                                                (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi2) fun h => qi2)
                                                                                                                           (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h => q4) }) true q4 true (Tropic.Pack.spot (Nat.pow 9 3))
                                                                                                   (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q12 0 (@Tropic.checked q3 _ _ 9 rfl rfl) q15 :)
                                                                                              exact Classical.byContradiction q17))) (by 
                                                                       (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1 qi2 qi3 _
                                                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                        have q4 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi3) qi1) fun h => qi1) (Tropic.fork q3 2
                                                                          (fun h => max qi1 qi3) (Tropic.fork q3 3 (fun h => -max qi1 qi3) fun h => Tropic.Step.zero q3)) }) 0 (Tropic.Op.sub q3 (max qi1 qi3) qi1) 11 rfl rfl
                                                                        have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi3) qi1) fun h => qi1) (Tropic.fork q3 2
                                                                          (fun h => max qi1 qi3) (Tropic.fork q3 3 (fun h => -max qi1 qi3) fun h => Tropic.Step.zero q3)) }) 1 qi1 11 rfl rfl
                                                                        have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi3) qi1) fun h => qi1) (Tropic.fork q3 2
                                                                          (fun h => max qi1 qi3) (Tropic.fork q3 3 (fun h => -max qi1 qi3) fun h => Tropic.Step.zero q3)) }) 2 (max qi1 qi3) 11 rfl rfl
                                                                        have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.subRow q3 (max qi1 qi3) qi1)
                                                                        have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl)
                                                                          (@Tropic.Op.negRow q3 _))
                                                                        have q9 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q8
                                                                        have q10 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                                        have q11 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi3) qi1) fun h => qi1) (Tropic.fork q3 2
                                                                          (fun h => max qi1 qi3) (Tropic.fork q3 3 (fun h => -max qi1 qi3) fun h => Tropic.Step.zero q3)) }) 4 (Tropic.Step.zero q3) 11 rfl rfl
                                                                        have q12 := Tropic.Lin.ofGood _ _ _ (-max qi1 qi3) _ _ _ q11 (Tropic.Step.of_zero _ _ true q10)
                                                                        have q13 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (-max qi1 qi3) _ q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q12
                                                                        have q14 := Tropic.Lin.ofGood _ _ true (-max qi1 qi3) false _ _ q5 qi2
                                                                        have q15 := Tropic.Lin.ofGood _ _ true (-max qi1 qi3) false _ _ q4 (Tropic.Op.maxX q3 qi1 qi3)
                                                                        have q16 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) q14 (Tropic.Pack.spot (Nat.pow 11 0)) q15
                                                                        have q18 := fun (q1 : ¬-max qi1 qi3 ≤ 0) => Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi3) qi1)
                                                                                                                                              fun h => qi1) (Tropic.fork q3 2 (fun h => max qi1 qi3) (Tropic.fork q3 3 (fun h => -max qi1 qi3)
                                                                          fun h => Tropic.Step.zero q3)) }) true (-max qi1 qi3) true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                          (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                          (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q16) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) q1
                                                                        exact Classical.byContradiction q18)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                   rename_i qi1 qi2 qi3 _
                                                                                                                   let q2 := max qi1 qi3
                                                                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                                   let q5 := Tropic.Op.sub q4 q2 qi1
                                                                                                                   let q6 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => qi1) fun h =>
                                                                                                                     q2) }
                                                                                                                   have q7 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q6 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q6 1 qi1 7 rfl rfl) _ _
                                                                                                                     (Tropic.spot_intro q4 q6 2 q2 7 rfl rfl) (Tropic.Op.subRow q4 q2 qi1)
                                                                                                                   have q8 := Tropic.Lin.ofZero q4 q6 true q2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                     (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
                                                                                                                     (Tropic.Lin.rzNeg _ _ _ q7)
                                                                                                                   have q9 := Tropic.Lin.ofGood q4 q6 true q2 false qi1 (Tropic.Pack.spot (Nat.pow 7 1))
                                                                                                                     (Tropic.spot_intro q4 q6 1 qi1 7 rfl rfl) qi2
                                                                                                                   have q10 := Tropic.Lin.ofGood q4 q6 true q2 false q5 (Tropic.Pack.spot (Nat.pow 7 0))
                                                                                                                     (Tropic.spot_intro q4 q6 0 q5 7 rfl rfl) (Tropic.Op.maxX q4 qi1 qi3)
                                                                                                                   have q11 := Tropic.Lin.plus q4 q6 true q2 (Tropic.Pack.spot (Nat.pow 7 1)) q9 (Tropic.Pack.spot (Nat.pow 7 0)) q10
                                                                                                                   have q12 := Tropic.Lin.plus q4 q6 true q2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                     (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q8 (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0))) q11
                                                                                                                   have q13 := Tropic.checked q4 q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                     (Tropic.Pack.spot (Nat.pow 7 2)) 1))) 7 rfl rfl
                                                                                                                   have q15 := fun (q1 : ¬0 ≤ q2) => Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q4 q6 2 q2 7 rfl rfl) _ q12 0 q13 q1
                                                                                                                   exact Classical.byContradiction q15))⟩⟩

theorem legal_crossDensity : Legal (@crossDensity G κ C κ₁ D) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj D), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Flag (x i)), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Flag
    (x_1 i)), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → Obj.Sub (x i) → Obj.Sub (x_1 i) → Scale.R G), Plot x_4 → ∀ (x_5 : ∀ (i : NSA.Obj.El ↑I), Legal (x_4 i)), Plot x_5 → Plot fun i => crossDensity (x_2 i) (x_3 i) (x_4 i) (x_5 i) from
    fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun fun J_5 r_4 x_5 a_5 => h J_5 (fun j => x (ieval r (ieval r_1
    (ieval r_2 (ieval r_3 (ieval r_4 j)))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))) (Plot.reindex (Plot.reindex
    (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) (fun j => x_3 (ieval r_3 (ieval r_4 j))) (Plot.reindex
    (Plot.reindex a_3 r_3) r_4) (fun j => x_4 (ieval r_4 j)) (Plot.reindex a_4 r_4) x_5 a_5
  refine fun I v hv w hw x hx y hy f hf l hl => (?_ : Plot fun i => crossDensity (x i) (y i) (f i) (l i))
  obtain ⟨_,m,_,s⟩ := boxes hx.asLegal
  obtain ⟨_,n,_,r⟩ := boxes hy.asLegal
  rw [plot_iff_legal,Piece.legal_iff (I := I)]
  exact ⟨show Legal (fun i => (x i).diff (y i) (f i)) by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_diff J) (Plot.app (Plot.asLegal hv J) a)) (Plot.app (Plot.asLegal hw J) a))
                                                           (Plot.app (Plot.asLegal hx J) a)) (Plot.app (Plot.asLegal hy J) a)) (Plot.app (Plot.asLegal hf J) a),_,m.max n,fun i =>
    diff_on _ _ _ ((s i).mono (by (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 _ qi2 _
                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                   let q4 := Tropic.Op.sub q3 qi1 (max qi1 qi2)
                                   have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi1) fun h => qi1) (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h =>
                                     q4) }) 0 (Tropic.Op.sub q3 (max qi1 qi2) qi1) 9 rfl rfl
                                   have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi1) fun h => qi1) (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h =>
                                     q4) }) 1 qi1 9 rfl rfl
                                   have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi1) fun h => qi1) (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h =>
                                     q4) }) 2 (max qi1 qi2) 9 rfl rfl
                                   have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (max qi1 qi2) qi1)
                                   have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 9 rfl rfl) _ _ q7 qi1 _ q6 (@Tropic.Op.subRow q3 qi1 _))
                                   have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                   have q11 := Tropic.Lin.ofGood _ _ true q4 false _ _ q5 (Tropic.Op.maxX q3 qi1 qi2)
                                   have q12 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 9 0)) q11
                                   have q17 := fun (q1 : ¬qi1 ≤ max qi1 qi2) => have q15 := (fun (q13 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 qi1 _) q13) :);
                                     (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi1) fun h => qi1) (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h =>
                                        q4) }) true q4 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
                                        (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q12 0 (@Tropic.checked q3 _ _ 9 rfl rfl) q15 :)
                                   exact Classical.byContradiction q17))) ((r i).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                           rename_i qi1 _ qi2 _
                                                                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                           let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                           let q4 := Tropic.Op.sub q3 qi2 (max qi1 qi2)
                                                                                           have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi2) fun h => qi2)
                                                                                                                                (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h => q4) }) 0 (Tropic.Op.sub q3 (max qi1 qi2) qi2) 9 rfl rfl
                                                                                           have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi2) fun h => qi2)
                                                                                                                                (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h => q4) }) 1 qi2 9 rfl rfl
                                                                                           have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi2) fun h => qi2)
                                                                                                                                (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h => q4) }) 2 (max qi1 qi2) 9 rfl rfl
                                                                                           have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (max qi1 qi2) qi2)
                                                                                           have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 9 rfl rfl) _ _ q7 qi2 _ q6 (@Tropic.Op.subRow q3 qi2 _))
                                                                                           have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                                           have q11 := Tropic.Lin.ofGood _ _ true q4 false _ _ q5 (Tropic.Op.maxY q3 qi1 qi2)
                                                                                           have q12 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 9 0)) q11
                                                                                           have q17 := fun (q1 : ¬qi2 ≤ max qi1 qi2) => have q15 := (fun (q13 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _
                                                                                             (@Tropic.Op.leSub q3 qi2 _) q13) :);
                                                                                             (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi2) fun h => qi2)
                                                                                                                        (Tropic.fork q3 2 (fun h => max qi1 qi2) fun h => q4) }) true q4 true (Tropic.Pack.spot (Nat.pow 9 3))
                                                                                                (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q12 0 (@Tropic.checked q3 _ _ 9 rfl rfl) q15 :)
                                                                                           exact Classical.byContradiction q17))) (by 
                                                                    (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1 qi2 qi3 _
                                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                     have q4 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi3) qi1) fun h => qi1) (Tropic.fork q3 2
                                                                       (fun h => max qi1 qi3) (Tropic.fork q3 3 (fun h => -max qi1 qi3) fun h => Tropic.Step.zero q3)) }) 0 (Tropic.Op.sub q3 (max qi1 qi3) qi1) 11 rfl rfl
                                                                     have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi3) qi1) fun h => qi1) (Tropic.fork q3 2
                                                                       (fun h => max qi1 qi3) (Tropic.fork q3 3 (fun h => -max qi1 qi3) fun h => Tropic.Step.zero q3)) }) 1 qi1 11 rfl rfl
                                                                     have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi3) qi1) fun h => qi1) (Tropic.fork q3 2
                                                                       (fun h => max qi1 qi3) (Tropic.fork q3 3 (fun h => -max qi1 qi3) fun h => Tropic.Step.zero q3)) }) 2 (max qi1 qi3) 11 rfl rfl
                                                                     have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.subRow q3 (max qi1 qi3) qi1)
                                                                     have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl)
                                                                       (@Tropic.Op.negRow q3 _))
                                                                     have q9 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q8
                                                                     have q10 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                                     have q11 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi3) qi1) fun h => qi1) (Tropic.fork q3 2
                                                                       (fun h => max qi1 qi3) (Tropic.fork q3 3 (fun h => -max qi1 qi3) fun h => Tropic.Step.zero q3)) }) 4 (Tropic.Step.zero q3) 11 rfl rfl
                                                                     have q12 := Tropic.Lin.ofGood _ _ _ (-max qi1 qi3) _ _ _ q11 (Tropic.Step.of_zero _ _ true q10)
                                                                     have q13 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (-max qi1 qi3) _ q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q12
                                                                     have q14 := Tropic.Lin.ofGood _ _ true (-max qi1 qi3) false _ _ q5 qi2
                                                                     have q15 := Tropic.Lin.ofGood _ _ true (-max qi1 qi3) false _ _ q4 (Tropic.Op.maxX q3 qi1 qi3)
                                                                     have q16 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) q14 (Tropic.Pack.spot (Nat.pow 11 0)) q15
                                                                     have q18 := fun (q1 : ¬-max qi1 qi3 ≤ 0) => Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi3) qi1)
                                                                                                                                           fun h => qi1) (Tropic.fork q3 2 (fun h => max qi1 qi3) (Tropic.fork q3 3 (fun h => -max qi1 qi3)
                                                                       fun h => Tropic.Step.zero q3)) }) true (-max qi1 qi3) true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                                                                       (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q16) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) q1
                                                                     exact Classical.byContradiction q18)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                rename_i qi1 qi2 qi3 _
                                                                                                                let q2 := max qi1 qi3
                                                                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                                let q5 := Tropic.Op.sub q4 q2 qi1
                                                                                                                let q6 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => qi1) fun h => q2) }
                                                                                                                have q7 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q6 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q6 1 qi1 7 rfl rfl) _ _
                                                                                                                  (Tropic.spot_intro q4 q6 2 q2 7 rfl rfl) (Tropic.Op.subRow q4 q2 qi1)
                                                                                                                have q8 := Tropic.Lin.ofZero q4 q6 true q2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                  (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
                                                                                                                  (Tropic.Lin.rzNeg _ _ _ q7)
                                                                                                                have q9 := Tropic.Lin.ofGood q4 q6 true q2 false qi1 (Tropic.Pack.spot (Nat.pow 7 1))
                                                                                                                  (Tropic.spot_intro q4 q6 1 qi1 7 rfl rfl) qi2
                                                                                                                have q10 := Tropic.Lin.ofGood q4 q6 true q2 false q5 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q4 q6 0 q5 7 rfl rfl)
                                                                                                                  (Tropic.Op.maxX q4 qi1 qi3)
                                                                                                                have q11 := Tropic.Lin.plus q4 q6 true q2 (Tropic.Pack.spot (Nat.pow 7 1)) q9 (Tropic.Pack.spot (Nat.pow 7 0)) q10
                                                                                                                have q12 := Tropic.Lin.plus q4 q6 true q2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                                                                                  (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q8 (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                  (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0))) q11
                                                                                                                have q13 := Tropic.checked q4 q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                  (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                  (Tropic.Pack.spot (Nat.pow 7 2)) 1))) 7 rfl rfl
                                                                                                                have q15 := fun (q1 : ¬0 ≤ q2) => Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q4 q6 2 q2 7 rfl rfl) _ q12 0 q13 q1
                                                                                                                exact Classical.byContradiction q15))⟩

theorem crossDensity_val (lh t) : X.crossDensity Y h lh t =
    h (X.cut t) (Y.cut t) - h ((0 : V.Flag).cut t) ((0 : W.Flag).cut t) := rfl

open Classical in
/-- Two-flag layer lift. Zero for illegal input. -/
def cross := if l : Legal h then (X.crossDensity Y h l).integral else 0

theorem cross_layer (l : Legal h) :
    X.cross Y h = (X.crossDensity Y h l).integral := dif_pos l

theorem legal_cross : Legal (@cross G κ C κ₁ D) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj D), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Flag (x i)), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Flag
    (x_1 i)), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → Obj.Sub (x i) → Obj.Sub (x_1 i) → Scale.R G), Plot x_4 → Plot fun i => cross (x_2 i) (x_3 i) (x_4 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun
    fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)
    (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex a_2 r_2) r_3) (fun j => x_3 (ieval r_3 j))
    (Plot.reindex a_3 r_3) x_4 a_4
  refine fun I v hv w hw x hx y hy f hf => (?_ : Plot fun i => cross (x i) (y i) (f i))
  rw [funext fun i => cross_layer _ _ _ (hf.legal i)]
  exact Plot.app (Piece.legal_integral I)
          (Plot.app
            (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_crossDensity I) hv) hw) hx) hy) hf)
            (plot_proof fun i => Plot.legal hf i))

end

variable (X : V.Flag) (h : V.Sub → G.R)

/-- The layer lift; no condition needed on h(⊥) or h(⊤). -/
def lift := X.cross X (fun x _ => h x)

theorem legal_lift : Legal (@lift G κ C) := by unfold lift; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cross J_2) (Plot.app
                                                 (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                 (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                 (legal_ieval_const r_1 J_2) (plot_id J_2)))) (plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a_3 => Plot.app (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4)
  (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))

def density (lh : Legal h) := X.crossDensity X (fun x _ => h x) (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (lh J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))

set_option maxRecDepth 100000 in
theorem legal_density : Legal (@density G κ C) := by unfold density; (set_option backward.isDefEq.respectTransparency false in
                                                                               let q6 := C.zoneSpace
                                                                               let q15 := Space.witness (internalSpace Dyn)
                                                                               let q16 := Space.hom q6 q15
                                                                               have q83 := fun {q65 : HX.Obj C} (q66 : Obj.Sub q65 → Scale.R G) (q67 : Legal q66) (q68 : Probe) => have q81 := (fun (q69 : Probe) (q70 : NSA.Obj.El
                                                                                 (Arr q69.obj q68.obj)) (q71 : NSA.Obj.El q69.obj → Obj.Sub q65) (q72 : Plot q71) => have q79 := (fun (q73 : Probe) (q74 : NSA.Obj.El (Arr q73.obj q69.obj))
                                                                                 (q75 : NSA.Obj.El q73.obj → Obj.Sub q65) (q76 : Plot q75) => have q77 := (Plot.app (@legal_ieval_const q73.obj q69.obj q74 q73) (plot_id q73) :); (Plot.app
                                                                                 (q67 q73) (Plot.app (Plot.asLegal q72 q73) q77) :) :); (@plot_fun q69 (fun i => Obj.Sub q65) (fun i x => Scale.R G) q6 q15 (fun i => Sub.instLawZoneSpace)
                                                                                 (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => q66 (q71 i)) q79 :) :);
                                                                                 (@plot_fun q68 (fun i => Obj.Sub q65) (fun i x => Obj.Sub q65 → Scale.R G) q6 q16 (fun i => Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun i x x_1 =>
                                                                                    q66 x) q81 :)
                                                                               let q88 := Space.hom q16 (Space.hom (trivialSpace Unit) Piece.space)
                                                                               exact fun (q1 : Probe) => have q90 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                                 have q87 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : (j : NSA.Obj.El q7.obj) → Flag (q4 (ieval q8 j))) (q10 : Plot q9) => have q85 := (fun
                                                                                 (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : (j : NSA.Obj.El q11.obj) → Obj.Sub (q4 (ieval q8 (ieval q12 j))) → Scale.R G) (q14 : Plot q13) =>
                                                                                 have q64 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q11.obj)) (q19 : ∀ (j : NSA.Obj.El q17.obj), Legal (q13 (ieval q18 j))) (q20 : Plot q19) =>
                                                                                 have q21 := (Plot.app (@legal_ieval_const q17.obj q11.obj q18 q17) (plot_id q17) :); have q22 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q17) q21 :);
                                                                                 have q23 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q17) q22 :); have q24 := (Plot.app (@legal_crossDensity G κ C κ C q17) (Plot.app
                                                                                 (Plot.asLegal q5 q17) q23) :); have q25 := (Plot.app q24 (Plot.app (Plot.asLegal q5 q17) q23) :); have q26 := (Plot.app q25 (Plot.app
                                                                                 (Plot.asLegal q10 q17) q22) :); have q27 := (Plot.app q26 (Plot.app (Plot.asLegal q10 q17) q22) :); have q42 := (fun (q28 : Probe) (q29 : NSA.Obj.El
                                                                                 (Arr q28.obj q17.obj)) (q30 : (j : NSA.Obj.El q28.obj) → Obj.Sub (q4 (ieval q8 (ieval q12 (ieval q18 (ieval q29 j)))))) (q31 : Plot q30) => have q40 := (fun
                                                                                 (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q28.obj)) (q34 : (j : NSA.Obj.El q32.obj) → Obj.Sub (q4 (ieval q8 (ieval q12 (ieval q18 (ieval q29
                                                                                 (ieval q33 j))))))) (q35 : Plot q34) => have q36 := (Plot.app (@legal_ieval_const q32.obj q28.obj q33 q32) (plot_id q32) :); have q37 := (Plot.app
                                                                                 (@legal_ieval_const q28.obj q17.obj q29 q32) q36 :); have q38 := (Plot.app (@legal_ieval_const q17.obj q11.obj q18 q32) q37 :); (Plot.app (Plot.app
                                                                                 (Plot.asLegal q14 q32) q38) (Plot.app (Plot.asLegal q31 q32) q36) :) :); (@plot_fun q28 (fun i => Obj.Sub (q4 (ieval q8 (ieval q12 (ieval q18
                                                                                 (ieval q29 i)))))) (fun i x => Scale.R G) q6 q15 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => q13
                                                                                 (ieval q18 (ieval q29 i)) (q30 i)) q40 :) :); have q43 := (@plot_fun q17 (fun i => Obj.Sub (q4 (ieval q8 (ieval q12 (ieval q18 i))))) (fun i x => Obj.Sub (q4
                                                                                 (ieval q8 (ieval q12 (ieval q18 i)))) → Scale.R G) q6 q16 (fun i => Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun i x x_1 => q13
                                                                                 (ieval q18 i) x) q42 :); have q62 : (∀ (q44 : NSA.Obj.El q17.obj) (q45 : Probe), Plot fun (i : NSA.Obj.El q45.obj) (x x_1 : Obj.Sub (q4 (ieval q8 (ieval q12
                                                                                                            (ieval q18 q44))))) => q13 (ieval q18 q44) x) := (fun (q44 : NSA.Obj.El q17.obj) => let q49 := (q4 (ieval q8 (ieval q12
                                                                                 (ieval q18 q44))) :); (fun (q45 : Probe) => have q59 := (fun (q46 : Probe) (q47 : NSA.Obj.El (Arr q46.obj q45.obj)) (q48 : NSA.Obj.El q46.obj → Obj.Sub q49)
                                                                                 (q50 : Plot q48) => have q57 := (fun (q51 : Probe) (q52 : NSA.Obj.El (Arr q51.obj q46.obj)) (q53 : NSA.Obj.El q51.obj → Obj.Sub q49) (q54 : Plot q53) =>
                                                                                 have q55 := (Plot.app (@legal_ieval_const q51.obj q46.obj q52 q51) (plot_id q51) :); (Plot.app (q19 q44 q51) (Plot.app (Plot.asLegal q50 q51) q55) :) :);
                                                                                 (@plot_fun q46 (fun i => Obj.Sub q49) (fun i x => Scale.R G) q6 q15 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                                                                                 (fun i x => q13 (ieval q18 q44) (q48 i)) q57 :) :); (@plot_fun q45 (fun i => Obj.Sub q49) (fun i x => Obj.Sub q49 → Scale.R G) q6 q16 (fun i =>
                                                                                 Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun i x x_1 => q13 (ieval q18 q44) x) q59 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q27 q43) q62
                                                                                 (@plot_proof q17 _ q62) :) :); (@plot_fun q11 (fun i => Legal (q13 i)) (fun i x => Piece G) (trivialSpace Unit) Piece.space (fun i => instLawTrivialSpaceUnit
                                                                                 (Legal (q13 i))) (fun i x => Piece.instLawSpace) (fun i lh => crossDensity (q9 (ieval q12 i)) (q9 (ieval q12 i)) (fun x x_1 => q13 i x) (q83
                                                                                 (q13 i) lh)) q64 :) :); (@plot_fun q7 (fun i => Obj.Sub (q4 (ieval q8 i)) → Scale.R G) (fun i x => Legal x → Piece G) q16 (Space.hom
                                                                                 (trivialSpace Unit) Piece.space) (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i h lh => crossDensity (q9 i) (q9 i) (fun x x_1 => h x)
                                                                                 (q83 h lh)) q85 :) :); (@plot_fun q2 (fun i => Flag (q4 i)) (fun i x => (h : Obj.Sub (q4 i) → Scale.R G) → Legal h → Piece G) (space C) q88 (fun i =>
                                                                                 instLawSpace) (fun i x => instLawForallHom) (fun i X h lh => crossDensity X X (fun x x_1 => h x) (q83 h lh)) q87 :) :);
                                                                                 (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Flag x → (h : Obj.Sub x → Scale.R G) → Legal h → Piece G) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                                    (Space.prod.{2, 2} q6 q6)) (Space.hom (space C) q88) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} X h lh =>
                                                                                    crossDensity X X (fun x x_1 => h x) (q83 h lh)) q90 :))

theorem lift_layer (lh : Legal h) :
    X.lift h = (X.density h lh).integral :=
  cross_layer ..

theorem density_val (lh t) :
    X.density h lh t = h (X.cut t) - h ((0 : V.Flag).cut t) := rfl

theorem lift_const (a ma) (lh : Legal h) :
    (V.const a ma).lift h = G.res a * (h ⊤ - h ⊥) := by
  rw [← Piece.integral_stair _ ma]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), h ((const V a ma).cut t) - h (cut 0 t) = (if t ≤ a then h ⊤ - h ⊥ else 0) - if t ≤ 0 then h ⊤ - h ⊥ else 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := lift_layer (const V a ma) _ (fun (q1 : Probe) => lh q1)
      let q3 := h ⊤ - h ⊥
      have q4 := congrFun' (@congrArg _ (Scale.R G → Prop) _ _ Eq q2) (Piece.integral (Piece.stair a ma q3))
      have q7 := fun (q6 : Probe) => lh q6
      have q9 := fun (q5 : NSA.Obj.El (fixed ℝ)) => have q8 := (@id (Piece.Layer.Rule.Goal Eq q5 ((density (const V a ma) h q7).val q5) ((Piece.stair a ma q3).val q5) = (h ((const V a ma).cut q5) - h
        (cut 0 q5) = (if q5 ≤ a then q3 else 0) - if q5 ≤ 0 then q3 else 0)) (@congrArg _ Prop _ _ _ (@Piece.stair_val G a ma q3 q5)) :); (Eq.mpr q8 (q0 q5) :)
      exact Eq.mpr (id q4) (Piece.Layer.both q9)); intro t)
  rw [cut_const,cut_zero]
  split_ifs <;> ring

@[simp] theorem lift_zero : (0 : V.Flag).lift h = 0 := by
  rw [lift,cross]; split
  · (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), h (cut 0 t) - h (cut 0 t) = 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q3 := fun (q1 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal Eq q1 ((crossDensity 0 0 (fun x x_1 => h x) qi1).val q1) (Piece.val 0 q1)) (q0 q1)
        exact Piece.Layer.left q3); intro t); simp
  · rfl

theorem lift_add (k) (lh : Legal h) (lk : Legal k) :
    X.lift (fun x => h x + k x) = X.lift h + X.lift k := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), h (X.cut t) + k (X.cut t) - (h (cut 0 t) + k (cut 0 t)) = h (X.cut t) - h (cut 0 t) + (k (X.cut t) - k (cut 0 t)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Sub V) (q5 : Plot q4) => have q6 := (Plot.app (@Scale.legal_add G q2) (Plot.app (lh q2) q5) :);
        (Plot.app q6 (Plot.app (lk q2) q5) :) :); (@plot_fun q1 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                                                     (fun i x => h x + k x) q7 :)
      have q10 := @congrArg _ (Scale.R G → Prop) _ _ Eq (lift_layer X _ q9)
      have q12 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (lift_layer X _ (fun (q11 : Probe) => lh q11))
      have q14 := congr q12 (lift_layer X _ (fun (q13 : Probe) => lk q13))
      have q16 := fun (q15 : Probe) => lh q15
      have q18 := fun (q17 : Probe) => lk q17
      have q19 := @Piece.integral_add G (density X h q16) (density X k q18)
      have q22 := fun (q20 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal Eq q20 ((density X (fun x => h x + k x) q9).val q20) ((density X h q16 + density X k q18).val q20)) (q0 q20)
      exact Eq.mpr (id (congr q10 (Eq.trans q14 (Eq.symm q19)))) (Piece.Layer.both q22)); intro t); ring

theorem lift_neg (lh : Legal h) :
    X.lift (fun x => -h x) = -X.lift h := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), -h (X.cut t) - -h (cut 0 t) = -(h (X.cut t) - h (cut 0 t)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Sub V) (q5 : Plot q4) => Plot.app (@Scale.legal_neg G q2) (Plot.app (lh q2) q5) :);
        (@plot_fun q1 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => -h x) q7 :)
      have q10 := @congrArg _ (Scale.R G → Prop) _ _ Eq (lift_layer X _ q9)
      have q12 := @congrArg _ (Scale.R G) _ _ Neg.neg (lift_layer X _ (fun (q11 : Probe) => lh q11))
      have q14 := fun (q13 : Probe) => lh q13
      have q15 := Eq.symm (@Piece.integral_neg G (density X h q14))
      have q18 := fun (q16 : NSA.Obj.El (fixed ℝ)) => have q17 := (@id (Piece.Layer.Rule.Goal Eq q16 ((density X (fun x => -h x) q9).val q16) ((-density X h q14).val q16) = (-h (X.cut q16) - -h (cut 0 q16) = -(h (X.cut q16) - h
        (cut 0 q16)))) (@congrArg _ Prop _ _ _ (@Piece.neg_val G _ q16)) :); (Eq.mpr q17 (q0 q16) :)
      exact Eq.mpr (id (congr q10 (Eq.trans q12 q15))) (Piece.Layer.both q18)); intro t); ring

theorem lift_sub (k) (lh : Legal h) (lk : Legal k) :
    X.lift (fun x => h x - k x) = X.lift h - X.lift k := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), h (X.cut t) - k (X.cut t) - (h (cut 0 t) - k (cut 0 t)) = h (X.cut t) - h (cut 0 t) - (k (X.cut t) - k (cut 0 t)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Sub V) (q5 : Plot q4) => have q6 := (Plot.app (@Scale.legal_sub G q2) (Plot.app (lh q2) q5) :);
        (Plot.app q6 (Plot.app (lk q2) q5) :) :); (@plot_fun q1 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                                                     (fun i x => h x - k x) q7 :)
      have q10 := @congrArg _ (Scale.R G → Prop) _ _ Eq (lift_layer X _ q9)
      have q12 := @congrArg _ (Scale.R G → Scale.R G) _ _ HSub.hSub (lift_layer X _ (fun (q11 : Probe) => lh q11))
      have q14 := congr q12 (lift_layer X _ (fun (q13 : Probe) => lk q13))
      have q16 := fun (q15 : Probe) => lh q15
      have q18 := fun (q17 : Probe) => lk q17
      have q19 := @Piece.integral_sub G (density X h q16) (density X k q18)
      have q22 := fun (q20 : NSA.Obj.El (fixed ℝ)) => have q21 := (@id (Piece.Layer.Rule.Goal Eq q20 ((density X (fun x => h x - k x) q9).val q20) ((density X h q16 - density X k q18).val q20) = (h (X.cut q20) - k (X.cut q20) - (h
        (cut 0 q20) - k (cut 0 q20)) = h (X.cut q20) - h (cut 0 q20) - (k (X.cut q20) - k (cut 0 q20)))) (@congrArg _ Prop _ _ _ (@Piece.sub_val G _ _ q20)) :); (Eq.mpr q21 (q0 q20) :)
      exact Eq.mpr (id (congr q10 (Eq.trans q14 (Eq.symm q19)))) (Piece.Layer.both q22)); intro t); ring

theorem lift_mul (c : G.R) (lh : Legal h) :
    X.lift (fun x => c * h x) = c * X.lift h := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), c * h (X.cut t) - c * h (cut 0 t) = c * (h (X.cut t) - h (cut 0 t)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Sub V) (q5 : Plot q4) => have q6 := (Plot.app (@Scale.legal_mul G q2) (@legal_auto _ _ _
        (Scale.instAllLegalR G) c q2) :); (Plot.app q6 (Plot.app (lh q2) q5) :) :); (@plot_fun q1 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x =>
                                                                                       Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => c * h x) q7 :)
      have q10 := @congrArg _ (Scale.R G → Prop) _ _ Eq (lift_layer X _ q9)
      have q12 := @congrArg _ (Scale.R G) _ _ (HMul.hMul c) (lift_layer X _ (fun (q11 : Probe) => lh q11))
      have q14 := fun (q13 : Probe) => lh q13
      have q15 := Eq.symm (@Piece.integral_smul G (density X h q14) c)
      have q18 := fun (q16 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal Eq q16 ((density X (fun x => c * h x) q9).val q16) ((c • density X h q14).val q16)) (q0 q16)
      exact Eq.mpr (id (congr q10 (Eq.trans q12 q15))) (Piece.Layer.both q18)); intro t); ring

theorem lift_div (c : G.R) (lh : Legal h) :
    X.lift (fun x => h x / c) = X.lift h / c := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), h (X.cut t) / c - h (cut 0 t) / c = (h (X.cut t) - h (cut 0 t)) / c from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Sub V) (q5 : Plot q4) => Plot.app (@Scale.legal_div_const G c q2) (Plot.app (lh q2) q5) :);
        (@plot_fun q1 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => h x / c) q7 :)
      have q10 := @congrArg _ (Scale.R G → Prop) _ _ Eq (lift_layer X _ q9)
      have q12 := @congrArg _ (Scale.R G → Scale.R G) _ _ HDiv.hDiv (lift_layer X _ (fun (q11 : Probe) => lh q11))
      have q14 := fun (q13 : Probe) => lh q13
      have q15 := Eq.symm (@Piece.integral_div G (density X h q14) c)
      have q18 := fun (q16 : NSA.Obj.El (fixed ℝ)) => have q17 := (@id (Piece.Layer.Rule.Goal Eq q16 ((density X (fun x => h x / c) q9).val q16) ((Piece.div (density X h q14) c).val q16) = (h (X.cut q16) / c - h (cut 0 q16) / c = (h
        (X.cut q16) - h (cut 0 q16)) / c)) (@congrArg _ Prop _ _ _ (@Piece.div_val G _ c q16)) :); (Eq.mpr q17 (q0 q16) :)
      exact Eq.mpr (id (congr q10 (Eq.trans (congrFun' q12 c) q15))) (Piece.Layer.both q18)); intro t); ring

theorem lift_mix {I : NSA.Obj.{0}} (μ : HMeasure I) [G.ModMass μ] [HMeasure.SlimSupport μ]
    (f : I → V.Sub → G.R) (lf : Legal f) :
    X.lift (fun x => reval μ (fun i => f i x)) =
      reval μ (fun i => X.lift (f i)) := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), ((reval μ fun i => f i (X.cut t)) - reval μ fun i => f i (cut 0 t)) = reval μ fun i => f i (X.cut t) - f i (cut 0 t) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q21 := fun (q1 : Probe) => have q19 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Sub V) (q5 : Plot q4) => have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) I q2 :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HMeasure I)) μ q2 :); have q16 := (fun (q10 : Probe) (q11 : NSA.Obj.El (Arr q10.obj q2.obj)) (q12 : NSA.Obj.El q10.obj → NSA.Obj.El I)
        (q13 : Plot q12) => have q14 := (Plot.app (@legal_ieval_const q10.obj q2.obj q11 q10) (plot_id q10) :); (Plot.app (Plot.app (lf q10) q13) (Plot.app (Plot.asLegal q5 q10) q14) :) :); have q17 := (@plot_fun q2 (fun i => NSA.Obj.El I)
        (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => f i_1 (q4 i)) q16 :); (@plot_reval _ _ _ _ (fun
        (q6 : NSA.Obj.El q2.obj) => qi2) _ (fun (q7 : NSA.Obj.El q2.obj) => qi1) q8 q9 q17 :) :);
        (@plot_fun q1 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => reval μ fun i =>
           f i x) q19 :)
      have q22 := @congrArg _ (Scale.R G → Prop) _ _ Eq (lift_layer X _ q21)
      have q27 := fun (q23 : NSA.Obj.El I) => have q26 := (fun (q24 : Probe) => Plot.app (lf q24) (@legal_auto _ _ _ (NSA.instAllLegalEl I) q23 q24) :); (lift_layer X _ q26 :)
      have q28 := @reval.congr_simp _ _ _ _ rfl qi1 _ _ (funext q27)
      have q42 := @legal_auto _ _ _ (NSA.instAllLegalEl I)
      have q44 := fun (q29 : Probe) => have q41 := (fun (q30 : Probe) (q31 : NSA.Obj.El (Arr q30.obj q29.obj)) (q32 : NSA.Obj.El q30.obj → NSA.Obj.El I) (q33 : Plot q32) => have q34 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q30 :);
        have q35 := (Plot.app (Plot.app (@legal_density G κ C q30) q34) (@legal_auto _ _ _ (@instAllLegal G κ C V) X q30) :); have q39 := (fun (q36 : NSA.Obj.El q30.obj) (q37 : Probe) => have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl I)
        (q32 q36) q37 :); (Plot.app (lf q37) q38 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q35 (Plot.app (lf q30) q33)) q39 (@plot_proof _ (fun i => Legal (f (q32 i))) q39) :) :);
        (@plot_fun q29 (fun i => NSA.Obj.El I) (fun i x => Piece G) (internalSpace Dyn) Piece.space (fun i => instLawElInternalSpaceDyn I) (fun i x => Piece.instLawSpace) (fun i i_1 => density X (f i_1) fun I_1 => Plot.app (lf I_1)
           (q42 i_1 I_1)) q41 :)
      have q45 := Eq.symm (@Piece.integral_mix _ _ _ qi1 qi2 _ q44)
      have q48 := fun (q46 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal Eq q46 ((density X (fun x => reval μ fun i => f i x) q21).val q46) ((Piece.mix μ (fun i => density X (f i) fun I_1 => Plot.app (lf I_1)
        (q42 i I_1)) q44).val q46)) (q0 q46)
      exact Eq.mpr (id (congr q22 (Eq.trans q28 q45))) (Piece.Layer.both q48)); intro t)
  open Tally in (suffices q0 : ∀ (i : NSA.Obj.El I), f i (X.cut t) - f i (cut 0 t) = f i (X.cut t) - f i (cut 0 t) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2
                    have q5 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) (X.cut t) q1 :); (Plot.app (Plot.app (lf q1) q3) q4 :)
                    let q6 : (Space.{1}) := Space.witness (internalSpace Dyn)
                    have q7 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q6 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i (X.cut t)) q5
                    have q8 := @Tally.Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) (reval μ) (Tally.instSummatorRElReval μ) (fun i => f i (X.cut t)) q7
                    have q13 := fun (q9 : Probe) (q10 : NSA.Obj.El q9.obj → NSA.Obj.El I) (q11 : Plot q10) => have q12 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) (cut 0 t) q9 :); (Plot.app (Plot.app (lf q9) q11) q12 :)
                    have q14 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q6 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i (cut 0 t)) q13
                    have q15 := @Tally.Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) (reval μ) (Tally.instSummatorRElReval μ) (fun i => f i (cut 0 t)) q14
                    have q23 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El I) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) (X.cut t) q16 :); have q20 := (Plot.app (@Scale.legal_sub G q16)
                      (Plot.app (Plot.app (lf q16) q18) q19) :); have q21 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) (cut 0 t) q16 :); (Plot.app q20 (Plot.app (Plot.app (lf q16) q18) q21) :)
                    have q24 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q6 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i (X.cut t) - f i (cut 0 t)) q23
                    have q25 := @Tally.Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) (reval μ) (Tally.instSummatorRElReval μ) (fun i => f i (X.cut t) - f i (cut 0 t)) q24
                    have q26 := @Tally.instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qi2 qi1 _ (@Tally.instSupportSupp I μ)
                    have q27 := @Scale.instIsStrictOrderedRingR G
                    exact @Tally.Sums.pointwise _ _ _ _ _ _ false (Tally.Attains.instAscendEq (reval μ) false) _ _ _ _ (Tally.Sums.sub _ q8 q15) q25 True.intro q0))
  intro; rfl

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

namespace OAI.NumberTheory.RankCircuits.NSA
variable {G : Scale} {κ : HX.Sig G}

def Piece.window (a b : ℝˢ) (ma : G.Mod a) (mb : G.Mod b)
    (f : ℝˢ → G.R) (l : Legal f) :=
  Piece.make (fun t => if a < t ∧ t ≤ b then f t else 0) (by exact fun I => plot_fun fun J r x a_1 => plot_ite (Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 < ρ.2)
                                                               (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty a) J) a_1)))
                                                               (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                                               (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) a_1) (legal_auto b J)))) (Plot.app (l J) a_1) (legal_auto 0 J))
    a b ma mb (fun _ h => if_neg h)

set_option maxRecDepth 100000 in
theorem Piece.legal_window : Legal (@window G) := by unfold window; (set_option backward.isDefEq.respectTransparency false in
                                                                              let q5 := fixed ℝ
                                                                              let q7 := internalSpace Dyn
                                                                              let q16 := trivialSpace Unit
                                                                              let q25 := Space.witness q7
                                                                              let q26 := Space.hom q7 q25
                                                                              have q56 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                                              have q109 := fun (q92 : Obj.El q5) (q93 : Obj.El q5) (q94 : Obj.El q5 → Scale.R G) (q95 : Legal q94) (q96 : Probe) => have q107 := (fun (q97 : Probe)
                                                                                (q98 : Obj.El (Arr q97.obj q96.obj)) (q99 : Obj.El q97.obj → Obj.El q5) (q100 : Plot q99) => have q101 := (@legal_auto _ _ _ q56
                                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q5 Transfer.Prog.empty q92) q97 :); have q102 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2)
                                                                                (Transfer.Prog.plot_push _ (fun ρ => ℝ) q101 q100) :); have q103 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q97 :);
                                                                                have q104 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q103 q100) (@legal_auto _ _ _ (instAllLegalEl q5) q93 q97) :);
                                                                                have q105 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q104 :); (@plot_ite q97 (fun i => Scale.R G) q25 _ (fun i => q92 < q99 i ∧ q99 i ≤ q93)
                                                                                (fun i => instDecidableAnd) (fun i => q94 (q99 i)) (fun i => 0) (Plot.app (Plot.app (legal_and q97) q102) q105) (Plot.app (q95 q97) q100) (@legal_auto _ _ _
                                                                                (Scale.instAllLegalR G) 0 q97) :) :); (@plot_fun q96 (fun i => Obj.El q5) (fun i x => Scale.R G) q7 q25 (fun i => instLawElInternalSpaceDyn q5) (fun i x =>
                                                                                                                         Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => if q92 < t ∧ t ≤ q93 then q94 t else 0) q107 :)
                                                                              have q116 := fun (q110 : Obj.El q5) (q111 : Obj.El q5) (q112 : Obj.El q5 → Scale.R G) (q113 : Obj.El q5) (q114 : ¬(q110 < q113 ∧ q113 ≤ q111)) =>
                                                                                @if_neg _ instDecidableAnd q114 (Scale.R G) (q112 q113) 0
                                                                              let q121 := Space.hom q26 (Space.hom q16 space)
                                                                              let q124 := Space.hom q16 q121
                                                                              let q127 := Space.hom q16 q124
                                                                              exact fun (q1 : Probe) => have q129 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El q5) (q6 : Plot q4) => have q126 := (fun
                                                                                (q8 : Probe) (q9 : Obj.El (Arr q8.obj q2.obj)) (q10 : Obj.El q8.obj → Obj.El q5) (q11 : Plot q10) => have q123 := (fun (q12 : Probe) (q13 : Obj.El
                                                                                (Arr q12.obj q8.obj)) (q14 : ∀ (j : Obj.El q12.obj), Scale.Mod G (q4 (ieval q9 (ieval q13 j)))) (q15 : Plot q14) => have q120 := (fun (q17 : Probe)
                                                                                (q18 : Obj.El (Arr q17.obj q12.obj)) (q19 : ∀ (j : Obj.El q17.obj), Scale.Mod G (q10 (ieval q13 (ieval q18 j)))) (q20 : Plot q19) => have q118 := (fun
                                                                                (q21 : Probe) (q22 : Obj.El (Arr q21.obj q17.obj)) (q23 : Obj.El q21.obj → Obj.El q5 → Scale.R G) (q24 : Plot q23) => have q91 := (fun (q27 : Probe)
                                                                                (q28 : Obj.El (Arr q27.obj q21.obj)) (q29 : ∀ (j : Obj.El q27.obj), Legal (q23 (ieval q28 j))) (q30 : Plot q29) => have q48 := (fun (q31 : Probe) (q32 : Obj.El
                                                                                (Arr q31.obj q27.obj)) (q33 : Obj.El q31.obj → Obj.El q5) (q34 : Plot q33) => have q35 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                                (Option Unit))) Transfer.Prog.empty q31 :); have q36 := (Plot.app (@legal_ieval_const q31.obj q27.obj q32 q31) (plot_id q31) :); have q37 := (Plot.app
                                                                                (@legal_ieval_const q27.obj q21.obj q28 q31) q36 :); have q38 := (Plot.app (@legal_ieval_const q21.obj q17.obj q22 q31) q37 :); have q39 := (Plot.app
                                                                                (@legal_ieval_const q17.obj q12.obj q18 q31) q38 :); have q40 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q31) q39 :); have q41 := (Plot.app
                                                                                (@legal_ieval_const q8.obj q2.obj q9 q31) q40 :); have q42 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q35 (Plot.app (Plot.asLegal q6 q31) q41) :);
                                                                                have q43 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q42 q34) :); have q44 := (Transfer.Prog.plot_push _
                                                                                (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q35 q34) (Plot.app (Plot.asLegal q11 q31) q40) :); have q45 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                                                ρ.1.2 ≤ ρ.2) q44 :); have q46 := (Plot.app (Plot.app (Plot.asLegal q24 q31) q37) q34 :); (@plot_ite q31 (fun i => Scale.R G) q25 _ (fun i => q4 (ieval q9
                                                                                (ieval q13 (ieval q18 (ieval q22 (ieval q28 (ieval q32 i)))))) < q33 i ∧ q33 i ≤ q10 (ieval q13 (ieval q18 (ieval q22 (ieval q28 (ieval q32 i)))))) (fun i =>
                                                                                instDecidableAnd) (fun i => q23 (ieval q28 (ieval q32 i)) (q33 i)) (fun i => 0) (Plot.app (Plot.app (legal_and q31) q43) q45) q46 (@legal_auto _ _ _
                                                                                (Scale.instAllLegalR G) 0 q31) :) :); have q49 := (@plot_fun q27 (fun i => Obj.El q5) (fun i x => Scale.R G) q7 q25 (fun i => instLawElInternalSpaceDyn q5)
                                                                                (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => if q4 (ieval q9 (ieval q13 (ieval q18 (ieval q22 (ieval q28 i))))) < t ∧ t ≤ q10 (ieval q13
                                                                                (ieval q18 (ieval q22 (ieval q28 i)))) then q23 (ieval q28 i) t else 0) q48 :);
                                                                                have q69 : (∀ (q50 : Obj.El q27.obj) (q51 : Probe), Plot fun (i : Obj.El q51.obj) (t : Obj.El q5) => if q4 (ieval q9 (ieval q13 (ieval q18 (ieval q22
                                                                                  (ieval q28 q50))))) < t ∧ t ≤ q10 (ieval q13 (ieval q18 (ieval q22 (ieval q28 q50)))) then q23 (ieval q28 q50) t else OfNat.ofNat (nat_lit 0)) := (fun
                                                                                (q50 : Obj.El q27.obj) => let q57 := (ieval q13 (ieval q18 (ieval q22 (ieval q28 q50))) :); let q58 := (q4 (ieval q9 q57) :); (fun (q51 : Probe) =>
                                                                                have q66 := (fun (q52 : Probe) (q53 : Obj.El (Arr q52.obj q51.obj)) (q54 : Obj.El q52.obj → Obj.El q5) (q55 : Plot q54) => have q59 := (@legal_auto _ _ _ q56
                                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q5 Transfer.Prog.empty q58) q52 :); have q60 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2)
                                                                                (Transfer.Prog.plot_push _ (fun ρ => ℝ) q59 q55) :); have q61 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q52 :);
                                                                                have q62 := (@legal_auto _ _ _ (instAllLegalEl q5) (q10 q57) q52 :); have q63 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                ℝ) q61 q55) q62 :); have q64 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q63 :); (@plot_ite q52 (fun i => Scale.R G) q25 _ (fun i =>
                                                                                q58 < q54 i ∧ q54 i ≤ q10 q57) (fun i => instDecidableAnd) (fun i => q23 (ieval q28 q50) (q54 i)) (fun i => 0) (Plot.app (Plot.app (legal_and q52) q60) q64)
                                                                                (Plot.app (q29 q50 q52) q55) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q52) :) :); (@plot_fun q51 (fun i => Obj.El q5) (fun i x => Scale.R G) q7 q25
                                                                                (fun i => instLawElInternalSpaceDyn q5) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => if q58 < t ∧ t ≤ q10 q57 then q23
                                                                                (ieval q28 q50) t else 0) q66 :) :) :); have q70 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_make G q27) q49) q69 (@plot_proof q27 _ q69) :);
                                                                                have q71 := (Plot.app (@legal_ieval_const q27.obj q21.obj q28 q27) (plot_id q27) :); have q72 := (Plot.app (@legal_ieval_const q21.obj q17.obj q22 q27) q71 :);
                                                                                have q73 := (Plot.app (@legal_ieval_const q17.obj q12.obj q18 q27) q72 :); have q74 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q27) q73 :);
                                                                                have q75 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q27) q74 :); have q76 := (Plot.app q70 (Plot.app (Plot.asLegal q6 q27) q75) :);
                                                                                have q77 := (Plot.app q76 (Plot.app (Plot.asLegal q11 q27) q74) :); have q79 := (fun (q78 : Obj.El q27.obj) => q14 (ieval q18 (ieval q22 (ieval q28 q78))) :);
                                                                                have q80 := (@Plot.app _ _ _ _ _ _ _ _ q77 q79 (@plot_proof q27 _ q79) :); have q82 := (fun (q81 : Obj.El q27.obj) => q19 (ieval q22 (ieval q28 q81)) :);
                                                                                have q83 := (@Plot.app _ _ _ _ _ _ _ _ q80 q82 (@plot_proof q27 _ q82) :); have q89 := (fun (q84 : Obj.El q27.obj) => fun (q85 : Obj.El q5) (q86 : ¬(q4
                                                                                (ieval q9 (ieval q13 (ieval q18 (ieval q22 (ieval q28 q84))))) < q85 ∧ q85 ≤ q10 (ieval q13 (ieval q18 (ieval q22 (ieval q28 q84)))))) =>
                                                                                @if_neg _ instDecidableAnd q86 (Scale.R G) (q23 (ieval q28 q84) q85) 0 :); (@Plot.app _ _ _ _ _ _ _ _ q83 q89 (@plot_proof q27 _ q89) :) :); (@plot_fun q21
                                                                                (fun i => Legal (q23 i)) (fun i x => Piece G) q16 space (fun i => instLawTrivialSpaceUnit (Legal (q23 i))) (fun i x => instLawSpace) (fun i l => make (fun t =>
                                                                                if q4 (ieval q9 (ieval q13 (ieval q18 (ieval q22 i)))) < t ∧ t ≤ q10 (ieval q13 (ieval q18 (ieval q22 i))) then q23 i t else 0) (q109 (q4 (ieval q9 (ieval q13
                                                                                (ieval q18 (ieval q22 i))))) (q10 (ieval q13 (ieval q18 (ieval q22 i)))) (q23 i) l) (q4 (ieval q9 (ieval q13 (ieval q18 (ieval q22 i))))) (q10 (ieval q13
                                                                                (ieval q18 (ieval q22 i)))) (q14 (ieval q18 (ieval q22 i))) (q19 (ieval q22 i)) (q116 (q4 (ieval q9 (ieval q13 (ieval q18 (ieval q22 i))))) (q10 (ieval q13
                                                                                (ieval q18 (ieval q22 i)))) (q23 i))) q91 :) :); (@plot_fun q17 (fun i => Obj.El q5 → Scale.R G) (fun i x => Legal x → Piece G) q26 (Space.hom q16 space)
                                                                                (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i f l => make (fun t => if q4 (ieval q9 (ieval q13 (ieval q18 i))) < t ∧ t ≤ q10 (ieval q13
                                                                                (ieval q18 i)) then f t else 0) (q109 (q4 (ieval q9 (ieval q13 (ieval q18 i)))) (q10 (ieval q13 (ieval q18 i))) f l) (q4 (ieval q9 (ieval q13 (ieval q18 i))))
                                                                                (q10 (ieval q13 (ieval q18 i))) (q14 (ieval q18 i)) (q19 i) (q116 (q4 (ieval q9 (ieval q13 (ieval q18 i)))) (q10 (ieval q13 (ieval q18 i))) f)) q118 :) :);
                                                                                (@plot_fun q12 (fun i => Scale.Mod G (q10 (ieval q13 i))) (fun i x => (f : Obj.El q5 → Scale.R G) → Legal f → Piece G) q16 q121 (fun i =>
                                                                                instLawTrivialSpaceUnit (Scale.Mod G (q10 (ieval q13 i)))) (fun i x => instLawForallHom) (fun i mb f l => make (fun t => if q4 (ieval q9
                                                                                (ieval q13 i)) < t ∧ t ≤ q10 (ieval q13 i) then f t else 0) (q109 (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) f l) (q4 (ieval q9 (ieval q13 i))) (q10
                                                                                (ieval q13 i)) (q14 i) mb (q116 (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) f)) q120 :) :); (@plot_fun q8 (fun i => Scale.Mod G (q4 (ieval q9 i)))
                                                                                (fun i x => Scale.Mod G (q10 i) → (f : Obj.El q5 → Scale.R G) → Legal f → Piece G) q16 q124 (fun i => instLawTrivialSpaceUnit (Scale.Mod G (q4 (ieval q9 i))))
                                                                                (fun i x => instLawForallHom) (fun i ma mb f l => make (fun t => if q4 (ieval q9 i) < t ∧ t ≤ q10 i then f t else 0) (q109 (q4 (ieval q9 i)) (q10 i) f l) (q4
                                                                                (ieval q9 i)) (q10 i) ma mb (q116 (q4 (ieval q9 i)) (q10 i) f)) q123 :) :); (@plot_fun q2 (fun i => Obj.El q5) (fun i x => Scale.Mod G
                                                                                (q4 i) → Scale.Mod G x → (f : Obj.El q5 → Scale.R G) → Legal f → Piece G) q7 q127 (fun i => instLawElInternalSpaceDyn q5) (fun i x => instLawForallHom)
                                                                                (fun i b ma mb f l => make (fun t => if q4 i < t ∧ t ≤ b then f t else 0) (q109 (q4 i) b f l) (q4 i) b ma mb (q116 (q4 i) b f)) q126 :) :);
                                                                                (@plot_fun q1 (fun i => Obj.El q5) (fun i x => (b : Obj.El q5) → Scale.Mod G x → Scale.Mod G b → (f : Obj.El q5 → Scale.R G) → Legal f → Piece G) q7
                                                                                   (Space.hom q7 q127) (fun i => instLawElInternalSpaceDyn q5) (fun i x => instLawForallHom) (fun i a b ma mb f l => make (fun t =>
                                                                                   if a < t ∧ t ≤ b then f t else 0) (q109 a b f l) a b ma mb (q116 a b f)) q129 :))

theorem Piece.window_val (a b ma mb) (f : ℝˢ → G.R) (l t) :
    Piece.window a b ma mb f l t = if a < t ∧ t ≤ b then f t else 0 := rfl

/-- Line integral on (a,b]. -/
def lineInt (a b : ℝˢ) (f : ℝˢ → G.R)
    (ma : G.Mod a) (mb : G.Mod b) :=
  reval (G.line a b ma mb) f

theorem legal_lineInt : Legal (@lineInt G) := by unfold lineInt; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_reval
                                                   (legal_auto (fixed ℝ) J_4) (Plot.app (Plot.app (Plot.app (Plot.app (Scale.legal_line J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                   (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                                   (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof fun i => x_3 (ieval r_3 i))) (plot_proof fun i =>
                                                   x_4 i)) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))

open Tally in
theorem lineInt_layer (a b) (f : ℝˢ → G.R) (ma mb) (l : Legal f) :
    lineInt a b f ma mb = (Piece.window a b ma mb f l).integral := by
  rw [lineInt, Piece.integral_eq ma mb (fun _ h => if_neg h)]
  (suffices q0 : ∀ i ∈ HMeasure.supp (Scale.line G a b ma mb), f i = (Piece.window a b ma mb f l).val i from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El (fixed ℝ)) (q3 : Plot q2) => Plot.app (l q1) q3
      have q5 := @legal_fun (Obj.El (fixed ℝ)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (fixed ℝ)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) q4
      let q6 := Scale.line G a b ma mb
      have q7 := Scale.instModMassLine ma mb
      let q8 : ((Obj.El (fixed ℝ) → Scale.R G) → Scale.R G) := reval q6
      have q9 := Scale.instSlimSupportLine ma mb
      have q10 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El (fixed ℝ)) q8 (instSummatorRElReval q6) (fun i => f i) q5
      have q16 := fun (q11 : Probe) (q12 : Obj.El q11.obj → Obj.El (fixed ℝ)) (q13 : Plot q12) => have q14 := (@legal_auto _ _ _ (@Piece.instAllLegal G) (Piece.window a b ma mb f l) q11 :);
        (Plot.app (Plot.app (@Piece.legal_val G q11) q14) q13 :)
      have q17 := @legal_fun (Obj.El (fixed ℝ)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (fixed ℝ)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
        (Piece.window a b ma mb f l).val i) q16
      have q18 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El (fixed ℝ)) q8 (instSummatorRElReval q6) (fun i => (Piece.window a b ma mb f l).val i) q17
      have q19 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q9 q7 _ (@instSupportSupp (fixed ℝ) q6)
      have q20 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.along _ _ _ _ _ Eq false (Attains.instAscendEq q8 false) _ _ _ _ q10 q18 True.intro q0))
  intro t ht; exact (if_pos (Scale.line_supp ht)).symm

open Growth in
theorem lineInt_const {a b : ℝˢ} (h : a ≤ b) (x : G.R) {ma mb} :
    lineInt a b (fun _ => x) ma mb = (G.res b - G.res a) * x := by
  rw [lineInt,Scale.reval_line_const,max_eq_left (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := Scale.res G b - Scale.res G a
                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                      let q6 := Scale.R.val (Scale.res G b) - Scale.R.val (Scale.res G a)
                                                      have q7 := Tropic.Op.subRow q5 b (Scale.R.val (Scale.res G b))
                                                      let q8 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val q2)
                                                      let q9 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => a - Scale.R.val (Scale.res G a)) fun h => Tropic.Step.one q5)
                                                                                        (Tropic.fork q5 2 (fun h => q8) (Tropic.fork q5 3 (fun h => q6) fun h => Scale.R.val (Scale.res G a)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h =>
                                                        Scale.R.val (Scale.res G b)) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 a b) fun h => b)) (Tropic.fork q5 8 (fun h => a) (Tropic.fork q5 9 (fun h => b - Scale.R.val (Scale.res G b))
                                                        fun h => Tropic.Step.zero q5))) }
                                                      have q10 := Tropic.spot_intro q5 q9 9 (b - Scale.R.val (Scale.res G b)) 17 rfl rfl
                                                      have q11 := Tropic.spot_intro q5 q9 5 (Scale.R.val (Scale.res G b)) 17 rfl rfl
                                                      have q12 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ (Tropic.spot_intro q5 q9 7 b 17 rfl rfl) q7
                                                      have q13 := Tropic.spot_intro q5 q9 0 (a - Scale.R.val (Scale.res G a)) 17 rfl rfl
                                                      have q14 := Tropic.spot_intro q5 q9 4 (Scale.R.val (Scale.res G a)) 17 rfl rfl
                                                      have q15 := Tropic.Op.subRow q5 a (Scale.R.val (Scale.res G a))
                                                      have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ (Tropic.spot_intro q5 q9 8 a 17 rfl rfl) q15
                                                      have q17 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                      have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 3 q6 17 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 17 rfl rfl) _ _
                                                        (@Tropic.spot_intro q5 _ 5 _ 17 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 6 _ 17 rfl rfl) b _
                                                        (@Tropic.spot_intro q5 _ 7 b 17 rfl rfl) a _ (@Tropic.spot_intro q5 _ 8 a 17 rfl rfl) (@Tropic.Op.subRow q5 a b))) _ q17
                                                      have q19 := Tropic.spot_intro q5 q9 6 (Tropic.Op.sub q5 a b) 17 rfl rfl
                                                      have q20 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 a b)) (Tropic.Op.leSub q5 a b) h
                                                      have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q19 q20)
                                                      have q23 := Tropic.spot_intro q5 q9 1 (Tropic.Step.one q5) 17 rfl rfl
                                                      let q27 := Tropic.Step.two q5
                                                      have q37 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) (Tropic.Step.one q5) (b - Scale.R.val (Scale.res G b))) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G b) mb)
                                                      have q41 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (Tropic.spot_intro q5 q9 2 q8 17 rfl rfl) q6 _
                                                        (Tropic.spot_intro q5 q9 3 q6 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 10 _ 17 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
                                                      have q42 := Tropic.spot_intro q5 q9 10 (Tropic.Step.zero q5) 17 rfl rfl
                                                      have q58 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) (Tropic.Step.one q5) (a - Scale.R.val (Scale.res G a))) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G a) ma)
                                                      have q60 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))) 17 rfl rfl
                                                      have q62 := fun (q1 : ¬0 ≤ q2) => have q26 := (fun (q24 : Tropic.Good q5 false false q6) => have q25 := (@Iff.mpr _ (Tropic.Good q5 true false q6) (@RTrop.le G 0 q2)
                                                        (Tropic.Step.of_zero q5 q6 false q24) :); (q1 q25 :) :); have q33 := (fun (q30 : @Eq (Obj.El (fixed ℝ)) (@Scale.R.val G 0) (Scale.R.val q2)) =>
                                                        have q31 := (Tropic.Step.of_zero q5 q6 false (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q6) q30) :); have q32 := (@Iff.mpr _ (Tropic.Good q5 true false q6) (@RTrop.le G 0 q2) q31 :);
                                                        (q1 q32 :) :); have q34 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr (@Iff.refl _) q33) :); have q36 := (fun (q29 : ¬Tropic.Cmp q5 (Scale.v G) (Tropic.Step.one q5) q8) =>
                                                        @Iff.mp _ (¬¬Grow (Scale.v G) 1 q8) (@Iff.refl _) q34 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q5 q9 2 q8 17 rfl rfl)
                                                        (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36)
                                                        (Tropic.Step.cmp_z _ _ _ _ q37) :); have q47 := (fun (q40 : ¬Tropic.Cmp q5 q27 q8 q6) => have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                        (Tropic.spot_intro q5 q9 3 q6 17 rfl rfl) q40 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))
                                                        (Tropic.Lin.ofGood _ _ false q8 true _ _ q42 rfl) (Tropic.Pack.spot (Nat.pow 17 3)) q43 :); (Tropic.Lin.finish q5 q9 false q8 true (Tropic.Pack.spot (Nat.pow 17 2))
                                                        (Tropic.spot_intro q5 q9 2 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.spot (Nat.pow 17 3))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 0 (@Tropic.checked q5 q9 _ 17 rfl rfl) q45 :) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q9 2 q8 17 rfl rfl) _ _
                                                        (Tropic.spot_intro q5 q9 3 q6 17 rfl rfl) (Classical.byContradiction q47) q45 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q51 := (fun (q22 : Tropic.Promo q5 true q6 (b - Scale.R.val
                                                        (Scale.res G b))) => have q28 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q22) q26 :); have q39 := (Tropic.Mag.weak _ _ _ q27 _ _
                                                        (Tropic.spot_intro q5 q9 3 q6 17 rfl rfl) _ _ q10 (Tropic.Step.promo_cmp _ _ _ _ q22) q26 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q49 := (Tropic.Mag.plus _ _ _ _ q38 _
                                                        (Tropic.Mag.plus _ _ _ _ q39 _ q48) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q23 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                        (@Scale.res_approx G b) mb)) q28 _ q49 (@Tropic.checked q5 q9 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q54 := (fun (q53 : Tropic.Good q5 true false q6) => q1
                                                        (@Iff.mpr _ _ (@RTrop.le G 0 q2) q53) :); have q56 := (fun (q3 : ¬Tropic.Promo q5 false q6 (a - Scale.R.val (Scale.res G a))) => have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q10 q51) (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q3) :);
                                                        (Tropic.Lin.finish q5 q9 true q6 false (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro q5 _ 3 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.swap
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q52) 0
                                                        (@Tropic.checked q5 q9 _ 17 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q59 := (Tropic.Mag.plus _ _ _ _ q38 _
                                                        (@Tropic.Mag.plus q5 q9 _ _ (@Tropic.Mag.weak q5 q9 _ q27 q6 _ (Tropic.spot_intro q5 q9 3 q6 17 rfl rfl) _ _ q13 q57 q26 (Tropic.Mag.twoMark q5 (Scale.v G))) _ q48) :);
                                                        have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q23 q58 (Tropic.Step.cmp_link _ q27 _ _ q57 q26) _ q59 q60 :); (Tropic.Mag.finish _ _ q61 :)
                                                      exact Classical.byContradiction q62))]

end OAI.NumberTheory.RankCircuits.NSA

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₁ : HX.Sig G} {D : HX G κ₁} {V : C.Obj} {W : D.Obj}
variable {X : V.Flag} {Y : W.Flag} {a b : ℝˢ}

/-- Layer formula on (a,b]. -/
theorem Within.cross (hx : X.Within a b) (hy : Y.Within a b) (e : a ≤ b)
    (h : V.Sub → W.Sub → G.R)
    (ma : G.Mod a) (mb : G.Mod b)
    (l : Legal h) :
    X.cross Y h =
      G.res a * h ⊤ ⊤ - G.res b * h ⊥ ⊥ +
      lineInt a b (fun t => h (X.cut t) (Y.cut t)) ma mb := by
  rw [← Piece.integral_stair _ ma, ← Piece.integral_stair _ mb]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), h (X.cut t) (Y.cut t) - h (cut 0 t)
     (cut 0 t) = ((if t ≤ a then h ⊤ ⊤ else 0) - if t ≤ 0 then h ⊤ ⊤ else 0) - ((if t ≤ b then h ⊥ ⊥ else 0) - if t ≤ 0 then h ⊥ ⊥ else 0) + if a < t ∧ t ≤ b then h (X.cut t) (Y.cut t) else 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @congrArg _ (Scale.R G → Prop) _ _ Eq (cross_layer X Y _ (fun (q1 : Probe) => l q1))
      let q3 := Piece.stair a ma (h ⊤ ⊤)
      let q4 := Piece.stair b mb (h ⊥ ⊥)
      have q5 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (Eq.symm (@Piece.integral_sub G q3 q4))
      have q18 := fun (q6 : Probe) => have q16 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q6.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El (fixed ℝ)) (q10 : Plot q9) => have q11 := (Plot.app (@legal_cut G κ C q7) (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q7) :); have q12 := (Plot.app q11 (@legal_auto _ _ _ (@instAllLegal G κ C V) X q7) :); have q13 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ₁ D) W q7 :); have q14 := (Plot.app (Plot.app
        (@legal_cut G κ₁ D q7) q13) (@legal_auto _ _ _ (@instAllLegal G κ₁ D W) Y q7) :); (Plot.app (Plot.app (l q7) (Plot.app q12 q10)) (Plot.app q14 q10) :) :);
        (@plot_fun q6 (fun i => NSA.Obj.El (fixed ℝ)) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn (fixed ℝ)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
           (fun i t => h (X.cut t) (Y.cut t)) q16 :)
      have q19 := @Piece.integral_add G (q3 - q4) (Piece.window a b ma mb (fun t => h (X.cut t) (Y.cut t)) q18)
      have q20 := Eq.trans (congr q5 (lineInt_layer _ _ _ ma mb q18)) (Eq.symm q19)
      have q29 := fun (q28 : Probe) => l q28
      have q31 := fun (q21 : NSA.Obj.El (fixed ℝ)) => have q22 := (Eq.trans (@Piece.sub_val G q3 q4 q21) (@congr _ _ _ _ _ _ (@congrArg _ _ _ _ _ (@Piece.stair_val G a ma _ q21)) (@Piece.stair_val G b mb _ q21)) :); have q23 := (@congrArg _
        (Scale.R G → Scale.R G) _ _ HAdd.hAdd q22 :); let q24 := (if a < q21 ∧ q21 ≤ b then h (X.cut q21) (Y.cut q21) else 0 :); let q25 := ((q3 - q4 + Piece.window a b ma mb (fun t => h (X.cut t) (Y.cut t)) q18).val q21 :); let q26 := (h
        (X.cut q21) (Y.cut q21) - h (cut 0 q21) (cut 0 q21) :); have q27 := (@congrArg _ Prop q25 _ (Eq q26) (congrFun' q23 q24) :); have q30 := (@id (Piece.Layer.Rule.Goal Eq q21
        ((crossDensity X Y h q29).val q21) q25 = (q26 = ((if q21 ≤ a then h ⊤ ⊤ else 0) - if q21 ≤ 0 then h ⊤ ⊤ else 0) - ((if q21 ≤ b then h ⊥ ⊥ else 0) - if q21 ≤ 0 then h ⊥ ⊥ else 0) + q24)) q27 :); (Eq.mpr q30 (q0 q21) :)
      exact Eq.mpr (id (congr q2 q20)) (Piece.Layer.both q31)); intro t)
  simp only [cut_zero]
  rcases le_or_gt t a with lo | lo
  · rw [hx.low lo,hy.low lo,if_pos lo,if_pos (lo.trans e),
      if_neg (mt And.left (not_lt.mpr lo))]
    split <;> ring
  rw [if_neg (not_le.mpr lo)]
  rcases le_or_gt t b with hi | hi
  · rw [if_pos hi, if_pos (And.intro lo hi)]; split <;> ring
  · rw [hx.high hi,hy.high hi, if_neg (not_le.mpr hi),
      if_neg (mt And.right (not_le.mpr hi))]
    split <;> ring

theorem Within.lift (hx : X.Within a b) (e : a ≤ b) (h : V.Sub → G.R)
    (ma : G.Mod a) (mb : G.Mod b)
    (l : Legal h) :
    X.lift h = G.res a * h ⊤ - G.res b * h ⊥ + lineInt a b (fun t => h (X.cut t)) ma mb :=
  hx.cross (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (l J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) hx e (fun x _ => h x) ma mb

theorem lift_comm (X : V.Flag) (Y : W.Flag) (h : V.Sub → W.Sub → G.R)
    (l : Legal h) :
    X.lift (fun x => Y.lift (fun y => h x y)) =
      Y.lift (fun y => X.lift (fun x => h x y)) := by
  obtain ⟨r,m,e,hx⟩ := X.exists_box
  have w : X.Within (-r) r := hx
  have z : -r ≤ r := by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                         let q4 := Tropic.Op.sub q3 (-r) r
                         have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -r) fun h => r) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => q4) }) 0 (-r) 11 rfl rfl
                         have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -r) fun h => r) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => q4) }) 1 r 11 rfl rfl
                         have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -r) fun h => r) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => q4) }) 2 (Tropic.Step.zero q3) 11 rfl rfl
                         have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.negRow q3 r)
                         have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 11 rfl rfl) r _ q6 _ _ q5 (@Tropic.Op.subRow q3 _ r))
                         have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                         have q11 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                         have q12 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q7 (Tropic.Step.of_zero _ _ true q11)
                         have q13 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Lin.ofGood _ _ true q4 false _ _ q6 e) 2
                         have q14 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q12 _ q13
                         have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) _ q14
                         have q19 := fun (q1 : ¬-r ≤ r) => have q17 := (fun (q16 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ r) q16) :);
                           (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -r) fun h => r) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => q4) }) true q4 true (Tropic.Pack.spot
                              (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                              (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) q15 0
                              (@Tropic.checked q3 _ _ 11 rfl rfl) q17 :)
                         exact Classical.byContradiction q19)
  rw [w.lift (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_lift J) (legal_auto W J)) (legal_auto Y J)) (plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (l J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
    (legal_ieval_const r J_1) (plot_id J_1)))) a_1)) z _ m.neg m, funext fun y => w.lift (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) a) (legal_auto y J)) z (fun x => h x y) m.neg m]
  unfold lineInt
  rw [Y.lift_add (lh := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (Scale.res G (-r)) J)) (Plot.app (Plot.app (l J) (legal_auto ⊤ J)) a))) (Plot.app
    (Plot.app (Scale.legal_mul J) (legal_auto (Scale.res G r) J)) (Plot.app (Plot.app (l J) (legal_auto ⊥ J)) a)))
    (lk := by exact fun I => plot_fun fun J r_1 x a => plot_reval (legal_auto (fixed ℝ) J) (legal_auto (Scale.line G (-r) r (Scale.Mod.neg m) m) J) (plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (l J_1) (Plot.app (Plot.app (Plot.app
    (legal_cut J_1) (legal_auto V J_1)) (legal_auto X J_1)) a_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) _ _, Y.lift_sub
    (lh := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (Scale.res G (-r)) J)) (Plot.app (Plot.app (l J) (legal_auto ⊤ J)) a))
    (lk := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (Scale.res G r) J)) (Plot.app (Plot.app (l J) (legal_auto ⊥ J)) a)) _ _, Y.lift_mul
    (lh := by exact fun I => Plot.app (l I) (legal_auto ⊤ I)) _ _, Y.lift_mul (lh := by exact fun I => Plot.app (l I) (legal_auto ⊥ I)) _ _,
    Y.lift_mix (lf := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (l J_1) (Plot.app (Plot.app (Plot.app (legal_cut J_1) (legal_auto V J_1)) (legal_auto X J_1)) (Plot.app (Plot.asLegal a J_1)
                           (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) a_1) _ (fun t y => h (X.cut t) y)]

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
