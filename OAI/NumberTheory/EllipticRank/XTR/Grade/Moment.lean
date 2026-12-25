-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Tick

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Stage
open Classical
variable {X Y : V.Flag} {s : Stage X Y}

theorem Eval.moment {A : V.Flag} {f : Fn} {a : V.Sub} {p : Pred}
    (h : s.Eval A f) (m : s.Mark a p) :
    s.Val (A.moment a) (fun x y => if p x y then f x y else 0) := by
  obtain ⟨u,e⟩ := h
  have l := Frame.Marks.legal m
  refine ⟨fun i => if s.run p i then u.res i else 0,by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (l J) ‹Plot x›) (Plot.app (Frame.Code.legal_res u J) ‹Plot x›) (legal_auto 0 J),?_,?_⟩
  · rw [u.moment m]
    congr 1; funext i; split <;> simp [*]
  · intro i; dsimp only [run] at *; rw [← e]
    split
    · exact ⟨u.mod i,rfl⟩
    · exact ⟨G.mod_zero,Scale.res_zero.symm⟩

end Stage
namespace Flag

def wiggle (X : V.Flag) (A) := (X ⊔ 0).moment A - (X ⊓ 0).moment A

theorem legal_wiggle : Legal (@wiggle G κ C) := by unfold wiggle; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Scale.legal_sub J_2) (Plot.app (Plot.app (Plot.app
                                                     (legal_moment J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app
                                                     (legal_sup J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                                                     (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (legal_zero J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                     (legal_ieval_const r_1 J_2) (plot_id J_2))))))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (legal_moment J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
  (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (legal_inf J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
  (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (legal_zero J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
  (plot_id J_2))))))) ‹Plot x_2›)

variable (X Z : V.Flag)

theorem wiggle_range (a b : ℝˢ) :
    X.wiggle (Z.cut a) - X.wiggle (Z.cut b) ≤ X.d₁ 0 := by
  unfold wiggle
  (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (a ≤ y) (Classical.propDecidable (a ≤ y)) (max x 0) 0) (@ite (NSA.Obj.El (fixed ℝ)) (a ≤ y) (Classical.propDecidable (a ≤ y))
     (min x 0) 0)) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (b ≤ y) (Classical.propDecidable (b ≤ y)) (max x 0) 0) (@ite (NSA.Obj.El (fixed ℝ)) (b ≤ y)
     (Classical.propDecidable (b ≤ y)) (min x 0) 0))) (|x - 0|) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stage.Eval.sup (@Stage.Eval.x G κ C V X Z (stageOf X Z)) (@Stage.Eval.zero G κ C V X Z (stageOf X Z))
      have q2 := Stage.Eval.cut (@Stage.Eval.y G κ C V X Z (stageOf X Z)) a
      have q3 := Stage.Eval.inf (@Stage.Eval.x G κ C V X Z (stageOf X Z)) (@Stage.Eval.zero G κ C V X Z (stageOf X Z))
      have q4 := Stage.Val.sub (Stage.Eval.moment q1 q2) (Stage.Eval.moment q3 q2)
      have q5 := Stage.Val.sub q4 (@Stage.Val.sub G κ C V X Z _ _ _ _ _ (@Stage.Eval.moment G κ C V X Z _ _ _ _ _ q1 (@Stage.Eval.cut G κ C V X Z _ Z _ (@Stage.Eval.y G κ C V X Z (stageOf X Z)) b))
        (@Stage.Eval.moment G κ C V X Z _ _ _ _ _ q3 (@Stage.Eval.cut G κ C V X Z _ Z _ (@Stage.Eval.y G κ C V X Z (stageOf X Z)) b)))
      have q6 := Stage.Eval.d₁ (@Stage.Eval.x G κ C V X Z (stageOf X Z)) (@Stage.Eval.zero G κ C V X Z (stageOf X Z))
      exact Stage.finish _ (Stage.le q5 q6) q0))
  intros
  split_ifs <;> (first
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 _ _ _ _ _
                    let q2 := max qi1 0 - min qi1 0 - (max qi1 0 - min qi1 0)
                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                    let q5 := Tropic.Op.sub q4 q2 |qi1 - 0|
                    have q6 := Tropic.spot_intro q4 ({ base := 27, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => max qi1 0 - min qi1 0) (Tropic.fork q4 2 (fun h => Tropic.Op.neg q4 (qi1 - 0)) fun h =>
                                                         qi1 - 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 6 (fun h => |qi1 - 0|) (Tropic.fork q4 7
                      (fun h => Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) fun h => q5))) }) 0 q2 27 rfl rfl
                    have q7 := Tropic.spot_intro q4 ({ base := 27, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => max qi1 0 - min qi1 0) (Tropic.fork q4 2 (fun h => Tropic.Op.neg q4 (qi1 - 0)) fun h =>
                                                         qi1 - 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 6 (fun h => |qi1 - 0|) (Tropic.fork q4 7
                      (fun h => Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) fun h => q5))) }) 1 (max qi1 0 - min qi1 0) 27 rfl rfl
                    have q8 := Tropic.Op.subRow q4 (max qi1 0 - min qi1 0) (max qi1 0 - min qi1 0)
                    have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q7 q8)
                    have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q9 2) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 27 rfl rfl) _ _
                      (@Tropic.spot_intro q4 _ 4 _ 27 rfl rfl) (@Tropic.Op.negRow q4 _))
                    have q11 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q5 _ (@Tropic.spot_intro q4 _ 8 q5 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 27 rfl rfl) q2 _ q6 (@Tropic.Op.subRow q4 q2 _))) 2
                    have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 27 rfl rfl)
                      (@Tropic.Op.subRow q4 _ _))) _ q11
                    have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 27 rfl rfl)
                      (@Tropic.Op.subRow q4 _ _))) _ q12
                    have q14 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q13)
                    have q15 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                    have q16 := Tropic.spot_intro q4 ({ base := 27, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => max qi1 0 - min qi1 0) (Tropic.fork q4 2 (fun h => Tropic.Op.neg q4 (qi1 - 0)) fun h =>
                                                          qi1 - 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 6 (fun h => |qi1 - 0|) (Tropic.fork q4 7
                      (fun h => Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) fun h => q5))) }) 4 (Tropic.Step.zero q4) 27 rfl rfl
                    have q17 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q16 (Tropic.Step.of_zero _ _ false q15)
                    have q18 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.spot (Nat.pow 27 4)) q17
                    have q19 := Tropic.spot_intro q4 ({ base := 27, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => max qi1 0 - min qi1 0) (Tropic.fork q4 2 (fun h => Tropic.Op.neg q4 (qi1 - 0)) fun h =>
                                                          qi1 - 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 6 (fun h => |qi1 - 0|) (Tropic.fork q4 7
                      (fun h => Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) fun h => q5))) }) 5 (Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) 27 rfl rfl
                    have q20 := Tropic.Op.maxX q4 (qi1 - 0) (Tropic.Op.neg q4 (qi1 - 0))
                    have q21 := Tropic.spot_intro q4 ({ base := 27, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => max qi1 0 - min qi1 0) (Tropic.fork q4 2 (fun h => Tropic.Op.neg q4 (qi1 - 0)) fun h =>
                                                          qi1 - 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 6 (fun h => |qi1 - 0|) (Tropic.fork q4 7
                      (fun h => Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) fun h => q5))) }) 7 (Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) 27 rfl rfl
                    have q22 := Tropic.Op.maxY q4 (qi1 - 0) (Tropic.Op.neg q4 (qi1 - 0))
                    have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Lin.ofGood _ _ true q5 false _ _ q19 q20) (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Lin.ofGood _ _ true q5 false _ _ q21 q22)
                    have q27 := fun (q1 : ¬q2 ≤ |qi1 - 0|) => have q25 := (fun (q24 : Tropic.Good q4 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 _) q24) :);
                      (Tropic.Lin.finish q4 ({ base := 27, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => max qi1 0 - min qi1 0) (Tropic.fork q4 2 (fun h => Tropic.Op.neg q4 (qi1 - 0)) fun h => qi1 - 0))
                                                 (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 6 (fun h => |qi1 - 0|) (Tropic.fork q4 7 (fun h =>
                         Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) fun h => q5))) }) true q5 true (Tropic.Pack.spot (Nat.pow 27 8)) (@Tropic.spot_intro _ _ 8 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 27 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus
                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) 2)))) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q23) 1 (@Tropic.checked q4 _ _ 27 rfl rfl) q25 :)
                    exact Classical.byContradiction q27)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 _ _ _ _ _
                    let q2 := max qi1 0 - min qi1 0 - (0 - 0)
                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                    let q5 := Tropic.Op.sub q4 (max qi1 0) qi1
                    let q6 := Tropic.Step.zero q4
                    let q7 := Tropic.Op.sub q4 qi1 (min qi1 0)
                    let q8 := Tropic.Op.sub q4 q2 |qi1 - 0|
                    let q9 := Tropic.Op.sub q4 q6 (min qi1 0)
                    let q10 : (Tropic.Basis q4) := { base := 35, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => qi1) (Tropic.fork q4 2 (fun h => max qi1 0) fun h => Tropic.Op.sub q4
                                                       (max qi1 0) q6)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q6) fun h => q7) (Tropic.fork q4 6 (fun h => min qi1 0) fun h => max qi1 0 - min qi1 0))) (Tropic.fork q4 11
                      (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => 0 - 0) fun h => q2) (Tropic.fork q4 10 (fun h => qi1 - 0) fun h => Tropic.Op.neg q4 (qi1 - 0))) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h =>
                      Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) fun h => |qi1 - 0|) (Tropic.fork q4 14 (fun h => q8) (Tropic.fork q4 15 (fun h => q9) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0))))) }
                    have q11 := Tropic.spot_intro q4 q10 2 (max qi1 0) 35 rfl rfl
                    have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 0 q5 35 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 qi1 35 rfl rfl) _ _ q11 (Tropic.Op.subRow q4 (max qi1 0) qi1)
                    have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q10 3 _ 35 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q6 35 rfl rfl) _ _ q11 (Tropic.Op.subRow q4 (max qi1 0) q6)
                    have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                    have q15 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6)
                    have q16 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q10 4 q6 35 rfl rfl) q15
                    have q17 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q14) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) q16
                    have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6)
                    have q20 := Tropic.Lin.ofGood _ _ _ qi1 _ _ _ (Tropic.spot_intro q4 q10 4 q6 35 rfl rfl) q19
                    have q21 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q10 _ qi1 _ (@Tropic.Lin.rzPlus q4 q10 _ q12 _ (@Tropic.Lin.rzNeg q4 q10 _ q13))) (Tropic.Pack.spot (Nat.pow 35 4)) q20
                    have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 8 (0 - 0) 35 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q6 35 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q6 35 rfl rfl) (Tropic.Op.subRow q4 q6 q6)
                    have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 7 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 6 _ 35 rfl rfl) _ _ q11
                      (@Tropic.Op.subRow q4 _ _))) _ q23
                    have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q10 _ q13 _ (@Tropic.Lin.radd q4 q10 q9 _ (@Tropic.spot_intro q4 q10 15 q9 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 6 _ 35 rfl rfl) q6 _
                      (Tropic.spot_intro q4 q10 4 q6 35 rfl rfl) (@Tropic.Op.subRow q4 q6 _))) _ q24
                    have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q2 _ (@Tropic.spot_intro q4 q10 9 q2 35 rfl rfl) _ _ (Tropic.spot_intro q4 q10 8 (0 - 0) 35 rfl rfl) _ _
                      (@Tropic.spot_intro q4 q10 7 _ 35 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 10 _ 35 rfl rfl) q6 _
                      (Tropic.spot_intro q4 q10 4 q6 35 rfl rfl) qi1 _ (Tropic.spot_intro q4 q10 1 qi1 35 rfl rfl) (@Tropic.Op.subRow q4 qi1 q6)))
                    have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 12 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 11 _ 35 rfl rfl) _ _
                      (@Tropic.spot_intro q4 q10 13 _ 35 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q8 _ (@Tropic.spot_intro q4 q10 14 q8 35 rfl rfl) _ _
                      (@Tropic.spot_intro q4 q10 13 _ 35 rfl rfl) q2 _ (@Tropic.spot_intro q4 q10 9 q2 35 rfl rfl) (@Tropic.Op.subRow q4 q2 _)))
                    have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 11 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 10 _ 35 rfl rfl) q6 _ (Tropic.spot_intro q4 q10 4 q6 35 rfl rfl)
                      (@Tropic.Op.negRow q4 _)) _ q27
                    have q29 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28)
                    have q30 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 4)) q20 2
                    have q31 := Tropic.spot_intro q4 q10 3 (Tropic.Op.sub q4 (max qi1 0) q6) 35 rfl rfl
                    let q36 := Tropic.Step.two q4
                    have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q10 _ q13 _ (@Tropic.Lin.radd q4 q10 q7 _ (@Tropic.spot_intro q4 q10 5 q7 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 6 _ 35 rfl rfl) qi1 _
                      (Tropic.spot_intro q4 q10 1 qi1 35 rfl rfl) (@Tropic.Op.subRow q4 qi1 _))) _ q24
                    have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28)
                    have q39 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q10 4 q6 35 rfl rfl) q19
                    have q40 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q38) (Tropic.Pack.spot (Nat.pow 35 4)) q39
                    have q42 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q10 12 _ 35 rfl rfl) (@Tropic.Op.maxY q4 _ _)
                    have q59 := Tropic.Lin.ofGood _ _ true qi1 false _ _ (@Tropic.spot_intro q4 q10 12 _ 35 rfl rfl) (@Tropic.Op.maxY q4 _ _)
                    have q66 := Tropic.Lin.ofGood _ _ true qi1 false _ _ q31 (Tropic.Op.maxY q4 qi1 q6)
                    have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q10 _ q12 _ (@Tropic.Lin.radd q4 q10 q9 _ (Tropic.spot_intro q4 q10 15 q9 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 6 _ 35 rfl rfl) q6 _
                      (Tropic.spot_intro q4 q10 4 q6 35 rfl rfl) (@Tropic.Op.subRow q4 q6 _))) _ q24
                    have q73 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 10 (qi1 - 0) 35 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q6 35 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 qi1 35 rfl rfl) (Tropic.Op.subRow q4 qi1 q6)
                    have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q2 _ (@Tropic.spot_intro q4 q10 9 q2 35 rfl rfl) _ _ (Tropic.spot_intro q4 q10 8 (0 - 0) 35 rfl rfl) _ _
                      (@Tropic.spot_intro q4 q10 7 _ 35 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q73
                    have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 16 _ 35 rfl rfl) _ _ (Tropic.spot_intro q4 q10 10 (qi1 - 0) 35 rfl rfl) _ _
                      (@Tropic.spot_intro q4 q10 13 _ 35 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q8 _ (Tropic.spot_intro q4 q10 14 q8 35 rfl rfl) _ _
                      (@Tropic.spot_intro q4 q10 13 _ 35 rfl rfl) q2 _ (@Tropic.spot_intro q4 q10 9 q2 35 rfl rfl) (@Tropic.Op.subRow q4 q2 _)))
                    have q76 := Tropic.Lin.rzPlus _ _ _ q72 _ (Tropic.Lin.rzPlus _ _ _ q74 _ q75)
                    have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q10 _ q12 _ (@Tropic.Lin.radd q4 q10 q7 _ (Tropic.spot_intro q4 q10 5 q7 35 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 6 _ 35 rfl rfl) qi1 _
                      (Tropic.spot_intro q4 q10 1 qi1 35 rfl rfl) (@Tropic.Op.subRow q4 qi1 _))) _ q24
                    have q81 := Tropic.Lin.rzPlus _ _ _ q80 _ (Tropic.Lin.rzPlus _ _ _ q74 _ q75)
                    have q82 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q10 4 q6 35 rfl rfl) q15
                    have q93 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q10 16 _ 35 rfl rfl) (@Tropic.Op.maxX q4 _ _)
                    have q122 := fun (q1 : ¬q2 ≤ |qi1 - 0|) => have q46 := (fun (q45 : Tropic.Good q4 true true q8) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 _) q45) :); have q51 := (fun (q49 : Tropic.Good q4 false false q8) =>
                      have q50 := (@Iff.mpr _ (Tropic.Good q4 true true q8) (Tropic.Op.leSub q4 q2 (|qi1 - 0|)) (Tropic.Step.of_zero _ _ true q49) :); (q1 q50 :) :); have q57 := (fun (q55 : ¬Tropic.Good q4 true false q8) => q1 (@Iff.mpr _ _
                      (Tropic.Op.leSub q4 q2 (|qi1 - 0|)) (@Tropic.Step.sign_cover q4 q8 q55)) :); have q58 := (Tropic.Lin.ofGood _ _ _ qi1 _ _ _ (Tropic.spot_intro q4 q10 14 q8 35 rfl rfl) (Classical.byContradiction q57) :);
                      have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q59 (Tropic.Pack.spot (Nat.pow 35 14)) q58 :); have q69 := (fun (q18 : ¬Tropic.Good q4 true false qi1) => have q63 := (fun
                      (q22 : ¬Tropic.Good q4 false false q5) => have q32 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 (max qi1 0) q6) true (Tropic.Op.maxComp q4 qi1 q6 q22) :); have q33 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Lin.ofGood _ _ _ qi1 _ _ _ q31 q32) :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qi1 _ q29) _ q33 :); have q48 := (fun
                      (q35 : ¬Tropic.Cmp q4 q36 q8 q7) => have q41 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q10 5 q7 35 rfl rfl) q35 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 35 5))) q41 (Tropic.Pack.spot (Nat.pow 35 12)) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (@Tropic.Lin.ofGood q4 q10 _ q8 _ _ _ q31 q32) _ q43 :);
                      (Tropic.Lin.finish q4 q10 true q8 true (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.spot_intro q4 q10 14 q8 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
                      (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))))
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))))))) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 35 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q44) 0 (@Tropic.checked q4 q10 _ 35 rfl rfl) q46 :) :);
                      have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51 :); have q53 := (Tropic.Step.of_zero _ q9 true (Tropic.Op.minComp q4 qi1 q6 q52) :); have q54 := (Tropic.Lin.ofGood _ _ _ qi1 _ _ _
                      (Tropic.spot_intro q4 q10 15 q9 35 rfl rfl) q53 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q54 _ q60 :); (Tropic.Lin.finish q4 q10 true qi1 false (Tropic.Pack.spot
                      (Nat.pow 35 1)) (Tropic.spot_intro q4 q10 1 qi1 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 6)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot
                      (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 4)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 14))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q61) 0
                      (@Tropic.checked q4 q10 _ 35 rfl rfl) q18 :) :); have q64 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q63) :); have q65 := (Tropic.Lin.ofGood _ _ _ qi1 _ _ _
                      (Tropic.spot_intro q4 q10 0 q5 35 rfl rfl) q64 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q65 (Tropic.Pack.spot (Nat.pow 35 3)) q66 :);
                      (Tropic.Lin.finish q4 q10 true qi1 false (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q4 q10 1 qi1 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
                      (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot
                      (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q67) 0 (@Tropic.checked q4 q10 _ 35 rfl rfl) q18 :) :); have q70 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q10 1 qi1 35 rfl rfl)
                      (Classical.byContradiction q69) :); have q85 := (fun (q83 : Tropic.Promo q4 false q8 qi1) => Tropic.Step.promo_sign _ _ _ _ q83 (Classical.byContradiction q69) :); have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                      (Tropic.spot_intro q4 q10 1 qi1 35 rfl rfl) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) q82 (Tropic.Pack.spot (Nat.pow 35 1)) q86 :);
                      have q88 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q81) _ q87 :); have q103 := (fun (q71 : Tropic.Good q4 false false q5) => have q77 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
                      (Tropic.spot_intro q4 q10 0 q5 35 rfl rfl) (Tropic.Step.of_zero _ _ true q71) :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q76) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 35 0))) q77 :); have q90 := (fun (q89 : Tropic.Cmp q4 q36 q8 q5) => Tropic.Step.cmp_link _ _ _ _ q89 q51 q71 :); have q91 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                      (Tropic.spot_intro q4 q10 0 q5 35 rfl rfl) q90 :); have q97 := (fun (q79 : ¬Tropic.Cmp q4 q36 q8 q7) => have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q10 5 q7 35 rfl rfl) q79 :);
                      have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) q92 (Tropic.Pack.spot (Nat.pow 35 16)) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 35 0))) q91 _ q94 :); (Tropic.Lin.finish q4 q10 true q8 true (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.spot_intro q4 q10 14 q8 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot
                      (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot
                      (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))))
                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))
                      (Tropic.Pack.spot (Nat.pow 35 16))))) (Tropic.Lin.plus _ _ _ _ _ q88 _ q95) 0 (@Tropic.checked q4 q10 _ 35 rfl rfl) q46 :) :); have q98 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97) q51 :);
                      have q99 := (Tropic.Step.of_zero _ q9 true (Tropic.Op.minComp q4 qi1 q6 q98) :); have q100 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q10 15 q9 35 rfl rfl) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q100 (Tropic.Pack.spot (Nat.pow 35 16)) q93 :); (Tropic.Lin.finish q4 q10 true q8 true (Tropic.Pack.spot (Nat.pow 35 14))
                      (Tropic.spot_intro q4 q10 14 q8 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
                      (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot
                      (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))
                      (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q101) 0 (@Tropic.checked q4 q10 _ 35 rfl rfl) q46 :) :); have q104 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 (max qi1 0) q6) true
                      (Tropic.Op.maxComp q4 qi1 q6 q103) :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 1)) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q31 q104) :);
                      have q112 := (fun (q107 : ¬Tropic.Cmp q4 q36 q8 q7) => have q108 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q10 5 q7 35 rfl rfl) q107 :); have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 35 5))) q108 (Tropic.Pack.spot (Nat.pow 35 12)) q42 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))
                      (@Tropic.Lin.ofGood q4 q10 _ q8 _ _ _ q31 q104) _ q109 :); (Tropic.Lin.finish q4 q10 true q8 true (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.spot_intro q4 q10 14 q8 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8))
                      (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9))
                      (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 4)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))))
                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))))))) (Tropic.Pack.spot (Nat.pow 35 4)))
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.spot (Nat.pow 35 12)))))
                      (Tropic.Lin.plus _ _ _ _ _ q40 _ q110) 0 (@Tropic.checked q4 q10 _ 35 rfl rfl) q46 :) :); have q113 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q112) q51 :); have q114 := (Tropic.Step.of_zero _ q9 true
                      (Tropic.Op.minComp q4 qi1 q6 q113) :); have q115 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q10 15 q9 35 rfl rfl) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 35 15))) q115 (Tropic.Pack.spot (Nat.pow 35 16)) q93 :); have q120 := (fun (q106 : Tropic.Good q4 true true q5) => have q117 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
                      (Tropic.spot_intro q4 q10 0 q5 35 rfl rfl) q106 :); have q118 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q76) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q117 :);
                      (Tropic.Lin.finish q4 q10 true q8 true (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.spot_intro q4 q10 14 q8 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
                      (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.swap (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Lin.plus _ _ _ _ _ q118 _ q116) 0 (@Tropic.checked q4 q10 _ 35 rfl rfl) q46 :) :);
                      (Tropic.Lin.finish q4 q10 true q5 true (Tropic.Pack.spot (Nat.pow 35 0)) (@Tropic.spot_intro _ _ 0 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
                         (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q105) 0 (@Tropic.checked q4 q10 _ 35 rfl rfl) q120 :)
                    exact Classical.byContradiction q122)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 _ _ _ _ _
                    let q2 := 0 - 0 - (max qi1 0 - min qi1 0)
                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                    have q5 := Tropic.Op.subRow q4 (Tropic.Step.zero q4) (Tropic.Step.zero q4)
                    let q6 := Tropic.Op.sub q4 q2 |qi1 - 0|
                    have q7 := Tropic.spot_intro q4 ({ base := 29, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 0 - 0) (Tropic.fork q4 1 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 (max qi1 0)
                                                         (Tropic.Step.zero q4))) (Tropic.fork q4 3 (fun h => max qi1 0) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 qi1 (min qi1 0)) fun h => min qi1 0))) (Tropic.fork q4 8 (Tropic.fork q4 6
                      (fun h => qi1) (Tropic.fork q4 7 (fun h => max qi1 0 - min qi1 0) fun h => q2)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => qi1 - 0) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 11 (fun h =>
                      |qi1 - 0|) fun h => q6))) }) 0 (0 - 0) 29 rfl rfl
                    have q8 := Tropic.spot_intro q4 ({ base := 29, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 0 - 0) (Tropic.fork q4 1 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 (max qi1 0)
                                                         (Tropic.Step.zero q4))) (Tropic.fork q4 3 (fun h => max qi1 0) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 qi1 (min qi1 0)) fun h => min qi1 0))) (Tropic.fork q4 8 (Tropic.fork q4 6
                      (fun h => qi1) (Tropic.fork q4 7 (fun h => max qi1 0 - min qi1 0) fun h => q2)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => qi1 - 0) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 11 (fun h =>
                      |qi1 - 0|) fun h => q6))) }) 1 (Tropic.Step.zero q4) 29 rfl rfl
                    have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q8 q5)
                    have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 29 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro q4 _ 3 _ 29 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                    have q11 := Tropic.spot_intro q4 ({ base := 29, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 0 - 0) (Tropic.fork q4 1 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 (max qi1 0)
                                                          (Tropic.Step.zero q4))) (Tropic.fork q4 3 (fun h => max qi1 0) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 qi1 (min qi1 0)) fun h => min qi1 0))) (Tropic.fork q4 8 (Tropic.fork q4 6
                      (fun h => qi1) (Tropic.fork q4 7 (fun h => max qi1 0 - min qi1 0) fun h => q2)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => qi1 - 0) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 11 (fun h =>
                      |qi1 - 0|) fun h => q6))) }) 4 (Tropic.Op.sub q4 qi1 (min qi1 0)) 29 rfl rfl
                    have q12 := Tropic.spot_intro q4 ({ base := 29, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 0 - 0) (Tropic.fork q4 1 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 (max qi1 0)
                                                          (Tropic.Step.zero q4))) (Tropic.fork q4 3 (fun h => max qi1 0) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 qi1 (min qi1 0)) fun h => min qi1 0))) (Tropic.fork q4 8 (Tropic.fork q4 6
                      (fun h => qi1) (Tropic.fork q4 7 (fun h => max qi1 0 - min qi1 0) fun h => q2)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => qi1 - 0) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 11 (fun h =>
                      |qi1 - 0|) fun h => q6))) }) 5 (min qi1 0) 29 rfl rfl
                    have q13 := Tropic.spot_intro q4 ({ base := 29, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 0 - 0) (Tropic.fork q4 1 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 (max qi1 0)
                                                          (Tropic.Step.zero q4))) (Tropic.fork q4 3 (fun h => max qi1 0) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 qi1 (min qi1 0)) fun h => min qi1 0))) (Tropic.fork q4 8 (Tropic.fork q4 6
                      (fun h => qi1) (Tropic.fork q4 7 (fun h => max qi1 0 - min qi1 0) fun h => q2)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => qi1 - 0) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 11 (fun h =>
                      |qi1 - 0|) fun h => q6))) }) 6 qi1 29 rfl rfl
                    have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q4 qi1 (min qi1 0))
                    have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 7 _ 29 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q4 _ 3 _ 29 rfl rfl) (Tropic.Op.subRow q4 (max qi1 0) (min qi1 0))
                    have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                    have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10) _ q16
                    have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q2 _ (@Tropic.spot_intro q4 _ 8 q2 29 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 7 _ 29 rfl rfl) _ _ q7 (@Tropic.Op.subRow q4 _ _))) _
                      (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 9 _ 29 rfl rfl) _ _ q8 qi1 _ q13 (@Tropic.Op.subRow q4 qi1 _))
                    have q19 := Tropic.spot_intro q4 ({ base := 29, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 0 - 0) (Tropic.fork q4 1 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 (max qi1 0)
                                                          (Tropic.Step.zero q4))) (Tropic.fork q4 3 (fun h => max qi1 0) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 qi1 (min qi1 0)) fun h => min qi1 0))) (Tropic.fork q4 8 (Tropic.fork q4 6
                      (fun h => qi1) (Tropic.fork q4 7 (fun h => max qi1 0 - min qi1 0) fun h => q2)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => qi1 - 0) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 11 (fun h =>
                      |qi1 - 0|) fun h => q6))) }) 10 (Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) 29 rfl rfl
                    have q20 := Tropic.spot_intro q4 ({ base := 29, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 0 - 0) (Tropic.fork q4 1 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 (max qi1 0)
                                                          (Tropic.Step.zero q4))) (Tropic.fork q4 3 (fun h => max qi1 0) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 qi1 (min qi1 0)) fun h => min qi1 0))) (Tropic.fork q4 8 (Tropic.fork q4 6
                      (fun h => qi1) (Tropic.fork q4 7 (fun h => max qi1 0 - min qi1 0) fun h => q2)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => qi1 - 0) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 11 (fun h =>
                      |qi1 - 0|) fun h => q6))) }) 9 (qi1 - 0) 29 rfl rfl
                    have q21 := Tropic.spot_intro q4 ({ base := 29, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 0 - 0) (Tropic.fork q4 1 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 (max qi1 0)
                                                          (Tropic.Step.zero q4))) (Tropic.fork q4 3 (fun h => max qi1 0) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 qi1 (min qi1 0)) fun h => min qi1 0))) (Tropic.fork q4 8 (Tropic.fork q4 6
                      (fun h => qi1) (Tropic.fork q4 7 (fun h => max qi1 0 - min qi1 0) fun h => q2)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => qi1 - 0) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 11 (fun h =>
                      |qi1 - 0|) fun h => q6))) }) 11 (|qi1 - 0|) 29 rfl rfl
                    have q22 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 (Tropic.Op.subRow q4 (|qi1 - 0|) (qi1 - 0))
                    have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 12 q6 29 rfl rfl) _ _ q21 q2 _ (@Tropic.spot_intro q4 _ 8 q2 29 rfl rfl) (@Tropic.Op.subRow q4 q2 _))
                    have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q23
                    have q25 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q24)
                    have q26 := Tropic.spot_intro q4 ({ base := 29, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 0 - 0) (Tropic.fork q4 1 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 (max qi1 0)
                                                          (Tropic.Step.zero q4))) (Tropic.fork q4 3 (fun h => max qi1 0) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 qi1 (min qi1 0)) fun h => min qi1 0))) (Tropic.fork q4 8 (Tropic.fork q4 6
                      (fun h => qi1) (Tropic.fork q4 7 (fun h => max qi1 0 - min qi1 0) fun h => q2)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => qi1 - 0) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 11 (fun h =>
                      |qi1 - 0|) fun h => q6))) }) 2 (Tropic.Op.sub q4 (max qi1 0) (Tropic.Step.zero q4)) 29 rfl rfl
                    have q27 := Tropic.Lin.ofGood _ _ true q6 false _ _ q26 (Tropic.Op.maxY q4 qi1 (Tropic.Step.zero q4))
                    have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q25) (Tropic.Pack.spot (Nat.pow 29 2)) q27
                    have q29 := Tropic.Lin.ofGood _ _ true q6 false _ _ q11 (Tropic.Op.minX q4 qi1 (Tropic.Step.zero q4))
                    have q30 := Tropic.Lin.ofGood _ _ true q6 false _ _ q19 (@Tropic.Op.maxX q4 _ _)
                    have q31 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 4)) q29 (Tropic.Pack.spot (Nat.pow 29 10)) q30
                    have q35 := fun (q1 : ¬q2 ≤ |qi1 - 0|) => have q33 := (fun (q32 : Tropic.Good q4 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 _) q32) :);
                      (Tropic.Lin.finish q4 ({ base := 29, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 0 - 0) (Tropic.fork q4 1 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 (max qi1 0)
                                                 (Tropic.Step.zero q4))) (Tropic.fork q4 3 (fun h => max qi1 0) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 qi1 (min qi1 0)) fun h => min qi1 0))) (Tropic.fork q4 8 (Tropic.fork q4 6
                         (fun h => qi1) (Tropic.fork q4 7 (fun h => max qi1 0 - min qi1 0) fun h => q2)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => qi1 - 0) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 11 (fun h =>
                         |qi1 - 0|) fun h => q6))) }) true q6 true (Tropic.Pack.spot (Nat.pow 29 12)) (@Tropic.spot_intro _ _ 12 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot
                         (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot
                         (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 29 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))))))
                         (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0 (@Tropic.checked q4 _ _ 29 rfl rfl) q33 :)
                    exact Classical.byContradiction q35)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 _ _ _ _ _
                    let q2 : (NSA.Obj.El (fixed ℝ)) := 0 - 0 - (0 - 0)
                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                    let q5 := Tropic.Op.sub q4 q2 |qi1 - 0|
                    have q6 := Tropic.spot_intro q4 ({ base := 27, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => 0 - 0) (Tropic.fork q4 2 (fun h => Tropic.Op.neg q4 (qi1 - 0)) fun h => qi1 - 0))
                                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 6 (fun h => |qi1 - 0|) (Tropic.fork q4 7 (fun h =>
                      Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) fun h => q5))) }) 0 q2 27 rfl rfl
                    have q7 := Tropic.spot_intro q4 ({ base := 27, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => 0 - 0) (Tropic.fork q4 2 (fun h => Tropic.Op.neg q4 (qi1 - 0)) fun h => qi1 - 0))
                                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 6 (fun h => |qi1 - 0|) (Tropic.fork q4 7 (fun h =>
                      Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) fun h => q5))) }) 1 (0 - 0) 27 rfl rfl
                    have q8 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q7 (Tropic.Op.subRow q4 (0 - 0) (0 - 0))
                    have q9 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) 2
                    have q10 := Tropic.Lin.rzPlus _ _ _ q9 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 27 rfl rfl)
                      (@Tropic.Op.negRow q4 _))
                    have q11 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q5 _ (@Tropic.spot_intro q4 _ 8 q5 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 27 rfl rfl) q2 _ q6 (@Tropic.Op.subRow q4 q2 _))) 2
                    have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 27 rfl rfl)
                      (@Tropic.Op.subRow q4 _ _))) _ q11
                    have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 27 rfl rfl)
                      (@Tropic.Op.subRow q4 _ _))) _ q12
                    have q14 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q13)
                    have q15 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                    have q16 := Tropic.spot_intro q4 ({ base := 27, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => 0 - 0) (Tropic.fork q4 2 (fun h => Tropic.Op.neg q4 (qi1 - 0)) fun h => qi1 - 0))
                                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 6 (fun h => |qi1 - 0|) (Tropic.fork q4 7 (fun h =>
                      Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) fun h => q5))) }) 4 (Tropic.Step.zero q4) 27 rfl rfl
                    have q17 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q16 (Tropic.Step.of_zero _ _ false q15)
                    have q18 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.spot (Nat.pow 27 4)) q17
                    have q19 := Tropic.spot_intro q4 ({ base := 27, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => 0 - 0) (Tropic.fork q4 2 (fun h => Tropic.Op.neg q4 (qi1 - 0)) fun h => qi1 - 0))
                                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 6 (fun h => |qi1 - 0|) (Tropic.fork q4 7 (fun h =>
                      Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) fun h => q5))) }) 5 (Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) 27 rfl rfl
                    have q20 := Tropic.Op.maxX q4 (qi1 - 0) (Tropic.Op.neg q4 (qi1 - 0))
                    have q21 := Tropic.spot_intro q4 ({ base := 27, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => 0 - 0) (Tropic.fork q4 2 (fun h => Tropic.Op.neg q4 (qi1 - 0)) fun h => qi1 - 0))
                                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 6 (fun h => |qi1 - 0|) (Tropic.fork q4 7 (fun h =>
                      Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) fun h => q5))) }) 7 (Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) 27 rfl rfl
                    have q22 := Tropic.Op.maxY q4 (qi1 - 0) (Tropic.Op.neg q4 (qi1 - 0))
                    have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Lin.ofGood _ _ true q5 false _ _ q19 q20) (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Lin.ofGood _ _ true q5 false _ _ q21 q22)
                    have q27 := fun (q1 : ¬q2 ≤ |qi1 - 0|) => have q25 := (fun (q24 : Tropic.Good q4 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 _) q24) :);
                      (Tropic.Lin.finish q4 ({ base := 27, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => 0 - 0) (Tropic.fork q4 2 (fun h => Tropic.Op.neg q4 (qi1 - 0)) fun h => qi1 - 0))
                                                 (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |qi1 - 0| (qi1 - 0)) (Tropic.fork q4 6 (fun h => |qi1 - 0|) (Tropic.fork q4 7 (fun h =>
                         Tropic.Op.sub q4 |qi1 - 0| (Tropic.Op.neg q4 (qi1 - 0))) fun h => q5))) }) true q5 true (Tropic.Pack.spot (Nat.pow 27 8)) (@Tropic.spot_intro _ _ 8 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 27 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus
                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) 2)))) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q23) 1 (@Tropic.checked q4 _ _ 27 rfl rfl) q25 :)
                    exact Classical.byContradiction q27))

theorem wiggle_cell {a t d : ℝˢ} (m : G.Mod a) (l : G.Mod t) (e : G.Mod d)
    (p : a ≤ t) (n : 0 ≤ d) :
    |G.res' d e * X.moment (Z.cut t) -
      (X.pair (Z.clamp a (t+d) m (l.add e)) - X.pair (Z.clamp a t m l))| ≤
      G.res' d e * X.wiggle (Z.cut t) - G.res' d e * X.wiggle (Z.cut (t+d)) := by
  unfold wiggle
  (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@abs (NSA.Obj.El (fixed ℝ)) _ _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ d (@ite (NSA.Obj.El (fixed ℝ)) (t ≤ y) (Classical.propDecidable (t ≤ y)) x 0)) (x * min (max y a) (t + d) - x * min
     (max y a) t))) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ d (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (t ≤ y) (Classical.propDecidable (t ≤ y)) (max x 0) 0) (@ite (NSA.Obj.El (fixed ℝ)) (t ≤ y) (Classical.propDecidable (t ≤ y)) (min x 0) 0))) (@HMul.hMul (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ d (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (t + d ≤ y) (Classical.propDecidable (t + d ≤ y)) (max x 0) 0)
     (@ite (NSA.Obj.El (fixed ℝ)) (t + d ≤ y) (Classical.propDecidable (t + d ≤ y)) (min x 0) 0)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stage.Eval.cut (@Stage.Eval.y G κ C V X Z (stageOf X Z)) t
      have q2 := Stage.Eval.moment (@Stage.Eval.x G κ C V X Z (stageOf X Z)) q1
      have q3 := Stage.Eval.clamp (@Stage.Eval.y G κ C V X Z (stageOf X Z)) _ _ m (Scale.Mod.add l e)
      have q4 := Stage.Eval.pair (@Stage.Eval.x G κ C V X Z (stageOf X Z)) q3
      have q5 := Stage.Eval.clamp (@Stage.Eval.y G κ C V X Z (stageOf X Z)) _ _ m l
      have q6 := Stage.Eval.pair (@Stage.Eval.x G κ C V X Z (stageOf X Z)) q5
      have q7 := Stage.Val.sub (Stage.Val.mul_l q2 (Stage.scalar_rep _ e)) (Stage.Val.sub q4 q6)
      have q8 := Stage.Eval.sup (@Stage.Eval.x G κ C V X Z (stageOf X Z)) (@Stage.Eval.zero G κ C V X Z (stageOf X Z))
      have q9 := Stage.Eval.inf (@Stage.Eval.x G κ C V X Z (stageOf X Z)) (@Stage.Eval.zero G κ C V X Z (stageOf X Z))
      have q10 := Stage.Val.sub (Stage.Eval.moment q8 q1) (Stage.Eval.moment q9 q1)
      have q11 := Stage.Eval.cut (@Stage.Eval.y G κ C V X Z (stageOf X Z)) (t + d)
      have q12 := Stage.Val.sub (Stage.Eval.moment q8 q11) (Stage.Eval.moment q9 q11)
      have q13 := Stage.Val.sub (Stage.Val.mul_l q10 (Stage.scalar_rep _ e)) (Stage.Val.mul_l q12 (Stage.scalar_rep _ e))
      exact Stage.finish _ (Stage.goal_abs q7 q13) q0))
  intro x z _ _
  rw [← mul_sub,mul_comm x]
  split_ifs
  · rw [← sub_mul,abs_mul]; (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1
                             let q2 := max z a
                             let q3 := d - (min q2 (t + d) - min q2 t)
                             let q4 := |q3|
                             let q5 := q4 * |x|
                             let q6 := d * (max x 0 - min x 0)
                             let q7 := q6 - q6
                             have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                             let q10 := Tropic.Op.sub q9 q2 (min q2 (t + d))
                             let q11 := Tropic.Op.sub q9 q4 q3
                             let q12 := Tropic.Op.sub q9 q4 (Tropic.Op.neg q9 q3)
                             let q13 := Tropic.Op.sub q9 q5 q7
                             let q14 : (Tropic.Basis q9) := { base := 63, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q2 z) (Tropic.fork q9 1 (fun h => z) fun h => q2))
                                                                (Tropic.fork q9 3 (fun h => t) (Tropic.fork q9 4 (fun h => d) fun h => t + d))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => q10) (Tropic.fork q9 7 (fun h => min q2 (t + d))
                                                                fun h => Tropic.Op.sub q9 t (min q2 t))) (Tropic.fork q9 9 (fun h => min q2 t) (Tropic.fork q9 10 (fun h => min q2 (t + d) - min q2 t) fun h => q3)))) (Tropic.fork q9 17
                               (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => Tropic.Op.neg q9 q3) (Tropic.fork q9 13 (fun h => Tropic.Step.zero q9) fun h => q11)) (Tropic.fork q9 15 (fun h => q4) (Tropic.fork q9 16 (fun h => q12) fun h =>
                               Tropic.Op.sub q9 (t + d) z))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q7) (Tropic.fork q9 19 (fun h => q6) fun h => q13)) (Tropic.fork q9 21 (fun h => q5) (Tropic.fork q9 22 (fun h =>
                               Tropic.Op.sub q9 q2 (min q2 t)) fun h => Tropic.Op.sub q9 (t + d) (min q2 (t + d)))))) }
                             have q15 := Tropic.spot_intro q9 q14 0 (Tropic.Op.sub q9 q2 z) 63 rfl rfl
                             have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q9 q14 1 z 63 rfl rfl) _ _ (Tropic.spot_intro q9 q14 2 q2 63 rfl rfl) (Tropic.Op.subRow q9 q2 z)
                             have q17 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) 2
                             have q18 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 t _ (@Tropic.spot_intro q9 q14 3 t 63 rfl rfl) d _ (@Tropic.spot_intro q9 q14 4 d 63 rfl rfl) _ _
                               (@Tropic.spot_intro q9 q14 5 _ 63 rfl rfl) rfl)) 2
                             have q19 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 8 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 9 _ 63 rfl rfl) t _
                               (@Tropic.spot_intro q9 q14 3 t 63 rfl rfl) (@Tropic.Op.subRow q9 t _))) 2
                             have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzTimes q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 10 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 9 _ 63 rfl rfl) _ _
                               (@Tropic.spot_intro q9 q14 7 _ 63 rfl rfl) (@Tropic.Op.subRow q9 _ _)) 2)
                             have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q14 _ (@Tropic.Lin.radd q9 q14 q10 _ (@Tropic.spot_intro q9 q14 6 q10 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 7 _ 63 rfl rfl) q2 _
                               (Tropic.spot_intro q9 q14 2 q2 63 rfl rfl) (@Tropic.Op.subRow q9 q2 _)) 2) _ q20
                             have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18) _ q21
                             have q23 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q3 _ (@Tropic.spot_intro q9 q14 11 q3 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 10 _ 63 rfl rfl) d _
                               (@Tropic.spot_intro q9 q14 4 d 63 rfl rfl) (@Tropic.Op.subRow q9 d _))) 2
                             have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 12 _ 63 rfl rfl) q3 _ (@Tropic.spot_intro q9 q14 11 q3 63 rfl rfl) _ _
                               (@Tropic.spot_intro q9 q14 13 _ 63 rfl rfl) (@Tropic.Op.negRow q9 q3))
                             have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q14 14 q11 63 rfl rfl) _ _ (Tropic.spot_intro q9 q14 11 q3 63 rfl rfl) _ _ (Tropic.spot_intro q9 q14 15 q4 63 rfl rfl) (Tropic.Op.subRow q9 q4 q3)
                             have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q12 _ (@Tropic.spot_intro q9 q14 16 q12 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 12 _ 63 rfl rfl) q4 _
                               (Tropic.spot_intro q9 q14 15 q4 63 rfl rfl) (@Tropic.Op.subRow q9 q4 _))) _ (@Tropic.Lin.rzTimes q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 17 _ 63 rfl rfl) z _
                               (Tropic.spot_intro q9 q14 1 z 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 5 _ 63 rfl rfl) (@Tropic.Op.subRow q9 _ z)) 2)
                             have q27 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
                             have q28 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q27)
                             have q29 := Tropic.spot_intro q9 q14 13 (Tropic.Step.zero q9) 63 rfl rfl
                             have q30 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q9)
                             have q31 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q29 (Tropic.Step.of_zero _ _ false q30)
                             have q32 := Tropic.Lin.ofGood _ _ true q12 false _ _ q15 (Tropic.Op.maxX q9 z a)
                             have q33 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 0)) q32 2
                             have q34 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 13)) q31 _ q33
                             let q36 := Tropic.Step.two q9
                             have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ q25) _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q12 _ (@Tropic.spot_intro q9 q14 16 q12 63 rfl rfl) _ _
                               (@Tropic.spot_intro q9 q14 12 _ 63 rfl rfl) q4 _ (Tropic.spot_intro q9 q14 15 q4 63 rfl rfl) (@Tropic.Op.subRow q9 q4 _)))
                             have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 12 _ 63 rfl rfl) q3 _ (Tropic.spot_intro q9 q14 11 q3 63 rfl rfl) _ _ q29 (@Tropic.Op.negRow q9 q3)) _ q38
                             have q40 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q39) (Tropic.Pack.spot (Nat.pow 63 13)) (Tropic.Lin.ofGood _ _ false q4 false _ _ q29 rfl)
                             have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q14 18 q7 63 rfl rfl) _ _ (Tropic.spot_intro q9 q14 19 q6 63 rfl rfl) _ _ (Tropic.spot_intro q9 q14 19 q6 63 rfl rfl) (Tropic.Op.subRow q9 q6 q6)
                             have q45 := Tropic.Lin.rzPlus _ _ _ q44 _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q13 _ (Tropic.spot_intro q9 q14 20 q13 63 rfl rfl) q7 _ (Tropic.spot_intro q9 q14 18 q7 63 rfl rfl) q5 _
                               (@Tropic.spot_intro q9 q14 21 q5 63 rfl rfl) (@Tropic.Op.subRow q9 q5 q7)))
                             have q60 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 23 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 7 _ 63 rfl rfl) _ _
                               (@Tropic.spot_intro q9 q14 5 _ 63 rfl rfl) (@Tropic.Op.subRow q9 _ _))) 2
                             have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q14 _ (@Tropic.Lin.radd q9 q14 t _ (@Tropic.spot_intro q9 q14 3 t 63 rfl rfl) d _ (@Tropic.spot_intro q9 q14 4 d 63 rfl rfl) _ _
                               (@Tropic.spot_intro q9 q14 5 _ 63 rfl rfl) rfl) 2) _ q60
                             have q62 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 10 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 9 _ 63 rfl rfl) _ _
                               (@Tropic.spot_intro q9 q14 7 _ 63 rfl rfl) (@Tropic.Op.subRow q9 _ _))) 2
                             have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 8 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 9 _ 63 rfl rfl) t _
                               (@Tropic.spot_intro q9 q14 3 t 63 rfl rfl) (@Tropic.Op.subRow q9 t _)) 2) _ q62
                             have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q14 _ (@Tropic.Lin.radd q9 q14 q3 _ (Tropic.spot_intro q9 q14 11 q3 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 10 _ 63 rfl rfl) d _
                               (@Tropic.spot_intro q9 q14 4 d 63 rfl rfl) (@Tropic.Op.subRow q9 d _)) 2) _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 12 _ 63 rfl rfl) q3 _
                               (Tropic.spot_intro q9 q14 11 q3 63 rfl rfl) _ _ q29 (@Tropic.Op.negRow q9 q3)))
                             have q65 := Tropic.Lin.rzPlus _ _ _ q64 _ (@Tropic.Lin.rzPlus q9 q14 _ (@Tropic.Lin.rzNeg q9 q14 _ q25) _ (@Tropic.Lin.radd q9 q14 q12 _ (@Tropic.spot_intro q9 q14 16 q12 63 rfl rfl) _ _
                               (@Tropic.spot_intro q9 q14 12 _ 63 rfl rfl) q4 _ (Tropic.spot_intro q9 q14 15 q4 63 rfl rfl) (@Tropic.Op.subRow q9 q4 _)))
                             have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q61 _ q63) _ q65
                             have q67 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q29 (Tropic.Step.of_zero _ _ true q30)
                             have q68 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q66) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))) q67
                             have q69 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q9 q14 23 _ 63 rfl rfl) (Tropic.Op.minY q9 q2 (t + d))
                             have q70 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 23)) q69 2
                             have q72 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q10 _ (Tropic.spot_intro q9 q14 6 q10 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 7 _ 63 rfl rfl) q2 _
                               (Tropic.spot_intro q9 q14 2 q2 63 rfl rfl) (@Tropic.Op.subRow q9 q2 _))) 2
                             have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 22 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 9 _ 63 rfl rfl) q2 _
                               (Tropic.spot_intro q9 q14 2 q2 63 rfl rfl) (@Tropic.Op.subRow q9 q2 _)) 2) _ q62
                             have q74 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q72 _ q73) _ q65
                             have q75 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q9 q14 4 d 63 rfl rfl) n
                             have q76 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 4)) q75 2
                             have q77 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))) q67 _ q76
                             have q78 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q74) _ q77
                             have q79 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q9 q14 6 q10 63 rfl rfl) (Tropic.Op.minX q9 q2 (t + d))
                             have q80 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 6)) q79 2
                             have q99 := fun (q59 : ¬Tropic.Good q9 false false q11) => have q83 := (Tropic.Step.of_zero _ q12 true (@Tropic.Op.maxComp q9 q3 _ q59) :); have q84 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
                               (Tropic.spot_intro q9 q14 16 q12 63 rfl rfl) q83 :); have q89 := (fun (q87 : Tropic.Good q9 true true q11) => have q88 := (Tropic.Step.sign_zero _ q11 (@Tropic.Op.maxX q9 q3 _) q87 :); (q59 q88 :) :);
                               have q91 := (fun (q71 : ¬Tropic.Cmp q9 q36 q11 (Tropic.Op.sub q9 q2 (min q2 t))) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q9 q14 22 _ 63 rfl rfl) q71 :);
                               have q82 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 22))) q81 2 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 16))) q84 :);
                               have q86 := (Tropic.Lin.plus _ _ _ _ _ q78 _ (Tropic.Lin.plus _ _ _ _ _ q80 _ q85) :); (Tropic.Lin.finish q9 q14 true q11 true (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.spot_intro q9 q14 14 q11 63 rfl rfl)
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 6)) (Tropic.Pack.spot
                               (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.spot
                               (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot
                               (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 11))
                               (Tropic.Pack.spot (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.Pack.spot
                               (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot
                               (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 16)) (Tropic.Pack.spot (Nat.pow 63 12))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 63 15))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 4)) 2))) (Tropic.Pack.plus (Tropic.Pack.times
                               (Tropic.Pack.spot (Nat.pow 63 6)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 22))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 16)))))) q86 0
                               (@Tropic.checked q9 q14 _ 63 rfl rfl) q89 :) :); have q92 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) q59 :); have q93 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q9 q2 t q92) :);
                               have q94 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q9 q14 8 _ 63 rfl rfl) q93 :); have q95 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))) q94 2 :);
                               have q96 := (Tropic.Lin.plus _ _ _ _ _ q95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 16))) q84 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ q68 _ (Tropic.Lin.plus _ _ _ _ _ q70 _ q96) :);
                               (Tropic.Lin.finish q9 q14 true q11 true (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.spot_intro q9 q14 14 q11 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5)))) 2) (Tropic.Pack.times
                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 23)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))))) 2)) (Tropic.Pack.plus
                                  (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3)))) 2) (Tropic.Pack.times
                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))))) 2))) (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Pack.spot (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4)))) 2)
                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13)))))) (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))))) (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 16)) (Tropic.Pack.spot (Nat.pow 63 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))))
                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 23)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 63 16)))))) q97 0 (@Tropic.checked q9 q14 _ 63 rfl rfl) q89 :)
                             have q109 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzTimes q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 23 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 7 _ 63 rfl rfl) _ _
                               (@Tropic.spot_intro q9 q14 5 _ 63 rfl rfl) (@Tropic.Op.subRow q9 _ _)) 2)
                             have q110 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 q12 _ (Tropic.spot_intro q9 q14 16 q12 63 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 12 _ 63 rfl rfl) q4 _
                               (Tropic.spot_intro q9 q14 15 q4 63 rfl rfl) (@Tropic.Op.subRow q9 q4 _)))
                             have q111 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q109 _ q20) _ (Tropic.Lin.rzPlus _ _ _ q24 _ q110)
                             have q112 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q111) (Tropic.Pack.spot (Nat.pow 63 13)) q31
                             have q113 := Tropic.spot_intro q9 q14 23 (Tropic.Op.sub q9 (t + d) (min q2 (t + d))) 63 rfl rfl
                             have q116 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q9 q14 8 _ 63 rfl rfl) (Tropic.Op.minY q9 q2 t)
                             have q117 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 8)) q116 2
                             have q118 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q99)
                             have q119 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q14 14 q11 63 rfl rfl) q118
                             have q120 := Tropic.Lin.plus _ _ _ _ _ q117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14))) q119
                             have q132 := Tropic.spot_intro q9 q14 17 (Tropic.Op.sub q9 (t + d) z) 63 rfl rfl
                             have q133 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (t + d) z)) (Tropic.Op.leSub q9 (t + d) z) qi1
                             have q134 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q132 q133) 2
                             have q135 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14))) q119 _ q134
                             have q139 := fun (q1 : ¬q5 ≤ q7) => have q50 := (fun (q48 : Tropic.Good q9 true true q13) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q5 q7) q48) :); have q52 := (fun (q43 : ¬Tropic.Promo q9 true q13 q5) =>
                               have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q14 21 q5 63 rfl rfl) q43 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q45) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 63 21))) q46 :); (Tropic.Lin.finish q9 q14 true q13 true (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.spot_intro q9 q14 20 q13 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 18)) (Tropic.Pack.spot (Nat.pow 63 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 19)))) (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Pack.spot (Nat.pow 63 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 21)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 21)))) q47 0
                               (@Tropic.checked q9 q14 _ 63 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :); have q56 := (fun (q54 : Tropic.Good q9 false false q13) =>
                               have q55 := (@Iff.mpr _ (Tropic.Good q9 true true q13) (Tropic.Op.leSub q9 q5 q7) (Tropic.Step.of_zero _ _ true q54) :); (q1 q55 :) :); have q58 := (fun (q42 : Tropic.Good q9 false false q4) =>
                               Tropic.Step.cmp_link _ q36 _ _ q53 q56 (Tropic.Step.prod_left q9 q4 (|x|) q5 rfl q42) :); have q101 := (fun (q41 : Tropic.Cmp q9 q36 q4 q11) => Tropic.Step.cmp_link _ _ _ _ q41 q58
                               (Classical.byContradiction q99) :); have q102 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q14 14 q11 63 rfl rfl) q101 :); have q106 := (fun (q37 : ¬Tropic.Cmp q9 q36 q4 q12) =>
                               have q103 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q14 16 q12 63 rfl rfl) q37 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 14)) q102 (Tropic.Pack.spot
                               (Nat.pow 63 16)) q103 :); (Tropic.Lin.finish q9 q14 false q4 false (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.spot_intro q9 q14 15 q4 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13)))) (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))))) (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 16)) (Tropic.Pack.spot (Nat.pow 63 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))))))) (Tropic.Pack.spot (Nat.pow 63 13))) (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot (Nat.pow 63 16)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q104) 1 (@Tropic.checked q9 q14 _ 63 rfl rfl) q58 :) :); have q107 := (Tropic.Step.cmp_link _ _ _ _
                               (Classical.byContradiction q106) q58 :); have q125 := (fun (q122 : Tropic.Good q9 true true q12) => have q123 := (Tropic.Step.sign_zero _ q12 (@Tropic.Op.maxY q9 q3 _) q122 :); (Tropic.Step.cmp_link _ _ _ _
                               (Classical.byContradiction q106) q58 q123 :) :); have q127 := (fun (q108 : ¬Tropic.Good q9 false false q10) => have q114 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q9 q2 (t + d) q108) :);
                               have q115 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 23))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q113 q114) 2 :); have q121 := (Tropic.Lin.plus _ _ _ _ _ q112 _
                               (Tropic.Lin.plus _ _ _ _ _ q115 _ q120) :); (Tropic.Lin.finish q9 q14 true q12 true (Tropic.Pack.spot (Nat.pow 63 16)) (Tropic.spot_intro q9 q14 16 q12 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 4)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 23)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 63 5)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 9)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 63 7)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Pack.spot
                               (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 63 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 63 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 16)) (Tropic.Pack.spot (Nat.pow 63 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))))))))
                               (Tropic.Pack.spot (Nat.pow 63 13))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 23))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 8)) 2)
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14)))))) q121 0 (@Tropic.checked q9 q14 _ 63 rfl rfl) q125 :) :); have q129 := (fun (q35 : Tropic.Cmp q9 q36 q12 q10) => Tropic.Step.cmp_link _ _ _ _ q35 q107
                               (Classical.byContradiction q127) :); have q130 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q14 6 q10 63 rfl rfl) q129 :); have q131 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 63 6))) q130 2 :); have q136 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q131 _ q117) _ q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ _
                               (Tropic.Lin.plus _ _ _ _ _ q28 _ q34) _ q136 :); (Tropic.Lin.finish q9 q14 true q12 true (Tropic.Pack.spot (Nat.pow 63 16)) (@Tropic.spot_intro _ _ 16 _ 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 63 5))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 6)) (Tropic.Pack.spot
                                                                                   (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))))) 2)
                                                                                   (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 63 7)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Pack.spot (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4))))) 2) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13)))))
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 63 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 16))
                                                                                   (Tropic.Pack.spot (Nat.pow 63 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 63 17)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5)))) 2))))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 63 13)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 8)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 63 14))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17))) 2)))) q137 0
                                                                                   (@Tropic.checked q9 q14 _ 63 rfl rfl) q125 :)
                             exact Classical.byContradiction q139)
  · rw [← sub_mul,abs_mul, show max x 0 - min x 0 = |x| by (set_option backward.isDefEq.respectTransparency false in
                                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                            let q5 := Tropic.Step.two q4
                                                            let q6 := Tropic.Step.zero q4
                                                            let q7 := Tropic.Op.sub q4 (max x 0) q6
                                                            let q8 := Tropic.Op.sub q4 (max x 0) x
                                                            let q9 := Tropic.Op.sub q4 q6 (min x 0)
                                                            let q10 := Tropic.Op.neg q4 x
                                                            let q11 := Tropic.Op.sub q4 |x| q10
                                                            let q12 := Tropic.Op.sub q4 (max x 0 - min x 0) |x|
                                                            let q13 := Tropic.Op.sub q4 x (min x 0)
                                                            let q14 := Tropic.Op.sub q4 |x| x
                                                            let q15 : (Tropic.Basis q4) := { base := 29, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => x) fun h => max x 0))
                                                                                               (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7) fun h => q6) (Tropic.fork q4 5 (fun h => q9) fun h => min x 0))) (Tropic.fork q4 9
                                                              (Tropic.fork q4 7 (fun h => max x 0 - min x 0) (Tropic.fork q4 8 (fun h => q10) fun h => q11)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => |x|) fun h => q12)
                                                              (Tropic.fork q4 12 (fun h => q13) fun h => q14))) }
                                                            have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 x 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 (max x 0) 29 rfl rfl)
                                                              (Tropic.Op.subRow q4 (max x 0) x)
                                                            have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 3 q7 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 (max x 0) 29 rfl rfl)
                                                              (Tropic.Op.subRow q4 (max x 0) q6)
                                                            have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
                                                            have q19 := Tropic.Lin.ofGood _ _ false x true _ _ (Tropic.spot_intro q4 q15 4 q6 29 rfl rfl) rfl
                                                            have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false x _ q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q19
                                                            have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q9 _ (@Tropic.spot_intro q4 q15 5 q9 29 rfl rfl) _ _
                                                              (@Tropic.spot_intro q4 q15 6 _ 29 rfl rfl) q6 _ (Tropic.spot_intro q4 q15 4 q6 29 rfl rfl) (@Tropic.Op.subRow q4 q6 _))) _ (@Tropic.Lin.radd q4 q15 _ _
                                                              (@Tropic.spot_intro q4 q15 7 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 6 _ 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 (max x 0) 29 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                                            have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q23
                                                            have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q10 _ (@Tropic.spot_intro q4 q15 8 q10 29 rfl rfl) x _
                                                              (Tropic.spot_intro q4 q15 1 x 29 rfl rfl) q6 _ (Tropic.spot_intro q4 q15 4 q6 29 rfl rfl) (@Tropic.Op.negRow q4 x))) _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.radd q4 q15 q11 _
                                                              (@Tropic.spot_intro q4 q15 9 q11 29 rfl rfl) q10 _ (@Tropic.spot_intro q4 q15 8 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 10 _ 29 rfl rfl) (@Tropic.Op.subRow q4 _ q10)) _
                                                              (@Tropic.Lin.radd q4 q15 q12 _ (Tropic.spot_intro q4 q15 11 q12 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 7 _ 29 rfl rfl)
                                                              (@Tropic.Op.subRow q4 _ _)))
                                                            have q26 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
                                                            have q27 := Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q4 q15 4 q6 29 rfl rfl) rfl
                                                            have q28 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q27 2
                                                            have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q13 _ (@Tropic.spot_intro q4 q15 12 q13 29 rfl rfl) _ _
                                                              (@Tropic.spot_intro q4 q15 6 _ 29 rfl rfl) x _ (Tropic.spot_intro q4 q15 1 x 29 rfl rfl) (@Tropic.Op.subRow q4 x _))) _ (@Tropic.Lin.radd q4 q15 _ _
                                                              (@Tropic.spot_intro q4 q15 7 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 6 _ 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 (max x 0) 29 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                                            have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ q17) _ q36
                                                            have q38 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q25)
                                                            have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 5 q9 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 (min x 0) 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q6 29 rfl rfl)
                                                              (Tropic.Op.subRow q4 q6 (min x 0))
                                                            have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q13 _ (Tropic.spot_intro q4 q15 12 q13 29 rfl rfl) _ _
                                                              (@Tropic.spot_intro q4 q15 6 _ 29 rfl rfl) x _ (Tropic.spot_intro q4 q15 1 x 29 rfl rfl) (@Tropic.Op.subRow q4 x _))) _ q43
                                                            have q45 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q44)
                                                            have q49 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q4 q15 12 q13 29 rfl rfl) (Tropic.Op.minX q4 x q6)
                                                            have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 8 q10 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 x 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q6 29 rfl rfl)
                                                              (Tropic.Op.negRow q4 x)
                                                            have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 13 q14 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 x 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 10 (|x|) 29 rfl rfl)
                                                              (Tropic.Op.subRow q4 (|x|) x)
                                                            have q63 := Tropic.Lin.rzPlus _ _ _ q62 _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q11 _ (Tropic.spot_intro q4 q15 9 q11 29 rfl rfl) q10 _
                                                              (Tropic.spot_intro q4 q15 8 q10 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 10 (|x|) 29 rfl rfl) (@Tropic.Op.subRow q4 _ q10)))
                                                            have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rzTimes q4 q15 _ (Tropic.Lin.rzNeg _ _ _ q16) 2) _ (@Tropic.Lin.rzTimes q4 q15 _ q17 2)) _
                                                              (Tropic.Lin.rzPlus _ _ _ q61 _ q63)
                                                            have q65 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6)
                                                            have q66 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q15 4 q6 29 rfl rfl) q65
                                                            have q67 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q66
                                                            have q70 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q4 q15 9 q11 29 rfl rfl) (Tropic.Op.maxY q4 x q10)
                                                            have q85 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q15 _ q16 _ (@Tropic.Lin.rzNeg q4 q15 _ q17)) _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.radd q4 q15 q13 _
                                                              (Tropic.spot_intro q4 q15 12 q13 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 (min x 0) 29 rfl rfl) x _ (Tropic.spot_intro q4 q15 1 x 29 rfl rfl) (@Tropic.Op.subRow q4 x _)) _
                                                              (@Tropic.Lin.rzNeg q4 q15 _ q43))
                                                            have q89 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q4 q15 3 q7 29 rfl rfl) (Tropic.Op.maxY q4 x q6)
                                                            have q105 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 7 _ 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 (min x 0) 29 rfl rfl) _ _
                                                              (Tropic.spot_intro q4 q15 2 (max x 0) 29 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzPlus q4 q15 _ q62 _ (@Tropic.Lin.radd q4 q15 q12 _
                                                              (Tropic.spot_intro q4 q15 11 q12 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 10 (|x|) 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 7 _ 29 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                            have q106 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q15 _ (Tropic.Lin.rzNeg _ _ _ q16) _ (@Tropic.Lin.rzNeg q4 q15 _ q43)) _ q105
                                                            have q107 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q106) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q27
                                                            have q136 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q4 q15 5 q9 29 rfl rfl) (Tropic.Op.minY q4 x q6)
                                                            have q140 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 29 3))) 1))) 29 rfl rfl
                                                            have q147 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ q61) _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rzNeg q4 q15 _ q62) _ (@Tropic.Lin.radd q4 q15 q11 _
                                                              (Tropic.spot_intro q4 q15 9 q11 29 rfl rfl) q10 _ (Tropic.spot_intro q4 q15 8 q10 29 rfl rfl) _ _ (Tropic.spot_intro q4 q15 10 (|x|) 29 rfl rfl) (@Tropic.Op.subRow q4 _ q10)))
                                                            have q148 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rzTimes q4 q15 _ q16 2) _ (@Tropic.Lin.rzTimes q4 q15 _ (@Tropic.Lin.rzNeg q4 q15 _ q17) 2)) _ q147
                                                            have q149 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6)
                                                            have q150 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q15 4 q6 29 rfl rfl) q149
                                                            have q151 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q148) (Tropic.Pack.spot (Nat.pow 29 4)) q150
                                                            have q153 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q4 q15 13 q14 29 rfl rfl) (Tropic.Op.maxX q4 x q10)
                                                            have q167 := fun (q1 : ¬max x 0 - min x 0 = |x|) => have q34 := (fun (q33 : Tropic.Good q4 false false q12) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q4 _ _) q33) :); have q79 := (fun
                                                              (q35 : ¬Tropic.Good q4 false false q8) => have q39 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q4 q15 3 q7 29 rfl rfl) (Tropic.Op.maxComp q4 x q6 q35) :);
                                                              have q40 := (Tropic.Lin.plus _ _ _ _ _ q38 (Tropic.Pack.spot (Nat.pow 29 3)) q39 :); have q46 := (Tropic.Step.of_zero _ q7 true (Tropic.Op.maxComp q4 x q6 q35) :);
                                                              have q47 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q15 3 q7 29 rfl rfl) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ q45 (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 3))) q47 :); have q54 := (fun (q52 : Tropic.Good q4 true true q8) => have q53 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxX q4 x q6) q52 :); (q35 q53 :) :);
                                                              have q56 := (fun (q42 : ¬Tropic.Cmp q4 q5 q8 q9) => have q50 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 5 q9 29 rfl rfl) q42 :);
                                                              have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 12)) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q50 :); (Tropic.Lin.finish q4 q15 true q8 true
                                                              (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q4 q15 0 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q51) 0
                                                              (@Tropic.checked q4 q15 _ 29 rfl rfl) q54 :) :); have q58 := (fun (q41 : ¬Tropic.Good q4 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q35
                                                              (Tropic.Op.minComp q4 x q6 q41) :); have q59 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q15 12 q13 29 rfl rfl) (Classical.byContradiction q58) :);
                                                              have q68 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q47 2 :); have q74 := (fun (q60 : ¬Tropic.Cmp q4 q5 q8 q14) =>
                                                              have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 13 q14 29 rfl rfl) q60 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 13))) q69 (Tropic.Pack.spot (Nat.pow 29 9)) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ q67 _ (Tropic.Lin.plus _ _ _ _ _ q68 _ q71) :);
                                                              (Tropic.Lin.finish q4 q15 true q8 true (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q4 q15 0 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 29 2))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot
                                                              (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot
                                                              (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot
                                                              (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.spot (Nat.pow 29 9))))) q72 1
                                                              (@Tropic.checked q4 q15 _ 29 rfl rfl) q54 :) :); have q75 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q35 :);
                                                              have q76 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q4 q15 9 q11 29 rfl rfl) (Tropic.Op.maxComp q4 x q10 q75) :); have q77 := (Tropic.Lin.plus _ _ _ _
                                                              (Tropic.Pack.spot (Nat.pow 29 12)) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) q76 :); (Tropic.Lin.finish q4 q15 false q12 false (Tropic.Pack.spot (Nat.pow 29 11))
                                                              (Tropic.spot_intro q4 q15 11 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))))) (Tropic.Pack.spot (Nat.pow 29 3)))
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q77) 0
                                                              (@Tropic.checked q4 q15 _ 29 rfl rfl) q34 :) :); have q81 := (fun (q32 : Tropic.Cmp q4 q5 q12 q8) => Tropic.Step.cmp_link _ _ _ _ q32 q34 (Classical.byContradiction q79) :);
                                                              have q82 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q15 0 q8 29 rfl rfl) q81 :); have q86 := (Tropic.Step.of_zero _ _ true
                                                              (Classical.byContradiction q79) :); have q87 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q15 0 q8 29 rfl rfl) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ _
                                                              (Tropic.Lin.ofZero _ _ true q9 _ q85) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q87 :); have q99 := (fun (q84 : ¬Tropic.Good q4 false false q9) => have q91 := (fun
                                                              (q90 : ¬Tropic.Good q4 false false q13) => q84 (Tropic.Op.minComp q4 x q6 q90) :); have q92 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q91) :);
                                                              have q93 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q15 12 q13 29 rfl rfl) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 3)) q89
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q93 :); have q97 := (fun (q95 : Tropic.Good q4 true true q9) => have q96 := (Tropic.Step.sign_zero _ q9
                                                              (Tropic.Op.minY q4 x q6) q95 :); (q84 q96 :) :); (Tropic.Lin.finish q4 q15 true q9 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q4 q15 5 q9 29 rfl rfl)
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot
                                                              (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot
                                                              (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))) (Tropic.Lin.plus _ _ _ _ _ q88 _ q94) 0 (@Tropic.checked q4 q15 _ 29 rfl rfl) q97 :) :); have q101 := (fun
                                                              (q83 : Tropic.Cmp q4 q5 q12 q9) => Tropic.Step.cmp_link _ _ _ _ q83 q34 (Classical.byContradiction q99) :); have q102 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                              (Tropic.spot_intro q4 q15 5 q9 29 rfl rfl) q101 :); have q108 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q15 0 q8 29 rfl rfl) (Classical.byContradiction q79) :);
                                                              have q113 := (fun (q104 : ¬Tropic.Cmp q4 q5 q12 q14) => have q109 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q15 13 q14 29 rfl rfl) q104 :);
                                                              have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 5)) q102 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _
                                                              (Tropic.Pack.spot (Nat.pow 29 0)) q108 _ q110 :); (Tropic.Lin.finish q4 q15 false q12 false (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.spot_intro q4 q15 11 q12 29 rfl rfl)
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot
                                                              (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot
                                                              (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot
                                                              (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot
                                                              (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 10)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q111) 0
                                                              (@Tropic.checked q4 q15 _ 29 rfl rfl) q34 :) :); have q114 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q34 :); have q116 := (fun
                                                              (q103 : Tropic.Cmp q4 q5 q12 q11) => Tropic.Step.cmp_link _ _ _ _ q103 q34 (Tropic.Op.maxComp q4 x q10 q114) :); have q117 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                              (Tropic.spot_intro q4 q15 9 q11 29 rfl rfl) q116 :); have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 5)) q102 (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 9))) q117 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 0)) q82 _ q118 :); have q121 := (fun (q22 : ¬Tropic.Cmp q4 q5 q12 x) =>
                                                              have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q15 1 x 29 rfl rfl) q22 :); have q30 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                                              (Nat.pow 29 1)) q29 2 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ q26 _ (Tropic.Lin.plus _ _ _ _ _ q28 _ q30) :); (Tropic.Lin.finish q4 q15 false q12 false (Tropic.Pack.spot
                                                              (Nat.pow 29 11)) (Tropic.spot_intro q4 q15 11 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))))) (Tropic.Pack.plus
                                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 29 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q119) 0
                                                              (@Tropic.checked q4 q15 _ 29 rfl rfl) q34 :) :); have q122 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q121) q34 :); have q124 := (fun
                                                              (q21 : Tropic.Cmp q4 q5 x q8) => Tropic.Step.cmp_link _ _ _ _ q21 q122 (Classical.byContradiction q79) :); have q125 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                              (Tropic.spot_intro q4 q15 0 q8 29 rfl rfl) q124 :); have q129 := (fun (q2 : ¬Tropic.Cmp q4 q5 x q7) => have q126 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                              (Tropic.spot_intro q4 q15 3 q7 29 rfl rfl) q2 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 0)) q125 (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 3))) q126 :); (Tropic.Lin.finish q4 q15 false x true (Tropic.Pack.spot (Nat.pow 29 1)) (@Tropic.spot_intro q4 _ 1 x 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))))
                                                              (Tropic.Lin.plus _ _ _ _ _ q20 _ q127) 0 (@Tropic.checked q4 q15 _ 29 rfl rfl) q122 :) :); have q138 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
                                                              (Tropic.spot_intro q4 q15 0 q8 29 rfl rfl) q86 :); have q139 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q7 _ q85) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 0))) q138 :); have q152 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q138 2 :); have q165 := (fun
                                                              (q130 : ¬Tropic.Good q4 false false q7) => have q134 := (fun (q132 : Tropic.Good q4 true true q7) => have q133 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q4 x q6) q132 :);
                                                              (q130 q133 :) :); have q142 := (fun (q131 : ¬Tropic.Cmp q4 q5 q7 q13) => have q135 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                              (Tropic.spot_intro q4 q15 12 q13 29 rfl rfl) q131 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q135 (Tropic.Pack.spot
                                                              (Nat.pow 29 5)) q136 :); (Tropic.Lin.finish q4 q15 true q7 true (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q4 q15 3 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 29 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))
                                                              (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Lin.plus _ _ _ _ _ q139 _ q137) 0 q140 q134 :) :); have q143 := (Tropic.Step.cmp_link _ _ _ _
                                                              (Classical.byContradiction q142) q130 :); have q144 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q4 q15 5 q9 29 rfl rfl) (Tropic.Op.minComp q4 x q6 q143) :);
                                                              have q158 := (fun (q146 : ¬Tropic.Cmp q4 q5 q7 q11) => have q154 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 9 q11 29 rfl rfl) q146 :);
                                                              have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 13)) q153 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) q154 :);
                                                              have q156 := (Tropic.Lin.plus _ _ _ _ _ q151 _ (Tropic.Lin.plus _ _ _ _ _ q152 _ q155) :); (Tropic.Lin.finish q4 q15 true q7 true (Tropic.Pack.spot (Nat.pow 29 3))
                                                              (Tropic.spot_intro q4 q15 3 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) 2))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 29 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 10))))))) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) 2) (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))) q156 1 (@Tropic.checked q4 q15 _ 29 rfl rfl) q134 :) :); have q160 := (fun
                                                              (q145 : ¬Tropic.Good q4 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q158) q130 (Tropic.Op.maxComp q4 x q10 q145) :);
                                                              have q161 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q4 q15 13 q14 29 rfl rfl) (Classical.byContradiction q160) :); have q162 := (Tropic.Lin.plus _ _ _ _
                                                              (Tropic.Pack.spot (Nat.pow 29 5)) q144 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                              (Nat.pow 29 0)) q108 _ q162 :); (Tropic.Lin.finish q4 q15 false q12 false (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.spot_intro q4 q15 11 q12 29 rfl rfl) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 6)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 1)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 10)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q163) 0
                                                              (@Tropic.checked q4 q15 _ 29 rfl rfl) q34 :) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q129) q122 (Classical.byContradiction q165) :)
                                                            exact Classical.byContradiction q167)]
    simp only [sub_self,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1 qi2
                                          let q2 := max z a
                                          let q3 := min q2 (t + d)
                                          let q4 := d - (q3 - min q2 t)
                                          let q5 := |q4|
                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                          let q8 := Tropic.Op.sub q7 q2 (min q2 t)
                                          let q9 := Tropic.Op.sub q7 q5 q4
                                          let q10 := Tropic.Op.sub q7 q5 d
                                          let q11 := Tropic.Op.sub q7 q2 z
                                          let q12 := Tropic.Op.sub q7 (t + d) z
                                          let q13 : (Tropic.Basis q7) := { base := 57, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q2 q3) (Tropic.fork q7 1 (fun h => q3) fun h =>
                                                                             q2)) (Tropic.fork q7 3 (fun h => q8) (Tropic.fork q7 4 (fun h => min q2 t) fun h => q3 - min q2 t))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q4)
                                                                             (Tropic.fork q7 7 (fun h => d) fun h => q9)) (Tropic.fork q7 9 (fun h => q5) (Tropic.fork q7 10 (fun h => q10) fun h => q11)))) (Tropic.fork q7 17
                                            (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => z) (Tropic.fork q7 13 (fun h => Tropic.Op.sub q7 (t + d) q3) fun h => t + d)) (Tropic.fork q7 15 (fun h => q12) (Tropic.fork q7 16 (fun h =>
                                            Tropic.Op.sub q7 q2 a) fun h => a))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => Tropic.Op.sub q7 a t) (Tropic.fork q7 19 (fun h => t) fun h => Tropic.Op.sub q7 t z)) (Tropic.fork q7 22
                                            (Tropic.fork q7 21 (fun h => Tropic.Op.neg q7 q4) fun h => Tropic.Step.zero q7) (Tropic.fork q7 23 (fun h => Tropic.Op.sub q7 q5 (Tropic.Op.neg q7 q4)) fun h => Tropic.Op.sub q7 t (min q2 t))))) }
                                          have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 3 q8 57 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 (min q2 t) 57 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 q2 57 rfl rfl)
                                            (Tropic.Op.subRow q7 q2 (min q2 t))
                                          have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q13 5 _ 57 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 (min q2 t) 57 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q3 57 rfl rfl)
                                            (Tropic.Op.subRow q7 q3 (min q2 t))
                                          have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                          have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q13 0 _ 57 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q3 57 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 q2 57 rfl rfl)
                                            (Tropic.Op.subRow q7 q2 q3)
                                          have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 8 q9 57 rfl rfl) _ _ (Tropic.spot_intro q7 q13 6 q4 57 rfl rfl) _ _ (Tropic.spot_intro q7 q13 9 q5 57 rfl rfl)
                                            (Tropic.Op.subRow q7 q5 q4)
                                          have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q10 _ (@Tropic.spot_intro q7 q13 10 q10 57 rfl rfl) d _ (@Tropic.spot_intro q7 q13 7 d 57 rfl rfl) q5 _
                                            (Tropic.spot_intro q7 q13 9 q5 57 rfl rfl) (@Tropic.Op.subRow q7 q5 d)))
                                          have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q4 _ (@Tropic.spot_intro q7 q13 6 q4 57 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 5 _ 57 rfl rfl) d _
                                            (@Tropic.spot_intro q7 q13 7 d 57 rfl rfl) (@Tropic.Op.subRow q7 d _))) _ q19
                                          have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q16) _ q20
                                          let q24 := Tropic.Step.two q7
                                          have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 13 _ 57 rfl rfl) q3 _ (Tropic.spot_intro q7 q13 1 q3 57 rfl rfl) _ _
                                            (@Tropic.spot_intro q7 q13 14 _ 57 rfl rfl) (@Tropic.Op.subRow q7 _ q3)) _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q12 _ (Tropic.spot_intro q7 q13 15 q12 57 rfl rfl) z _
                                            (@Tropic.spot_intro q7 q13 12 z 57 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 14 _ 57 rfl rfl) (@Tropic.Op.subRow q7 _ z)))
                                          have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q13 _ (@Tropic.Lin.radd q7 q13 q11 _ (@Tropic.spot_intro q7 q13 11 q11 57 rfl rfl) z _ (@Tropic.spot_intro q7 q13 12 z 57 rfl rfl) q2 _
                                            (Tropic.spot_intro q7 q13 2 q2 57 rfl rfl) (@Tropic.Op.subRow q7 q2 z)) _ (@Tropic.Lin.rzNeg q7 q13 _ q17)) _ q25
                                          have q30 := fun (q28 : Tropic.Good q7 false false q12) => have q29 := (@Iff.mpr _ (Tropic.Good q7 true true q12) (Tropic.Op.leSub q7 (t + d) z) (Tropic.Step.of_zero _ _ true q28) :);
                                            (Iff.mp (Iff.refl (¬t + d ≤ z)) qi2 q29 :)
                                          have q32 := Tropic.spot_intro q7 q13 16 (Tropic.Op.sub q7 q2 a) 57 rfl rfl
                                          have q33 := Tropic.Lin.radd _ _ _ _ q32 _ _ (Tropic.spot_intro q7 q13 17 a 57 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 q2 57 rfl rfl) (Tropic.Op.subRow q7 q2 a)
                                          have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q11 _ (Tropic.spot_intro q7 q13 11 q11 57 rfl rfl) z _ (@Tropic.spot_intro q7 q13 12 z 57 rfl rfl) q2 _
                                            (Tropic.spot_intro q7 q13 2 q2 57 rfl rfl) (@Tropic.Op.subRow q7 q2 z))) _ q33
                                          have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzPlus q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 18 _ 57 rfl rfl) t _ (@Tropic.spot_intro q7 q13 19 t 57 rfl rfl) a _
                                            (Tropic.spot_intro q7 q13 17 a 57 rfl rfl) (@Tropic.Op.subRow q7 a t)) _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 20 _ 57 rfl rfl) z _
                                            (@Tropic.spot_intro q7 q13 12 z 57 rfl rfl) t _ (@Tropic.spot_intro q7 q13 19 t 57 rfl rfl) (@Tropic.Op.subRow q7 t z)))
                                          have q38 := Tropic.spot_intro q7 q13 18 (Tropic.Op.sub q7 a t) 57 rfl rfl
                                          have q39 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 a t)) (Tropic.Op.leSub q7 a t) p
                                          have q40 := Tropic.spot_intro q7 q13 20 (Tropic.Op.sub q7 t z) 57 rfl rfl
                                          have q41 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 t z)) (Tropic.Op.leSub q7 t z) qi1
                                          have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 18))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q38 q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 20)))
                                            (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q40 q41)
                                          have q47 := fun (q31 : ¬Tropic.Good q7 false false q11) => have q36 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q7 z a q31) :); have q37 := (Tropic.Lin.plus _ _ _ _ _
                                            (Tropic.Lin.ofZero _ _ true q11 _ q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q32 q36) :); have q45 := (fun
                                            (q43 : Tropic.Good q7 true true q11) => have q44 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q7 z a) q43 :); (q31 q44 :) :);
                                            (Tropic.Lin.finish q7 q13 true q11 true (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.spot_intro q7 q13 11 q11 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 16)) (Tropic.Pack.spot (Nat.pow 57 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.Pack.spot (Nat.pow 57 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 17)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 20)) (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 19)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 57 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 20))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q42) 0
                                               (@Tropic.checked q7 q13 _ 57 rfl rfl) q45 :)
                                          have q49 := fun (q27 : Tropic.Cmp q7 q24 q12 q11) => Tropic.Step.cmp_link _ _ _ _ q27 q30 (Classical.byContradiction q47)
                                          have q50 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q13 11 q11 57 rfl rfl) q49
                                          have q51 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))) q50
                                          have q52 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q7 q13 0 _ 57 rfl rfl) (Tropic.Op.minX q7 q2 (t + d))
                                          have q57 := fun (q55 : Tropic.Good q7 true true q12) => Iff.mp (Iff.refl (¬t + d ≤ z)) qi2 (@Iff.mpr _ _ (Tropic.Op.leSub q7 (t + d) z) q55)
                                          have q59 := fun (q23 : ¬Tropic.Cmp q7 q24 q12 (Tropic.Op.sub q7 (t + d) q3)) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q13 13 _ 57 rfl rfl) q23 :);
                                            have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 0)) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 13))) q53 :);
                                            (Tropic.Lin.finish q7 q13 true q12 true (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.spot_intro q7 q13 15 q12 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 13)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14)))) (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14))))))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 57 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 13))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q54) 0
                                               (@Tropic.checked q7 q13 _ 57 rfl rfl) q57 :)
                                          have q61 := fun (q22 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q2 q3)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q30 (Tropic.Op.minComp q7 q2 (t + d) q22)
                                          have q62 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q61)
                                          have q63 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q7 q13 0 _ 57 rfl rfl) q62
                                          have q64 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0))) q63
                                          have q65 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q7 q13 3 q8 57 rfl rfl) (Tropic.Op.minX q7 q2 t)
                                          have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q13 _ (@Tropic.Lin.radd q7 q13 t _ (@Tropic.spot_intro q7 q13 19 t 57 rfl rfl) d _ (@Tropic.spot_intro q7 q13 7 d 57 rfl rfl) _ _
                                            (@Tropic.spot_intro q7 q13 14 _ 57 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzNeg q7 q13 _ q17)
                                          have q69 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzPlus q7 q13 _ (@Tropic.Lin.rzNeg q7 q13 _ q15) _ (@Tropic.Lin.radd q7 q13 q4 _ (Tropic.spot_intro q7 q13 6 q4 57 rfl rfl) _ _
                                            (@Tropic.spot_intro q7 q13 5 _ 57 rfl rfl) d _ (@Tropic.spot_intro q7 q13 7 d 57 rfl rfl) (@Tropic.Op.subRow q7 d _)))
                                          have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 21 _ 57 rfl rfl) q4 _ (Tropic.spot_intro q7 q13 6 q4 57 rfl rfl) _ _
                                            (@Tropic.spot_intro q7 q13 22 _ 57 rfl rfl) (@Tropic.Op.negRow q7 q4))) _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 23 _ 57 rfl rfl) _ _
                                            (@Tropic.spot_intro q7 q13 21 _ 57 rfl rfl) q5 _ (Tropic.spot_intro q7 q13 9 q5 57 rfl rfl) (@Tropic.Op.subRow q7 q5 _))
                                          have q71 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q12 _ (Tropic.spot_intro q7 q13 15 q12 57 rfl rfl) z _ (@Tropic.spot_intro q7 q13 12 z 57 rfl rfl) _ _
                                            (@Tropic.spot_intro q7 q13 14 _ 57 rfl rfl) (@Tropic.Op.subRow q7 _ z))) 2
                                          have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ q40 z _ (@Tropic.spot_intro q7 q13 12 z 57 rfl rfl) t _ (@Tropic.spot_intro q7 q13 19 t 57 rfl rfl)
                                            (@Tropic.Op.subRow q7 t z)) 2) _ q71
                                          have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q10 _ (Tropic.spot_intro q7 q13 10 q10 57 rfl rfl) d _ (@Tropic.spot_intro q7 q13 7 d 57 rfl rfl) q5 _
                                            (Tropic.spot_intro q7 q13 9 q5 57 rfl rfl) (@Tropic.Op.subRow q7 q5 d))) _ q72
                                          have q74 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q68 _ q69) _ (Tropic.Lin.rzPlus _ _ _ q70 _ q73)
                                          have q75 := Tropic.spot_intro q7 q13 22 (Tropic.Step.zero q7) 57 rfl rfl
                                          have q76 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                          have q77 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q75 (Tropic.Step.of_zero _ _ true q76)
                                          have q78 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q7 q13 0 _ 57 rfl rfl) (Tropic.Op.minX q7 q2 (t + d))
                                          have q79 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 22))) q77 (Tropic.Pack.spot (Nat.pow 57 0)) q78
                                          have q80 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q74) _ q79
                                          have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q13 _ (@Tropic.Lin.radd q7 q13 q11 _ (Tropic.spot_intro q7 q13 11 q11 57 rfl rfl) z _ (@Tropic.spot_intro q7 q13 12 z 57 rfl rfl) q2 _
                                            (Tropic.spot_intro q7 q13 2 q2 57 rfl rfl) (@Tropic.Op.subRow q7 q2 z)) 2) _ (@Tropic.Lin.rzTimes q7 q13 _ (@Tropic.Lin.radd q7 q13 t _ (@Tropic.spot_intro q7 q13 19 t 57 rfl rfl) d _
                                            (@Tropic.spot_intro q7 q13 7 d 57 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 14 _ 57 rfl rfl) rfl) 2)
                                          have q89 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (@Tropic.Lin.rzTimes q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 24 _ 57 rfl rfl) _ _
                                            (Tropic.spot_intro q7 q13 4 (min q2 t) 57 rfl rfl) t _ (@Tropic.spot_intro q7 q13 19 t 57 rfl rfl) (@Tropic.Op.subRow q7 t _)) 2)
                                          have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ q17) _ q89
                                          have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q13 q4 _ (Tropic.spot_intro q7 q13 6 q4 57 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 5 _ 57 rfl rfl) d _
                                            (@Tropic.spot_intro q7 q13 7 d 57 rfl rfl) (@Tropic.Op.subRow q7 d _)) _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 21 _ 57 rfl rfl) q4 _
                                            (Tropic.spot_intro q7 q13 6 q4 57 rfl rfl) _ _ q75 (@Tropic.Op.negRow q7 q4)))
                                          have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ q15) _ q91
                                          have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q10 _ (Tropic.spot_intro q7 q13 10 q10 57 rfl rfl) d _ (@Tropic.spot_intro q7 q13 7 d 57 rfl rfl) q5 _
                                            (Tropic.spot_intro q7 q13 9 q5 57 rfl rfl) (@Tropic.Op.subRow q7 q5 d))) _ q71
                                          have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 23 _ 57 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 21 _ 57 rfl rfl) q5 _
                                            (Tropic.spot_intro q7 q13 9 q5 57 rfl rfl) (@Tropic.Op.subRow q7 q5 _)) _ q93
                                          have q95 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q88 _ q90) _ (Tropic.Lin.rzPlus _ _ _ q92 _ q94)
                                          have q96 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q75 (Tropic.Step.of_zero _ _ true q76)
                                          have q97 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q95) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 22))) q96
                                          have q98 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q47)
                                          have q99 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q13 11 q11 57 rfl rfl) q98
                                          have q100 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))) q99 2
                                          have q101 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q7 q13 0 _ 57 rfl rfl) (Tropic.Op.minX q7 q2 (t + d))
                                          have q102 := Tropic.Lin.plus _ _ _ _ _ q100 (Tropic.Pack.spot (Nat.pow 57 0)) q101
                                          have q103 := Tropic.spot_intro q7 q13 24 (Tropic.Op.sub q7 t (min q2 t)) 57 rfl rfl
                                          have q106 := Tropic.spot_intro q7 q13 23 (Tropic.Op.sub q7 q5 (Tropic.Op.neg q7 q4)) 57 rfl rfl
                                          have q115 := fun (q113 : ¬Tropic.Good q7 true false q12) => Iff.mp (Iff.refl (¬t + d ≤ z)) qi2 (@Iff.mpr _ _ (Tropic.Op.leSub q7 (t + d) z) (@Tropic.Step.sign_cover q7 q12 q113))
                                          have q116 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q13 15 q12 57 rfl rfl) (Classical.byContradiction q115)
                                          have q117 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 15)) q116 2
                                          have q129 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q13 _ q8 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0))) (@Tropic.Lin.ofGood q7 q13 _ q8 _ _ _
                                            (@Tropic.spot_intro q7 q13 0 _ 57 rfl rfl) q62)
                                          have q136 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 20))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q40 q41) 2
                                          have q137 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q13 15 q12 57 rfl rfl) (Classical.byContradiction q115)
                                          have q138 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 15)) q137 2
                                          have q150 := fun (q1 : ¬q5 ≤ d) => have q84 := (fun (q82 : Tropic.Good q7 false false q10) => have q83 := (@Iff.mpr _ (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 q5 d)
                                            (Tropic.Step.of_zero _ _ true q82) :); (q1 q83 :) :); have q111 := (fun (q109 : ¬Tropic.Good q7 true false q10) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q7 q5 d)
                                            (@Tropic.Step.sign_cover q7 q10 q109)) :); have q112 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q13 10 q10 57 rfl rfl) (Classical.byContradiction q111) :);
                                            have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 10)) q112 _ q117 :); have q131 := (fun (q85 : ¬Tropic.Good q7 false false q8) => have q104 := (Tropic.Step.of_zero _ _ true
                                            (Tropic.Op.minComp q7 q2 t q85) :); have q105 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 24))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q103 q104) 2 :);
                                            have q122 := (fun (q120 : Tropic.Good q7 true true q8) => have q121 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q7 q2 t) q120 :); (q85 q121 :) :); have q124 := (fun
                                            (q87 : ¬Tropic.Good q7 false false q9) => have q107 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q5 (Tropic.Op.neg q7 q4)) true (@Tropic.Op.maxComp q7 q4 _ q87) :);
                                            have q108 := (Tropic.Lin.plus _ _ _ _ _ q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 23))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q106 q107) :); have q119 := (Tropic.Lin.plus _ _ _ _ _
                                            (Tropic.Lin.plus _ _ _ _ _ q97 _ q102) _ (Tropic.Lin.plus _ _ _ _ _ q108 _ q118) :); (Tropic.Lin.finish q7 q13 true q8 true (Tropic.Pack.spot (Nat.pow 57 3))
                                            (Tropic.spot_intro q7 q13 3 q8 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 19)) (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))) (Tropic.Pack.times (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 24)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 19)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1))))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 21)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 22))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 23)) (Tropic.Pack.spot (Nat.pow 57 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9))))) (Tropic.Pack.times (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14))))) 2))))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 57 22)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))) 2) (Tropic.Pack.spot (Nat.pow 57 0)))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 24))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 23)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 57 10)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 15)) 2)))) q119 0 (@Tropic.checked q7 q13 _ 57 rfl rfl) q122 :) :); have q126 := (fun (q86 : Tropic.Cmp q7 q24 q8 q9) =>
                                            Tropic.Step.cmp_link _ _ _ _ q86 q85 (Classical.byContradiction q124) :); have q127 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q13 8 q9 57 rfl rfl) q126 :);
                                            have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8))) q127 (Tropic.Pack.spot (Nat.pow 57 10)) q112 :); (Tropic.Lin.finish q7 q13 true q8 true (Tropic.Pack.spot
                                            (Nat.pow 57 3)) (Tropic.spot_intro q7 q13 3 q8 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 57 3)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.Pack.spot
                                            (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot
                                            (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 8)) (Tropic.Pack.spot (Nat.pow 57 6)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 57 9)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8))) (Tropic.Pack.spot
                                            (Nat.pow 57 10)))) (Tropic.Lin.plus _ _ _ _ _ q129 _ q128) 0 (@Tropic.checked q7 q13 _ 57 rfl rfl) q122 :) :); have q133 := (fun (q81 : Tropic.Cmp q7 q24 q10 q8) =>
                                            Tropic.Step.cmp_link _ _ _ _ q81 q84 (Classical.byContradiction q131) :); have q134 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q13 3 q8 57 rfl rfl) q133 :); have q141 := (fun
                                            (q140 : Tropic.Good q7 true true q10) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q7 q5 d) q140) :); have q143 := (fun (q67 : ¬Tropic.Cmp q7 q24 q10 (Tropic.Op.sub q7 q5 (Tropic.Op.neg q7 q4))) =>
                                            have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 3))) q134 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 23)))
                                            (Tropic.Lin.ofSmall _ _ true _ true _ _ q106 q67) :); have q139 := (Tropic.Lin.plus _ _ _ _ _ q135 _ (Tropic.Lin.plus _ _ _ _ _ q136 _ q138) :); (Tropic.Lin.finish q7 q13 true q10 true
                                            (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.spot_intro q7 q13 10 q10 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 19)) (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14)))) 2) (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 21)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 22))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 57 23)) (Tropic.Pack.spot (Nat.pow 57 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9))))) (Tropic.Pack.plus (Tropic.Pack.times
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 20)) (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 19)))) 2) (Tropic.Pack.times
                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14))))) 2)))))
                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 22))) (Tropic.Pack.spot (Nat.pow 57 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 3)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 23)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 20))) 2) (Tropic.Pack.times (Tropic.Pack.spot
                                            (Nat.pow 57 15)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q139) 0 (@Tropic.checked q7 q13 _ 57 rfl rfl) q141 :) :); have q145 := (fun (q66 : ¬Tropic.Good q7 false false q9) =>
                                            Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q143) q84 (@Tropic.Op.maxComp q7 q4 _ q66) :); have q146 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q145) :);
                                            have q147 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q13 8 q9 57 rfl rfl) q146 :); have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 3)) q65 (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 57 8))) q147 :); (Tropic.Lin.finish q7 q13 true q10 true (Tropic.Pack.spot (Nat.pow 57 10)) (@Tropic.spot_intro _ _ 10 _ 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 1)))
                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 57 3)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1)))))) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 57 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 8)) (Tropic.Pack.spot
                                                                                           (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 57 10)) (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 57 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))))
                                                                                           (Tropic.Lin.plus _ _ _ _ _ q64 _ q148) 0 (@Tropic.checked q7 q13 _ 57 rfl rfl) q141 :)
                                          exact Classical.byContradiction q150)) (abs_nonneg _)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Op.sub q3 t z
     have q5 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => t) (Tropic.fork q3 1 (fun h => d) fun h => t + d)) (Tropic.fork q3 3 (fun h => q4) (Tropic.fork q3 4 (fun h => z) fun h =>
       Tropic.Op.sub q3 (t + d) z)) }) 3 q4 13 rfl rfl
     have q6 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => t) (Tropic.fork q3 1 (fun h => d) fun h => t + d)) (Tropic.fork q3 3 (fun h => q4) (Tropic.fork q3 4 (fun h => z) fun h =>
       Tropic.Op.sub q3 (t + d) z)) }) 4 z 13 rfl rfl
     have q7 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => t) (Tropic.fork q3 1 (fun h => d) fun h => t + d)) (Tropic.fork q3 3 (fun h => q4) (Tropic.fork q3 4 (fun h => z) fun h =>
       Tropic.Op.sub q3 (t + d) z)) }) 0 t 13 rfl rfl
     have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 t z)
     have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 5 _ 13 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro q3 _ 2 _ 13 rfl rfl) (Tropic.Op.subRow q3 (t + d) z)
     have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
     have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ t _ q7 d _ (@Tropic.spot_intro q3 _ 1 d 13 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 2 _ 13 rfl rfl) rfl)
     have q12 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q10)
     have q13 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => t) (Tropic.fork q3 1 (fun h => d) fun h => t + d)) (Tropic.fork q3 3 (fun h => q4) (Tropic.fork q3 4 (fun h => z) fun h =>
       Tropic.Op.sub q3 (t + d) z)) }) 1 d 13 rfl rfl
     have q14 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => t) (Tropic.fork q3 1 (fun h => d) fun h => t + d)) (Tropic.fork q3 3 (fun h => q4) (Tropic.fork q3 4 (fun h => z) fun h =>
       Tropic.Op.sub q3 (t + d) z)) }) 5 (Tropic.Op.sub q3 (t + d) z) 13 rfl rfl
     have q15 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (t + d) z)) (Tropic.Op.leSub q3 (t + d) z) qi2
     have q16 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Lin.ofGood _ _ true q4 false _ _ q13 n) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 q15)
     have q19 := fun (q17 : Tropic.Good q3 true true q4) => Iff.mp (Iff.refl (¬t ≤ z)) qi1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 t z) q17)
     have q20 := Tropic.Lin.finish q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => t) (Tropic.fork q3 1 (fun h => d) fun h => t + d)) (Tropic.fork q3 3 (fun h => q4) (Tropic.fork q3 4 (fun h => z) fun h =>
       Tropic.Op.sub q3 (t + d) z)) }) true q4 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot
       (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q16) 0 (@Tropic.checked q3 _ _ 13 rfl rfl) q19
     have q21 := fun (q1 : ¬|d * 0 - (min (max z a) (t + d) - min (max z a) t) * x| ≤ d * (0 - 0) - d * (max x 0 - min x 0)) => q20
     exact Classical.byContradiction q21)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := max z a
     let q3 := min q2 (t + d) - min q2 t
     let q4 := q3 * x
     let q5 := d * 0 - q4
     let q6 := |q5|
     let q7 := d * (0 - 0) - d * (0 - 0)
     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
     let q11 := Tropic.Step.two q10
     let q12 := Tropic.Op.sub q10 q2 (min q2 t)
     let q13 := Tropic.Op.sub q10 q2 z
     let q14 := Tropic.Op.sub q10 t z
     let q15 := Tropic.Op.sub q10 q6 q7
     let q16 := Tropic.Op.sub q10 q2 (min q2 (t + d))
     let q17 : (Tropic.Basis q10) := { base := 21, env := Tropic.fork q10 13 (Tropic.fork q10 6 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => Tropic.Op.sub q10 q2 a) (Tropic.fork q10 1 (fun h => a) fun h => q2)) (Tropic.fork q10 4
                                         (Tropic.fork q10 3 (fun h => q12) fun h => min q2 t) (Tropic.fork q10 5 (fun h => Tropic.Op.sub q10 t (min q2 t)) fun h => t))) (Tropic.fork q10 9 (Tropic.fork q10 7 (fun h => Tropic.Op.sub q10 a t)
                                         (Tropic.fork q10 8 (fun h => q13) fun h => z)) (Tropic.fork q10 11 (Tropic.fork q10 10 (fun h => q14) fun h => d * 0) (Tropic.fork q10 12 (fun h => d) fun h => q5)))) (Tropic.fork q10 20
       (Tropic.fork q10 16 (Tropic.fork q10 14 (fun h => q4) (Tropic.fork q10 15 (fun h => Tropic.Op.neg q10 q5) fun h => Tropic.Step.zero q10)) (Tropic.fork q10 18 (Tropic.fork q10 17 (fun h => Tropic.Op.sub q10 q6 (Tropic.Op.neg q10 q5))
       fun h => q6) (Tropic.fork q10 19 (fun h => q7) fun h => d * (0 - 0)))) (Tropic.fork q10 23 (Tropic.fork q10 21 (fun h => q15) (Tropic.fork q10 22 (fun h => Tropic.Op.sub q10 q6 q5) fun h => q16)) (Tropic.fork q10 25
       (Tropic.fork q10 24 (fun h => min q2 (t + d)) fun h => q3) (Tropic.fork q10 26 (fun h => t + d) fun h => Tropic.Op.sub q10 (t + d) (min q2 (t + d)))))) }
     have q18 := Tropic.spot_intro q10 q17 4 (min q2 t) 21 rfl rfl
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q17 3 q12 21 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q10 q17 2 q2 21 rfl rfl) (Tropic.Op.subRow q10 q2 (min q2 t))
     have q20 := Tropic.spot_intro q10 q17 24 (min q2 (t + d)) 21 rfl rfl
     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q17 25 q3 21 rfl rfl) _ _ q18 _ _ q20 (Tropic.Op.subRow q10 (min q2 (t + d)) (min q2 t))
     have q22 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzNeg _ _ _ q21)
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 _ _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 23 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 24 _ 21 rfl rfl) q2 _ (@Tropic.spot_intro q10 _ 2 q2 21 rfl rfl)
       (@Tropic.Op.subRow q10 q2 _))) _ q22
     have q26 := Tropic.Op.flipMul q10 d (Tropic.Step.zero q10) (d * 0) rfl
     have q27 := Tropic.Op.scaleMul _ _ _ _ _ _ q26 (Tropic.Op.zeroRow q10)
     have q28 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q17 11 (d * 0) 21 rfl rfl) _ _ (Tropic.spot_intro q10 q17 12 d 21 rfl rfl) _ _ q27
     have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 q5 _ (@Tropic.spot_intro q10 q17 13 q5 21 rfl rfl) q4 _ (@Tropic.spot_intro q10 q17 14 q4 21 rfl rfl) _ _
       (Tropic.spot_intro q10 q17 11 (d * 0) 21 rfl rfl) (@Tropic.Op.subRow q10 _ q4)))
     have q30 := Tropic.spot_intro q10 q17 20 (d * (0 - 0)) 21 rfl rfl
     have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q17 19 q7 21 rfl rfl) _ _ q30 _ _ q30 (Tropic.Op.subRow q10 (d * (0 - 0)) (d * (0 - 0)))
     have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 q15 _ (Tropic.spot_intro q10 q17 21 q15 21 rfl rfl) q7 _ (Tropic.spot_intro q10 q17 19 q7 21 rfl rfl) q6 _
       (@Tropic.spot_intro q10 q17 18 q6 21 rfl rfl) (@Tropic.Op.subRow q10 q6 q7)))
     have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 22 _ 21 rfl rfl) q5 _ (@Tropic.spot_intro q10 q17 13 q5 21 rfl rfl) q6 _ (@Tropic.spot_intro q10 q17 18 q6 21 rfl rfl)
       (@Tropic.Op.subRow q10 q6 q5)) _ q32
     have q34 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q33)
     have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q17 13 q5 21 rfl rfl) _ _ (Tropic.spot_intro q10 q17 14 q4 21 rfl rfl) _ _ (Tropic.spot_intro q10 q17 11 (d * 0) 21 rfl rfl) (Tropic.Op.subRow q10 (d * 0) q4)
     have q40 := Tropic.Lin.rzPlus _ _ _ q39 _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 15 _ 21 rfl rfl) q5 _ (Tropic.spot_intro q10 q17 13 q5 21 rfl rfl) _ _
       (@Tropic.spot_intro q10 q17 16 _ 21 rfl rfl) (@Tropic.Op.negRow q10 q5)))
     have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q28 _ q40) _ (@Tropic.Lin.rzPlus q10 q17 _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 17 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q10 q17 15 _ 21 rfl rfl) q6 _
       (@Tropic.spot_intro q10 q17 18 q6 21 rfl rfl) (@Tropic.Op.subRow q10 q6 _)) _ q32)
     have q42 := Tropic.spot_intro q10 q17 16 (Tropic.Step.zero q10) 21 rfl rfl
     have q43 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q10)
     have q44 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ q42 (Tropic.Step.of_zero _ _ true q43)
     have q45 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) q44
     have q68 := Tropic.spot_intro q10 q17 0 (Tropic.Op.sub q10 q2 a) 21 rfl rfl
     have q69 := Tropic.Lin.radd _ _ _ _ q68 _ _ (Tropic.spot_intro q10 q17 1 a 21 rfl rfl) _ _ (Tropic.spot_intro q10 q17 2 q2 21 rfl rfl) (Tropic.Op.subRow q10 q2 a)
     have q70 := Tropic.Lin.rzPlus _ _ _ q69 _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 t _ (@Tropic.spot_intro q10 q17 6 t 21 rfl rfl) d _ (Tropic.spot_intro q10 q17 12 d 21 rfl rfl) _ _
       (@Tropic.spot_intro q10 q17 26 _ 21 rfl rfl) rfl))
     have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 q16 _ (Tropic.spot_intro q10 q17 23 q16 21 rfl rfl) _ _ q20 q2 _ (Tropic.spot_intro q10 q17 2 q2 21 rfl rfl) (@Tropic.Op.subRow q10 q2 _))) _
       (@Tropic.Lin.rzPlus q10 q17 _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 27 _ 21 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q10 q17 26 _ 21 rfl rfl) (@Tropic.Op.subRow q10 _ _)) _ (@Tropic.Lin.radd q10 q17 _ _
       (@Tropic.spot_intro q10 q17 7 _ 21 rfl rfl) t _ (@Tropic.spot_intro q10 q17 6 t 21 rfl rfl) a _ (Tropic.spot_intro q10 q17 1 a 21 rfl rfl) (@Tropic.Op.subRow q10 a t)))
     have q72 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q70 _ q71)
     have q73 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q10 q17 12 d 21 rfl rfl) n
     have q74 := Tropic.Lin.plus _ _ _ _ _ q72 (Tropic.Pack.spot (Nat.pow 21 12)) q73
     have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q17 8 q13 21 rfl rfl) _ _ (Tropic.spot_intro q10 q17 9 z 21 rfl rfl) _ _ (Tropic.spot_intro q10 q17 2 q2 21 rfl rfl) (Tropic.Op.subRow q10 q2 z)
     have q77 := Tropic.Lin.rzPlus _ _ _ q76 _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 t _ (@Tropic.spot_intro q10 q17 6 t 21 rfl rfl) d _ (Tropic.spot_intro q10 q17 12 d 21 rfl rfl) _ _
       (@Tropic.spot_intro q10 q17 26 _ 21 rfl rfl) rfl))
     have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 27 _ 21 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q10 q17 26 _ 21 rfl rfl) (@Tropic.Op.subRow q10 _ _)) _ (@Tropic.Lin.rzNeg q10 q17 _
       (@Tropic.Lin.radd q10 q17 q14 _ (@Tropic.spot_intro q10 q17 10 q14 21 rfl rfl) z _ (Tropic.spot_intro q10 q17 9 z 21 rfl rfl) t _ (@Tropic.spot_intro q10 q17 6 t 21 rfl rfl) (@Tropic.Op.subRow q10 t z)))
     have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 q16 _ (Tropic.spot_intro q10 q17 23 q16 21 rfl rfl) _ _ q20 q2 _ (Tropic.spot_intro q10 q17 2 q2 21 rfl rfl)
       (@Tropic.Op.subRow q10 q2 _))) _ q78
     have q80 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q77 _ q79)
     have q81 := Tropic.Lin.plus _ _ _ _ _ q80 (Tropic.Pack.spot (Nat.pow 21 12)) q73
     have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 5 _ 21 rfl rfl) _ _ q18 t _ (@Tropic.spot_intro q10 q17 6 t 21 rfl rfl) (@Tropic.Op.subRow q10 t _)) _ (@Tropic.Lin.rzNeg q10 q17 _
       (@Tropic.Lin.radd q10 q17 q14 _ (Tropic.spot_intro q10 q17 10 q14 21 rfl rfl) z _ (Tropic.spot_intro q10 q17 9 z 21 rfl rfl) t _ (@Tropic.spot_intro q10 q17 6 t 21 rfl rfl) (@Tropic.Op.subRow q10 t z)))
     have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q17 _ q76 _ (@Tropic.Lin.rzNeg q10 q17 _ q19)) _ q88
     have q93 := fun (q91 : Tropic.Good q10 false false q14) => have q92 := (@Iff.mpr _ (Tropic.Good q10 true true q14) (Tropic.Op.leSub q10 t z) (Tropic.Step.of_zero _ _ true q91) :); (Iff.mp (Iff.refl (¬t ≤ z)) qi1 q92 :)
     have q97 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q10 q17 3 q12 21 rfl rfl) (Tropic.Op.minX q10 q2 t)
     have q102 := fun (q100 : Tropic.Good q10 true true q14) => Iff.mp (Iff.refl (¬t ≤ z)) qi1 (@Iff.mpr _ _ (Tropic.Op.leSub q10 t z) q100)
     have q119 := fun (q117 : ¬Tropic.Good q10 true false q14) => Iff.mp (Iff.refl (¬t ≤ z)) qi1 (@Iff.mpr _ _ (Tropic.Op.leSub q10 t z) (@Tropic.Step.sign_cover q10 q14 q117))
     have q120 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q10 q17 10 q14 21 rfl rfl) (Classical.byContradiction q119)
     have q130 := Tropic.spot_intro q10 q17 7 (Tropic.Op.sub q10 a t) 21 rfl rfl
     have q131 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 a t)) (Tropic.Op.leSub q10 a t) p
     have q132 := Tropic.spot_intro q10 q17 27 (Tropic.Op.sub q10 (t + d) (min q2 (t + d))) 21 rfl rfl
     have q150 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q17 _ q69 _ (@Tropic.Lin.rzNeg q10 q17 _ q19)) _ (@Tropic.Lin.rzPlus q10 q17 _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 5 _ 21 rfl rfl) _ _ q18 t _
       (@Tropic.spot_intro q10 q17 6 t 21 rfl rfl) (@Tropic.Op.subRow q10 t _)) _ (@Tropic.Lin.radd q10 q17 _ _ q130 t _ (@Tropic.spot_intro q10 q17 6 t 21 rfl rfl) a _ (Tropic.spot_intro q10 q17 1 a 21 rfl rfl)
       (@Tropic.Op.subRow q10 a t)))
     have q152 := Tropic.spot_intro q10 q17 5 (Tropic.Op.sub q10 t (min q2 t)) 21 rfl rfl
     have q160 := fun (q1 : ¬q6 ≤ q7) => have q54 := (fun (q52 : Tropic.Good q10 true true q15) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q6 q7) q52) :); have q59 := (fun (q57 : Tropic.Good q10 false false q15) => have q58 := (@Iff.mpr _
       (Tropic.Good q10 true true q15) (Tropic.Op.leSub q10 q6 q7) (Tropic.Step.of_zero _ _ true q57) :); (q1 q58 :) :); have q66 := (fun (q25 : Tropic.Good q10 false false q3) => have q35 := (Tropic.Step.of_zero q10 q4 false
       (Tropic.Step.prod_left q10 q3 x q4 rfl q25) :); have q36 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q10 q17 14 q4 21 rfl rfl) q35 :); have q47 := (Tropic.Step.of_zero q10 q4 true
       (Tropic.Step.prod_left q10 q3 x q4 rfl q25) :); have q48 := (fun (q46 : Tropic.Promo q10 true q15 q4) => Tropic.Step.promo_sign _ _ _ _ q46 q47 :); have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q10 q17 14 q4 21 rfl rfl) q48 :); have q56 := (fun (q38 : ¬Tropic.Cmp q10 q11 q15 (Tropic.Op.sub q10 q6 (Tropic.Op.neg q10 q5))) => have q50 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (@Tropic.spot_intro q10 q17 17 _ 21 rfl rfl) q38 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) q50 :);
       (Tropic.Lin.finish q10 q17 true q15 true (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.spot_intro q10 q17 21 q15 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 21 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 12)) 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot
       (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 17)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.Pack.spot (Nat.pow 21 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 21 21)) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q51) 0 (@Tropic.checked q10 q17 _ 21 rfl rfl) q54 :) :); have q61 := (fun (q37 : ¬Tropic.Good q10 false false
       (Tropic.Op.sub q10 q6 q5)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q59 (@Tropic.Op.maxComp q10 q5 _ q37) :); have q62 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q61) :);
       have q63 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q10 q17 22 _ 21 rfl rfl) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 14)) q36 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 22))) q63 :); (Tropic.Lin.finish q10 q17 true q15 true (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.spot_intro q10 q17 21 q15 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 12)) 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 22)) (Tropic.Pack.spot
       (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.Pack.spot (Nat.pow 21 20))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18)))))))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 22))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q64) 0 (@Tropic.checked q10 q17 _ 21 rfl rfl) q54 :) :); have q128 := (fun
       (q75 : Tropic.Good q10 false false q13) => have q82 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q10 q17 8 q13 21 rfl rfl) (Tropic.Step.of_zero _ _ true q75) :); have q94 := (fun (q90 : Tropic.Cmp q10 q11 q14 q13) =>
       Tropic.Step.cmp_link _ _ _ _ q90 q93 q75 :); have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q17 8 q13 21 rfl rfl) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q89)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q95 :); have q104 := (fun (q87 : ¬Tropic.Cmp q10 q11 q14 (Tropic.Op.sub q10 t (min q2 t))) => have q98 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (@Tropic.spot_intro q10 q17 5 _ 21 rfl rfl) q87 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 3)) q97 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q98 :); (Tropic.Lin.finish q10 q17 true q14 true
       (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q10 q17 10 q14 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
       (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q99) 0 (@Tropic.checked q10 q17 _ 21 rfl rfl) q102 :) :); have q106 := (fun
       (q86 : ¬Tropic.Good q10 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q93 (Tropic.Op.minComp q10 q2 t q86) :); have q108 := (fun (q85 : Tropic.Cmp q10 q11 q3 q12) =>
       Tropic.Step.cmp_link _ _ _ _ q85 q66 (Classical.byContradiction q106) :); have q109 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q17 3 q12 21 rfl rfl) q108 :); have q113 := (fun
       (q83 : ¬Tropic.Cmp q10 q11 q3 q16) => have q84 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q17 23 q16 21 rfl rfl) q83 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 23)) q84
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q23) _ q110 :); (Tropic.Lin.finish q10 q17 false q3 true (Tropic.Pack.spot (Nat.pow 21 25))
       (Tropic.spot_intro q10 q17 25 q3 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 23)) (Tropic.Pack.spot (Nat.pow 21 24))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 25)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 24))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 23))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) q111 0 (@Tropic.checked q10 q17 _ 21 rfl rfl) q66 :) :); have q114 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q66 :);
       have q115 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q10 q2 (t + d) q114) :); have q116 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q10 q17 27 _ 21 rfl rfl) q115 :); have q121 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 27))) q116 (Tropic.Pack.spot (Nat.pow 21 10)) q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q82 _ q121 :); have q126 := (fun
       (q123 : Tropic.Good q10 true true q16) => have q124 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q10 q2 (t + d)) q123 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q66 q124 :) :);
       (Tropic.Lin.finish q10 q17 true q16 true (Tropic.Pack.spot (Nat.pow 21 23)) (Tropic.spot_intro q10 q17 23 q16 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot
       (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 26)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 23)) (Tropic.Pack.spot (Nat.pow 21 24)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 27)) (Tropic.Pack.spot (Nat.pow 21 24))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))))) (Tropic.Pack.spot
       (Nat.pow 21 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 27))) (Tropic.Pack.spot (Nat.pow 21 10)))))
       (Tropic.Lin.plus _ _ _ _ _ q81 _ q122) 0 (@Tropic.checked q10 q17 _ 21 rfl rfl) q126 :) :); have q129 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q10 z a q128) :); have q140 := (fun (q67 : ¬Tropic.Good q10 false false q16) =>
       have q133 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q10 q2 (t + d) q67) :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 27))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q132 q133)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q130 q131) :); have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))
       (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q68 q129) _ q134 :); have q138 := (fun (q136 : Tropic.Good q10 true true q16) => have q137 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q10 q2 (t + d)) q136 :); (q67 q137 :) :);
       (Tropic.Lin.finish q10 q17 true q16 true (Tropic.Pack.spot (Nat.pow 21 23)) (Tropic.spot_intro q10 q17 23 q16 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot
       (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 26)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 23)) (Tropic.Pack.spot (Nat.pow 21 24)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 27)) (Tropic.Pack.spot (Nat.pow 21 24))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))))) (Tropic.Pack.spot (Nat.pow 21 12)))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))
       (Tropic.Lin.plus _ _ _ _ _ q74 _ q135) 0 (@Tropic.checked q10 q17 _ 21 rfl rfl) q138 :) :); have q142 := (fun (q24 : Tropic.Cmp q10 q11 q3 q16) => Tropic.Step.cmp_link _ _ _ _ q24 q66 (Classical.byContradiction q140) :);
       have q143 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q17 23 q16 21 rfl rfl) q142 :); have q148 := (fun (q8 : ¬Tropic.Cmp q10 q11 q3 q12) => have q144 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q10 q17 3 q12 21 rfl rfl) q8 :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 23)) q143 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q144 :); have q146 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ false q3 _ q23) _ q145 :); (Tropic.Lin.finish q10 q17 false q3 true (Tropic.Pack.spot (Nat.pow 21 25)) (@Tropic.spot_intro q10 _ 25 q3 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 23)) (Tropic.Pack.spot (Nat.pow 21 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 25)) (Tropic.Pack.spot (Nat.pow 21 4)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 24))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) q146 0 (@Tropic.checked q10 q17 _ 21 rfl rfl) q66 :) :);
       have q151 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q150) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q68 q129) :); have q153 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q148) q66 :); have q154 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q10 q2 t q153) :); have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))
       (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q152 q154) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q130 q131) :); have q157 := (fun (q149 : ¬Tropic.Good q10 true true q12) =>
       Tropic.Lin.finish q10 q17 true q12 true (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q10 q17 3 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
       (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Lin.plus _ _ _ _ _ q151 _ q155) 0 (@Tropic.checked q10 q17 _ 21 rfl rfl) q149 :);
       have q158 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q10 q2 t) (Classical.byContradiction q157) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q148) q66 q158 :)
     exact Classical.byContradiction q160)

end Flag

namespace Bins
variable (g : Bins G) (X Z : V.Flag)

theorem moments :
    |g.ht * ravg (fun p => Scale.sum (fun i => X.moment (g.part p Z i).lo)) -
      (X.pair (g.trim Z) - G.res g.a * X.tr)| ≤ g.err * X.d₁ 0 := by
  have m (t : ℝˢ) : G.Mod (max g.a (min t g.b)) := by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := max g.a (min t (b g))
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       let q6 := Tropic.Step.one q5
                                                       have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                       let q10 := Tropic.Op.sub q5 q2 g.a
                                                       let q11 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => b g) fun h => q10))
                                                                                          (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 (b g) (min t (b g))) fun h => min t (b g)) (Tropic.fork q5 6 (fun h => g.a) fun h =>
                                                         Tropic.Op.sub q5 q2 (min t (b g)))) }
                                                       have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 6 g.a 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl)
                                                         (Tropic.Op.subRow q5 q2 g.a)
                                                       have q13 := Tropic.spot_intro q5 q11 5 (min t (b g)) 15 rfl rfl
                                                       have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q11 7 _ 15 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2 (min t (b g)))
                                                       have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q14
                                                       have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 15 rfl rfl) _ _
                                                         (@Tropic.spot_intro q5 _ 2 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q15
                                                       let q19 := Tropic.Step.two q5
                                                       have q30 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                                                         (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.swap
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 1))) 15 rfl rfl
                                                       have q40 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q5 q11 4 _ 15 rfl rfl) (Tropic.Op.minY q5 t (b g))
                                                       have q41 := Tropic.spot_intro q5 q11 7 (Tropic.Op.sub q5 q2 (min t (b g))) 15 rfl rfl
                                                       have q54 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                                       have q56 := fun (q1 : ¬Scale.Mod G q2) => have q24 := (fun (q18 : Tropic.Cmp q5 q19 q2 g.a) => have q20 := (Tropic.Step.cmp_link _ _ _ _ q18 (Tropic.Step.cmp_z q5
                                                         (Scale.v G) q2 q6 q1) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 6 g.a 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) (@ma G g) q20
                                                         (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 6 g.a 15 rfl rfl) q18
                                                         (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) _ _
                                                         (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q21 _ q22) (@Tropic.checked q5 q11 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :) :);
                                                         have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 6 g.a 15 rfl rfl) q24 :); have q32 := (fun (q25 : ¬Tropic.Cmp q5 q19 q2 q10) =>
                                                         have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 3 q10 15 rfl rfl) q25 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q26
                                                         (Tropic.Pack.spot (Nat.pow 15 3)) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q2 _ (Tropic.Lin.rzNeg _ _ _ q12)) _ q28 :);
                                                         (Tropic.Lin.finish q5 q11 false q2 false (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 3)))) q29 0 q30 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
                                                         (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q36 := (fun (q17 : Tropic.Promo q5 false q10 g.a) => have q34 := (Tropic.Step.cmp_link _ q19 _ _
                                                         (Tropic.Step.promo_cmp _ _ _ _ q17) q33 :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 6 g.a 15 rfl rfl) _ _
                                                         (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) q24 q34 _ (@Tropic.Mag.plus q5 q11 q19 _ (@Tropic.Mag.weak q5 q11 q19 q19 q2 _ (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) q10 _
                                                         (Tropic.spot_intro q5 q11 3 q10 15 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.rootMark q5 q19)) _
                                                         (@Tropic.Mag.weak q5 q11 q19 q19 q10 _ (Tropic.spot_intro q5 q11 3 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 6 g.a 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q17) q33
                                                         (@Tropic.Mag.rootMark q5 q19))) (@Tropic.checked q5 q11 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :); have q37 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                         (Tropic.spot_intro q5 q11 6 g.a 15 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q16) (Tropic.Pack.spot (Nat.pow 15 6)) q37 :);
                                                         have q42 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q5 g.a (min t (b g)) q33) :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q40 (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q41 q42) :); have q48 := (fun (q45 : Tropic.Good q5 true true q10) => have q46 := (Tropic.Step.sign_zero _ _
                                                         (Tropic.Op.maxX q5 g.a (min t (b g))) q45 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) q46 :) :); have q50 := (fun
                                                         (q9 : ¬Tropic.Promo q5 true q10 (b g)) => have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 (b g) 15 rfl rfl) q9 :); have q44 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q39 _ q43 :); (Tropic.Lin.finish q5 q11 true q10 true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q5 _ 3 q10 15 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                                                         (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q44) 0 (@Tropic.checked q5 q11 _ 15 rfl rfl) q48 :) :);
                                                         have q51 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 (b g) 15 rfl rfl) _ _
                                                         (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) (@mb G g) (Tropic.Step.cmp_link _ q19 _ _ q51 q33) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _
                                                         (@Tropic.Mag.plus q5 q11 _ _ (@Tropic.Mag.weak q5 q11 _ q19 q2 _ (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q11 3 q10 15 rfl rfl)
                                                         (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q11 _ q19 q10 _
                                                         (Tropic.spot_intro q5 q11 3 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 (b g) 15 rfl rfl) q51 q33 (Tropic.Mag.twoMark q5 (Scale.v G)))) :);
                                                         have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 15 rfl rfl) q1 q8 _ q53 q54 :);
                                                         (Tropic.Mag.finish _ _ q55 :)
                                                       exact Classical.byContradiction q56)
  let F t := X.pair (Z.clamp g.a _ g.ma (m t))
  have q (t : ℝˢ) (l : g.a ≤ t) (h : t ≤ g.b) (mt : G.Mod t) :
      F t = X.pair (Z.clamp g.a t g.ma mt) := by
    unfold F
    simp only [min_eq_left h,max_eq_right l]
  have qa : F g.a = G.res g.a * X.tr := by
    unfold F
    rw [show Z.clamp g.a _ g.ma (m g.a) = V.const g.a g.ma by
      (suffices qqq0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → min (max x g.a) (max g.a (min g.a (b g))) = g.a from (by
          set_option backward.isDefEq.respectTransparency false in
          have qq1 := Stage.Eval.clamp (@Stage.Eval.x G κ C V Z Z (stageOf Z Z)) _ _ (@ma G g) (m g.a)
          have qq2 := @Stage.Eval.const _ κ C V Z Z (stageOf Z Z) _ (@ma G g)
          exact Stage.finish _ (Stage.Two.goal (Stage.Eval.eq_iff qq1 qq2)) qqq0)); intros; 
                         (set_option backward.isDefEq.respectTransparency false in
                          rename_i qqi1 _ _ _
                          let qq2 := max g.a (min g.a (b g))
                          let qq3 := min (max qqi1 g.a) qq2
                          have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                          let qq7 := Tropic.Step.two qq6
                          let qq8 := Tropic.Op.sub qq6 (max qqi1 g.a) g.a
                          let qq9 := Tropic.Op.sub qq6 (max qqi1 g.a) qq3
                          let qq10 := Tropic.Op.sub qq6 qq2 g.a
                          let qq11 := Tropic.Op.sub qq6 qq3 g.a
                          let qq12 : (Tropic.Basis qq6) := { base := 17, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq8) (Tropic.fork qq6 1 (fun h => g.a) fun h => max qqi1 g.a)) (Tropic.fork qq6 3 (fun h =>
                                                               qq10) (Tropic.fork qq6 4 (fun h => qq2) fun h => qq9))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq3) (Tropic.fork qq6 7 (fun h => Tropic.Op.sub qq6 qq2 qq3) fun h =>
                            qq11)) (Tropic.fork qq6 9 (fun h => Tropic.Op.sub qq6 g.a (min g.a (b g))) (Tropic.fork qq6 10 (fun h => min g.a (b g)) fun h => Tropic.Op.sub qq6 qq2 (min g.a (b g))))) }
                          have qq13 := Tropic.spot_intro qq6 qq12 2 (max qqi1 g.a) 17 rfl rfl
                          have qq14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq12 0 qq8 17 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 1 g.a 17 rfl rfl) _ _ qq13 (Tropic.Op.subRow qq6 (max qqi1 g.a) g.a)
                          have qq15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq12 3 qq10 17 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 1 g.a 17 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 4 qq2 17 rfl rfl) (Tropic.Op.subRow qq6 qq2 g.a)
                          have qq16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq14) _ qq15
                          have qq17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq12 5 qq9 17 rfl rfl) _ _ (Tropic.spot_intro qq6 qq12 6 qq3 17 rfl rfl) _ _ qq13 (Tropic.Op.subRow qq6 (max qqi1 g.a) qq3)
                          have qq18 := Tropic.Lin.rzPlus _ _ _ qq17 _ (@Tropic.Lin.rzNeg qq6 qq12 _ (@Tropic.Lin.radd qq6 qq12 _ _ (@Tropic.spot_intro qq6 qq12 7 _ 17 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq12 6 qq3 17 rfl rfl) qq2 _
                            (Tropic.spot_intro qq6 qq12 4 qq2 17 rfl rfl) (@Tropic.Op.subRow qq6 qq2 qq3)))
                          have qq19 := Tropic.Lin.ofZero _ _ true qq8 _ (Tropic.Lin.rzPlus _ _ _ qq16 _ qq18)
                          have qq22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq12 _ qq17) _ (@Tropic.Lin.rzNeg qq6 qq12 _ (@Tropic.Lin.radd qq6 qq12 qq11 _ (Tropic.spot_intro qq6 qq12 8 qq11 17 rfl rfl) _ _
                            (Tropic.spot_intro qq6 qq12 1 g.a 17 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq12 6 qq3 17 rfl rfl) (@Tropic.Op.subRow qq6 qq3 _)))
                          have qq23 := Tropic.Lin.ofZero _ _ false qq11 _ (Tropic.Lin.rzPlus _ _ _ qq14 _ qq22)
                          have qq31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq12 _ (@Tropic.Lin.radd qq6 qq12 _ _ (@Tropic.spot_intro qq6 qq12 7 _ 17 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq12 6 qq3 17 rfl rfl) qq2 _
                            (Tropic.spot_intro qq6 qq12 4 qq2 17 rfl rfl) (@Tropic.Op.subRow qq6 qq2 qq3))) _ (@Tropic.Lin.rzNeg qq6 qq12 _ (@Tropic.Lin.radd qq6 qq12 qq11 _ (Tropic.spot_intro qq6 qq12 8 qq11 17 rfl rfl) _ _
                            (Tropic.spot_intro qq6 qq12 1 g.a 17 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq12 6 qq3 17 rfl rfl) (@Tropic.Op.subRow qq6 qq3 _)))
                          have qq32 := Tropic.Lin.ofZero _ _ false qq11 _ (Tropic.Lin.rzPlus _ _ _ qq15 _ qq31)
                          have qq34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq12 _ (@Tropic.Lin.radd qq6 qq12 _ _ (@Tropic.spot_intro qq6 qq12 9 _ 17 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq12 10 _ 17 rfl rfl) _ _
                            (Tropic.spot_intro qq6 qq12 1 g.a 17 rfl rfl) (@Tropic.Op.subRow qq6 _ _))) _ (@Tropic.Lin.rzPlus qq6 qq12 _ (@Tropic.Lin.rzNeg qq6 qq12 _ qq15) _ (@Tropic.Lin.radd qq6 qq12 _ _
                            (@Tropic.spot_intro qq6 qq12 11 _ 17 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq12 10 _ 17 rfl rfl) qq2 _ (Tropic.spot_intro qq6 qq12 4 qq2 17 rfl rfl) (@Tropic.Op.subRow qq6 qq2 _)))
                          have qq35 := Tropic.Lin.ofGood _ _ true qq10 false _ _ (@Tropic.spot_intro qq6 qq12 9 _ 17 rfl rfl) (Tropic.Op.minX qq6 g.a (b g))
                          have qq36 := Tropic.spot_intro qq6 qq12 11 (Tropic.Op.sub qq6 qq2 (min g.a (b g))) 17 rfl rfl
                          have qq44 := fun (qq33 : ¬Tropic.Good qq6 false false qq10) => have qq37 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp qq6 g.a (min g.a (b g)) qq33) :); have qq38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                            (Nat.pow 17 9)) qq35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ qq36 qq37) :); have qq39 := (Tropic.Lin.plus _ _ _ _ _
                            (Tropic.Lin.ofZero _ _ true qq10 _ qq34) _ qq38 :); have qq42 := (fun (qq40 : Tropic.Good qq6 true true qq10) => have qq41 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX qq6 g.a (min g.a (b g))) qq40 :);
                            (qq33 qq41 :) :); (Tropic.Lin.finish qq6 qq12 true qq10 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro qq6 qq12 3 qq10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))))) qq39 0 (@Tropic.checked qq6 qq12 _ 17 rfl rfl) qq42 :)
                          have qq45 := Tropic.Lin.ofGood _ _ false qq11 true _ _ (Tropic.spot_intro qq6 qq12 3 qq10 17 rfl rfl) (Classical.byContradiction qq44)
                          have qq64 := Tropic.Lin.ofGood _ _ true qq8 false _ _ (@Tropic.spot_intro qq6 qq12 7 _ 17 rfl rfl) (Tropic.Op.minY qq6 (max qqi1 g.a) qq2)
                          have qq73 := fun (qq1 : ¬qq3 = g.a) => have qq28 := (fun (qq26 : Tropic.Good qq6 false false qq11) => qq1 (@Iff.mpr _ _ (@Tropic.Op.eqSub qq6 qq3 _) qq26) :); have qq49 := (fun (qq30 : ¬Tropic.Cmp qq6 qq7 qq11
                            (Tropic.Op.sub qq6 qq2 qq3)) => have qq46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro qq6 qq12 7 _ 17 rfl rfl) qq30 :); have qq47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 17 3))) qq45 (Tropic.Pack.spot (Nat.pow 17 7)) qq46 :); (Tropic.Lin.finish qq6 qq12 false qq11 true (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro qq6 qq12 8 qq11 17 rfl rfl)
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus
                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Lin.plus _ _ _ _ _ qq32 _ qq47) 0 (@Tropic.checked qq6 qq12 _ 17 rfl rfl) qq28 :) :); have qq51 := (fun
                            (qq29 : ¬Tropic.Good qq6 false false qq9) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq49) qq28 (Tropic.Op.minComp _ _ _ qq29) :); have qq53 := (fun (qq25 : Tropic.Cmp qq6 qq7 qq11 qq9) =>
                            Tropic.Step.cmp_link _ _ _ _ qq25 qq28 (Classical.byContradiction qq51) :); have qq54 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq12 5 qq9 17 rfl rfl) qq53 :); have qq57 := (fun
                            (qq21 : ¬Tropic.Cmp qq6 qq7 qq11 qq8) => have qq24 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq12 0 qq8 17 rfl rfl) qq21 :); have qq55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 17 0))) qq24 (Tropic.Pack.spot (Nat.pow 17 5)) qq54 :); (Tropic.Lin.finish qq6 qq12 false qq11 true (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro qq6 qq12 8 qq11 17 rfl rfl)
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus
                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Lin.plus _ _ _ _ _ qq23 _ qq55) 0 (@Tropic.checked qq6 qq12 _ 17 rfl rfl) qq28 :) :); have qq58 := (Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction qq57) qq28 :); have qq60 := (fun (qq20 : Tropic.Cmp qq6 qq7 qq8 qq10) => Tropic.Step.cmp_link _ _ _ _ qq20 qq58 (Classical.byContradiction qq44) :);
                            have qq61 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq12 3 qq10 17 rfl rfl) qq60 :); have qq62 := (Tropic.Lin.plus _ _ _ _ _ qq19 (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 17 3))) qq61 :); have qq69 := (fun (qq66 : Tropic.Good qq6 true true qq8) => have qq67 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY qq6 qqi1 g.a) qq66 :); (Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction qq57) qq28 qq67 :) :); have qq71 := (fun (qq4 : ¬Tropic.Cmp qq6 qq7 qq8 qq9) => have qq63 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                            (Tropic.spot_intro qq6 qq12 5 qq9 17 rfl rfl) qq4 :); have qq65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) qq63 (Tropic.Pack.spot (Nat.pow 17 7)) qq64 :);
                            (Tropic.Lin.finish qq6 qq12 true qq8 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro qq6 _ 0 qq8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
                            (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.spot
                            (Nat.pow 17 7)))) (Tropic.Lin.plus _ _ _ _ _ qq62 _ qq65) 0 (@Tropic.checked qq6 qq12 _ 17 rfl rfl) qq69 :) :);
                            (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq71) qq58 (Classical.byContradiction qq51) :)
                          exact Classical.byContradiction qq73), Flag.pair_const]
  have qb : F g.b = X.pair (g.trim Z) := by
    unfold F
    rw [show Z.clamp g.a _ g.ma (m g.b) = Z.clamp g.a g.b g.ma g.mb by
      (suffices qqq0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → min (max x g.a) (max g.a (min (b g) (b g))) = min (max x g.a) (b g) from (by
          set_option backward.isDefEq.respectTransparency false in
          have qq1 := Stage.Eval.clamp (@Stage.Eval.x G κ C V Z Z (stageOf Z Z)) _ _ (@ma G g) (m (b g))
          have qq2 := Stage.Eval.clamp (@Stage.Eval.x G κ C V Z Z (stageOf Z Z)) _ _ (@ma G g) (@mb G g)
          exact Stage.finish _ (Stage.Two.goal (Stage.Eval.eq_iff qq1 qq2)) qqq0)); intros; 
                         (set_option backward.isDefEq.respectTransparency false in
                          rename_i qqi1 _ _ _
                          let qq2 := max qqi1 g.a
                          let qq3 := max g.a (min (b g) (b g))
                          let qq4 := min qq2 qq3
                          let qq5 := min qq2 (b g)
                          have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                          let qq8 := Tropic.Op.sub qq7 qq3 (min (b g) (b g))
                          let qq9 := Tropic.Op.sub qq7 qq2 qq4
                          let qq10 := Tropic.Op.sub qq7 qq3 qq4
                          let qq11 := Tropic.Op.sub qq7 qq2 qq5
                          let qq12 := Tropic.Op.sub qq7 (b g) qq5
                          let qq13 := Tropic.Op.sub qq7 qq4 qq5
                          let qq14 : (Tropic.Basis qq7) := { base := 25, env := Tropic.fork qq7 7 (Tropic.fork qq7 3 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => Tropic.Op.sub qq7 (b g) (min (b g) (b g))) fun h => min (b g) (b g))
                                                               (Tropic.fork qq7 2 (fun h => b g) fun h => Tropic.Op.sub qq7 qq3 g.a)) (Tropic.fork qq7 5 (Tropic.fork qq7 4 (fun h => g.a) fun h => qq3) (Tropic.fork qq7 6 (fun h => qq8)
                                                               fun h => Tropic.Op.sub qq7 g.a (b g)))) (Tropic.fork qq7 11 (Tropic.fork qq7 9 (Tropic.fork qq7 8 (fun h => qq9) fun h => qq4) (Tropic.fork qq7 10 (fun h => qq2) fun h => qq10))
                            (Tropic.fork qq7 13 (Tropic.fork qq7 12 (fun h => qq11) fun h => qq5) (Tropic.fork qq7 14 (fun h => qq12) fun h => qq13))) }
                          have qq15 := Tropic.spot_intro qq7 qq14 1 (min (b g) (b g)) 25 rfl rfl
                          have qq16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq14 6 qq8 25 rfl rfl) _ _ qq15 _ _ (Tropic.spot_intro qq7 qq14 5 qq3 25 rfl rfl) (Tropic.Op.subRow qq7 qq3 (min (b g) (b g)))
                          have qq17 := Tropic.spot_intro qq7 qq14 7 (Tropic.Op.sub qq7 g.a (b g)) 25 rfl rfl
                          have qq18 := Tropic.Lin.radd _ _ _ _ qq17 _ _ (Tropic.spot_intro qq7 qq14 2 (b g) 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 4 g.a 25 rfl rfl) (Tropic.Op.subRow qq7 g.a (b g))
                          have qq19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq16) _ qq18
                          have qq20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq14 _ _ (@Tropic.spot_intro qq7 qq14 0 _ 25 rfl rfl) _ _ qq15 _ _ (Tropic.spot_intro qq7 qq14 2 (b g) 25 rfl rfl) (@Tropic.Op.subRow qq7 _ _)) _
                            (@Tropic.Lin.radd qq7 qq14 _ _ (@Tropic.spot_intro qq7 qq14 3 _ 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 4 g.a 25 rfl rfl) qq3 _ (Tropic.spot_intro qq7 qq14 5 qq3 25 rfl rfl) (@Tropic.Op.subRow qq7 qq3 _))
                          have qq21 := Tropic.Lin.ofZero _ _ true qq8 _ (Tropic.Lin.rzPlus _ _ _ qq20 _ qq19)
                          have qq23 := fun (qq22 : ¬Tropic.Good qq7 false false (Tropic.Op.sub qq7 (b g) (min (b g) (b g)))) => qq22 (Tropic.Op.minComp qq7 (b g) (b g) qq22)
                          have qq24 := Tropic.Step.of_zero _ _ true (Classical.byContradiction qq23)
                          have qq25 := Tropic.Lin.ofGood _ _ _ qq8 _ _ _ (@Tropic.spot_intro qq7 qq14 0 _ 25 rfl rfl) qq24
                          have qq26 := Tropic.Lin.plus _ _ _ _ _ qq21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) qq25
                          have qq28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq16) _ (@Tropic.Lin.rzNeg qq7 qq14 _ (@Tropic.Lin.radd qq7 qq14 qq9 _ (Tropic.spot_intro qq7 qq14 8 qq9 25 rfl rfl) qq4 _
                            (@Tropic.spot_intro qq7 qq14 9 qq4 25 rfl rfl) qq2 _ (@Tropic.spot_intro qq7 qq14 10 qq2 25 rfl rfl) (@Tropic.Op.subRow qq7 qq2 qq4)))
                          have qq29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq14 _ _ (@Tropic.spot_intro qq7 qq14 0 _ 25 rfl rfl) _ _ qq15 _ _ (Tropic.spot_intro qq7 qq14 2 (b g) 25 rfl rfl) (@Tropic.Op.subRow qq7 _ _)) _ qq28
                          have qq30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq14 11 qq10 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 9 qq4 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 5 qq3 25 rfl rfl)
                            (Tropic.Op.subRow qq7 qq3 qq4)
                          have qq31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq14 12 qq11 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 13 qq5 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 10 qq2 25 rfl rfl)
                            (Tropic.Op.subRow qq7 qq2 qq5)
                          have qq32 := Tropic.Lin.rzPlus _ _ _ qq31 _ (@Tropic.Lin.rzNeg qq7 qq14 _ (@Tropic.Lin.radd qq7 qq14 qq12 _ (@Tropic.spot_intro qq7 qq14 14 qq12 25 rfl rfl) qq5 _ (Tropic.spot_intro qq7 qq14 13 qq5 25 rfl rfl) _ _
                            (Tropic.spot_intro qq7 qq14 2 (b g) 25 rfl rfl) (@Tropic.Op.subRow qq7 _ qq5)))
                          have qq33 := Tropic.Lin.rzPlus _ _ _ qq29 _ (Tropic.Lin.rzPlus _ _ _ qq30 _ qq32)
                          have qq34 := Tropic.Lin.ofGood _ _ true qq9 false _ _ (Tropic.spot_intro qq7 qq14 6 qq8 25 rfl rfl) (Tropic.Op.maxY qq7 g.a (min (b g) (b g)))
                          have qq35 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (@Tropic.Lin.ofGood qq7 qq14 _ qq9 _ _ _ (@Tropic.spot_intro qq7 qq14 0 _ 25 rfl rfl) qq24) (Tropic.Pack.spot
                            (Nat.pow 25 6)) qq34
                          have qq36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq9 _ qq33) _ qq35
                          have qq38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq14 8 qq9 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 9 qq4 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 10 qq2 25 rfl rfl) (Tropic.Op.subRow qq7 qq2 qq4)
                          have qq39 := Tropic.Lin.rzPlus _ _ _ qq38 _ (@Tropic.Lin.rzPlus qq7 qq14 _ (@Tropic.Lin.rzNeg qq7 qq14 _ qq31) _ (@Tropic.Lin.radd qq7 qq14 qq13 _ (Tropic.spot_intro qq7 qq14 15 qq13 25 rfl rfl) qq5 _
                            (Tropic.spot_intro qq7 qq14 13 qq5 25 rfl rfl) qq4 _ (Tropic.spot_intro qq7 qq14 9 qq4 25 rfl rfl) (@Tropic.Op.subRow qq7 qq4 qq5)))
                          let qq45 := Tropic.Step.two qq7
                          have qq46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq14 _ (@Tropic.Lin.radd qq7 qq14 _ _ (@Tropic.spot_intro qq7 qq14 0 _ 25 rfl rfl) _ _ qq15 _ _ (Tropic.spot_intro qq7 qq14 2 (b g) 25 rfl rfl)
                            (@Tropic.Op.subRow qq7 _ _))) _ (@Tropic.Lin.rzPlus qq7 qq14 _ qq16 _ qq38)
                          have qq47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq14 _ qq30) _ (@Tropic.Lin.rzPlus qq7 qq14 _ (@Tropic.Lin.rzNeg qq7 qq14 _ qq31) _ (@Tropic.Lin.radd qq7 qq14 qq12 _
                            (@Tropic.spot_intro qq7 qq14 14 qq12 25 rfl rfl) qq5 _ (Tropic.spot_intro qq7 qq14 13 qq5 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 2 (b g) 25 rfl rfl) (@Tropic.Op.subRow qq7 _ qq5)))
                          have qq48 := Tropic.Lin.ofZero _ _ true qq10 _ (Tropic.Lin.rzPlus _ _ _ qq46 _ qq47)
                          have qq51 := Tropic.spot_intro qq7 qq14 0 (Tropic.Op.sub qq7 (b g) (min (b g) (b g))) 25 rfl rfl
                          have qq52 := Tropic.Step.of_zero _ _ false (Classical.byContradiction qq23)
                          have qq56 := Tropic.Lin.ofGood _ _ true qq10 false _ _ (Tropic.spot_intro qq7 qq14 12 qq11 25 rfl rfl) (Tropic.Op.minX qq7 qq2 (b g))
                          have qq80 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq14 15 qq13 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 13 qq5 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq14 9 qq4 25 rfl rfl)
                            (Tropic.Op.subRow qq7 qq4 qq5)
                          have qq81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq14 _ (@Tropic.Lin.radd qq7 qq14 qq12 _ (Tropic.spot_intro qq7 qq14 14 qq12 25 rfl rfl) qq5 _ (Tropic.spot_intro qq7 qq14 13 qq5 25 rfl rfl) _ _
                            (Tropic.spot_intro qq7 qq14 2 (b g) 25 rfl rfl) (@Tropic.Op.subRow qq7 _ qq5))) _ qq80
                          have qq82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq7 qq14 _ (@Tropic.Lin.radd qq7 qq14 _ _ qq51 _ _ qq15 _ _ (Tropic.spot_intro qq7 qq14 2 (b g) 25 rfl rfl) (@Tropic.Op.subRow qq7 _ _)) _
                            (Tropic.Lin.rzNeg _ _ _ qq16)) _ (Tropic.Lin.rzPlus _ _ _ qq30 _ qq81)
                          have qq83 := Tropic.Lin.ofGood _ _ false qq13 true _ _ qq51 (Classical.byContradiction qq23)
                          have qq84 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq13 _ qq82) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) qq83
                          have qq99 := Tropic.Lin.ofGood _ _ true qq9 false _ _ (Tropic.spot_intro qq7 qq14 14 qq12 25 rfl rfl) (Tropic.Op.minY qq7 qq2 (b g))
                          have qq114 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 g.a (b g))) (Tropic.Op.leSub qq7 g.a (b g)) (@ab G g)
                          have qq175 := fun (qq1 : ¬qq4 = qq5) => have qq73 := (fun (qq71 : Tropic.Good qq7 false false qq13) => qq1 (@Iff.mpr _ _ (@Tropic.Op.eqSub qq7 qq4 qq5) qq71) :); have qq111 := (fun
                            (qq27 : ¬Tropic.Good qq7 false false (Tropic.Op.sub qq7 qq3 g.a)) => have qq49 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp qq7 g.a (min (b g) (b g)) qq27) :);
                            have qq50 := (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (Tropic.spot_intro qq7 qq14 6 qq8 25 rfl rfl) qq49 :); have qq53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0))
                            (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ qq51 qq52) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) qq50 :); have qq75 := (fun (qq37 : ¬Tropic.Good qq7 false false qq10) => have qq41 := (fun
                            (qq40 : ¬Tropic.Good qq7 false false qq9) => qq37 (Tropic.Op.minComp qq7 qq2 qq3 qq40) :); have qq42 := (Tropic.Lin.ofGood _ _ false qq13 true _ _ (Tropic.spot_intro qq7 qq14 8 qq9 25 rfl rfl)
                            (Classical.byContradiction qq41) :); have qq54 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq41) :); have qq55 := (Tropic.Lin.ofGood _ _ _ qq10 _ _ _
                            (Tropic.spot_intro qq7 qq14 8 qq9 25 rfl rfl) qq54 :); have qq63 := (fun (qq61 : Tropic.Good qq7 true true qq10) => have qq62 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY qq7 qq2 qq3) qq61 :); (qq37 qq62 :) :);
                            have qq65 := (fun (qq44 : ¬Tropic.Cmp qq7 qq45 qq10 qq12) => have qq57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq7 qq14 14 qq12 25 rfl rfl) qq44 :); have qq58 := (Tropic.Lin.plus _ _ _ _
                            (Tropic.Pack.spot (Nat.pow 25 12)) qq56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) qq57 :); have qq59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) qq55 _ qq58 :);
                            have qq60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq48 _ qq53) _ qq59 :); (Tropic.Lin.finish qq7 qq14 true qq10 true (Tropic.Pack.spot (Nat.pow 25 11))
                            (Tropic.spot_intro qq7 qq14 11 qq10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
                            (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 1)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 25 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))))) qq60 0 (@Tropic.checked qq7 qq14 _ 25 rfl rfl) qq63 :) :); have qq67 := (fun (qq43 : ¬Tropic.Good qq7 false false qq11) => Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction qq65) qq37 (Tropic.Op.minComp qq7 qq2 (b g) qq43) :); have qq68 := (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq7 qq14 12 qq11 25 rfl rfl)
                            (Classical.byContradiction qq67) :); have qq69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) qq42 (Tropic.Pack.spot (Nat.pow 25 12)) qq68 :);
                            have qq70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq13 _ qq39) _ qq69 :); (Tropic.Lin.finish qq7 qq14 false qq13 false (Tropic.Pack.spot (Nat.pow 25 15))
                            (Tropic.spot_intro qq7 qq14 15 qq13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.spot (Nat.pow 25 12)))) qq70 0 (@Tropic.checked qq7 qq14 _ 25 rfl rfl) qq73 :) :); have qq76 := (Tropic.Step.of_zero _ _ true
                            (Classical.byContradiction qq75) :); have qq77 := (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq7 qq14 11 qq10 25 rfl rfl) qq76 :); have qq85 := (Tropic.Lin.ofGood _ _ false qq13 false _ _
                            (Tropic.spot_intro qq7 qq14 6 qq8 25 rfl rfl) (Tropic.Op.maxComp qq7 g.a (min (b g) (b g)) qq27) :); have qq88 := (fun (qq86 : Tropic.Cmp qq7 qq45 qq13 qq10) => Tropic.Step.cmp_link _ _ _ _ qq86 qq73
                            (Classical.byContradiction qq75) :); have qq89 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq7 qq14 11 qq10 25 rfl rfl) qq88 :); have qq94 := (fun (qq79 : ¬Tropic.Cmp qq7 qq45 qq13 qq12) =>
                            have qq90 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq14 14 qq12 25 rfl rfl) qq79 :); have qq91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) qq89
                            (Tropic.Pack.spot (Nat.pow 25 14)) qq90 :); have qq92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) qq85 _ qq91 :); (Tropic.Lin.finish qq7 qq14 false qq13 false (Tropic.Pack.spot (Nat.pow 25 15))
                            (Tropic.spot_intro qq7 qq14 15 qq13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot
                            (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.spot (Nat.pow 25 14)))))
                            (Tropic.Lin.plus _ _ _ _ _ qq84 _ qq92) 0 (@Tropic.checked qq7 qq14 _ 25 rfl rfl) qq73 :) :); have qq96 := (fun (qq78 : ¬Tropic.Good qq7 false false qq11) => Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction qq94) qq73 (Tropic.Op.minComp qq7 qq2 (b g) qq78) :); have qq97 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq96) :); have qq98 := (Tropic.Lin.ofGood _ _ _ qq9 _ _ _
                            (Tropic.spot_intro qq7 qq14 12 qq11 25 rfl rfl) qq97 :); have qq100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) qq98 (Tropic.Pack.spot (Nat.pow 25 14)) qq99 :);
                            have qq101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) qq77 _ qq100 :); have qq105 := (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq7 qq14 12 qq11 25 rfl rfl)
                            (Classical.byContradiction qq96) :); have qq109 := (fun (qq102 : Tropic.Good qq7 true true qq9) => have qq103 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX qq7 qq2 qq3) qq102 :);
                            have qq104 := (Tropic.Lin.ofGood _ _ false qq13 true _ _ (Tropic.spot_intro qq7 qq14 8 qq9 25 rfl rfl) qq103 :); have qq106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) qq104
                            (Tropic.Pack.spot (Nat.pow 25 12)) qq105 :); have qq107 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq13 _ qq39) _ qq106 :); (Tropic.Lin.finish qq7 qq14 false qq13 false (Tropic.Pack.spot
                            (Nat.pow 25 15)) (Tropic.spot_intro qq7 qq14 15 qq13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 13)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 25 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.spot (Nat.pow 25 12)))) qq107 0 (@Tropic.checked qq7 qq14 _ 25 rfl rfl) qq73 :) :);
                            (Tropic.Lin.finish qq7 qq14 true qq9 true (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro qq7 qq14 8 qq9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
                            (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot
                            (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 13)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 25 2)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 25 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.spot (Nat.pow 25 14))))) (Tropic.Lin.plus _ _ _ _ _ qq36 _ qq101) 0
                            (@Tropic.checked qq7 qq14 _ 25 rfl rfl) qq109 :) :); have qq112 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq111) :); have qq113 := (Tropic.Lin.ofGood _ _ _ qq8 _ _ _
                            (@Tropic.spot_intro qq7 qq14 3 _ 25 rfl rfl) qq112 :); have qq115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) qq113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))
                            (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq17 qq114) :); have qq173 := (fun (qq116 : Tropic.Good qq7 true true qq8) => have qq123 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY qq7 g.a (min (b g) (b g))) qq116 :);
                            have qq124 := (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (Tropic.spot_intro qq7 qq14 6 qq8 25 rfl rfl) (Tropic.Step.of_zero _ _ true qq123) :); have qq125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0))
                            (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ qq51 qq52) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) qq124 :); have qq143 := (fun (qq117 : ¬Tropic.Good qq7 false false qq10) => have qq119 := (fun
                            (qq118 : ¬Tropic.Good qq7 false false qq9) => qq117 (Tropic.Op.minComp qq7 qq2 qq3 qq118) :); have qq120 := (Tropic.Lin.ofGood _ _ false qq13 true _ _ (Tropic.spot_intro qq7 qq14 8 qq9 25 rfl rfl)
                            (Classical.byContradiction qq119) :); have qq126 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq119) :); have qq127 := (Tropic.Lin.ofGood _ _ _ qq10 _ _ _
                            (Tropic.spot_intro qq7 qq14 8 qq9 25 rfl rfl) qq126 :); have qq134 := (fun (qq132 : Tropic.Good qq7 true true qq10) => have qq133 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY qq7 qq2 qq3) qq132 :);
                            (qq117 qq133 :) :); have qq136 := (fun (qq122 : ¬Tropic.Cmp qq7 qq45 qq10 qq12) => have qq128 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq7 qq14 14 qq12 25 rfl rfl) qq122 :);
                            have qq129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 12)) qq56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) qq128 :); have qq130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 25 8))) qq127 _ qq129 :); have qq131 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq48 _ qq125) _ qq130 :); (Tropic.Lin.finish qq7 qq14 true qq10 true (Tropic.Pack.spot
                            (Nat.pow 25 11)) (Tropic.spot_intro qq7 qq14 11 qq10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot
                            (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 25 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))))) qq131 0 (@Tropic.checked qq7 qq14 _ 25 rfl rfl) qq134 :) :); have qq138 := (fun (qq121 : ¬Tropic.Good qq7 false false qq11) => Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction qq136) qq117 (Tropic.Op.minComp qq7 qq2 (b g) qq121) :); have qq139 := (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq7 qq14 12 qq11 25 rfl rfl)
                            (Classical.byContradiction qq138) :); have qq140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) qq120 (Tropic.Pack.spot (Nat.pow 25 12)) qq139 :);
                            have qq141 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq13 _ qq39) _ qq140 :); (Tropic.Lin.finish qq7 qq14 false qq13 false (Tropic.Pack.spot (Nat.pow 25 15))
                            (Tropic.spot_intro qq7 qq14 15 qq13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.spot (Nat.pow 25 12)))) qq141 0 (@Tropic.checked qq7 qq14 _ 25 rfl rfl) qq73 :) :); have qq144 := (Tropic.Step.of_zero _ _ true
                            (Classical.byContradiction qq143) :); have qq145 := (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq7 qq14 11 qq10 25 rfl rfl) qq144 :); have qq148 := (Tropic.Lin.ofGood _ _ false qq13 false _ _
                            (Tropic.spot_intro qq7 qq14 6 qq8 25 rfl rfl) qq123 :); have qq151 := (fun (qq149 : Tropic.Cmp qq7 qq45 qq13 qq10) => Tropic.Step.cmp_link _ _ _ _ qq149 qq73 (Classical.byContradiction qq143) :);
                            have qq152 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq7 qq14 11 qq10 25 rfl rfl) qq151 :); have qq157 := (fun (qq147 : ¬Tropic.Cmp qq7 qq45 qq13 qq12) =>
                            have qq153 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq14 14 qq12 25 rfl rfl) qq147 :); have qq154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) qq152
                            (Tropic.Pack.spot (Nat.pow 25 14)) qq153 :); have qq155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) qq148 _ qq154 :); (Tropic.Lin.finish qq7 qq14 false qq13 false (Tropic.Pack.spot
                            (Nat.pow 25 15)) (Tropic.spot_intro qq7 qq14 15 qq13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
                            (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 1)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.spot
                            (Nat.pow 25 14))))) (Tropic.Lin.plus _ _ _ _ _ qq84 _ qq155) 0 (@Tropic.checked qq7 qq14 _ 25 rfl rfl) qq73 :) :); have qq159 := (fun (qq146 : ¬Tropic.Good qq7 false false qq11) => Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction qq157) qq73 (Tropic.Op.minComp qq7 qq2 (b g) qq146) :); have qq160 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq159) :);
                            have qq161 := (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq7 qq14 12 qq11 25 rfl rfl) qq160 :); have qq162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) qq161
                            (Tropic.Pack.spot (Nat.pow 25 14)) qq99 :); have qq163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) qq145 _ qq162 :); have qq167 := (Tropic.Lin.ofGood _ _ _ qq13 _ _ _
                            (Tropic.spot_intro qq7 qq14 12 qq11 25 rfl rfl) (Classical.byContradiction qq159) :); have qq171 := (fun (qq164 : Tropic.Good qq7 true true qq9) => have qq165 := (Tropic.Step.sign_zero _ _
                            (Tropic.Op.minX qq7 qq2 qq3) qq164 :); have qq166 := (Tropic.Lin.ofGood _ _ false qq13 true _ _ (Tropic.spot_intro qq7 qq14 8 qq9 25 rfl rfl) qq165 :); have qq168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 25 8))) qq166 (Tropic.Pack.spot (Nat.pow 25 12)) qq167 :); have qq169 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq13 _ qq39) _ qq168 :);
                            (Tropic.Lin.finish qq7 qq14 false qq13 false (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.spot_intro qq7 qq14 15 qq13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15))
                            (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.spot (Nat.pow 25 12)))) qq169 0
                            (@Tropic.checked qq7 qq14 _ 25 rfl rfl) qq73 :) :); (Tropic.Lin.finish qq7 qq14 true qq9 true (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro qq7 qq14 8 qq9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus
                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.swap
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot
                            (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.spot (Nat.pow 25 14)))))
                            (Tropic.Lin.plus _ _ _ _ _ qq36 _ qq163) 0 (@Tropic.checked qq7 qq14 _ 25 rfl rfl) qq171 :) :);
                            (Tropic.Lin.finish qq7 qq14 true qq8 true (Tropic.Pack.spot (Nat.pow 25 6)) (@Tropic.spot_intro _ _ 6 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot
                               (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Lin.plus _ _ _ _ _ qq26 _ qq115) 0 (@Tropic.checked qq7 qq14 _ 25 rfl rfl) qq173 :)
                          exact Classical.byContradiction qq175)]
  rw [←qa,←qb]
  apply (g.quadrature (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_pair J) (legal_auto V J)) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_clamp J)
    (legal_auto V J)) (legal_auto Z J)) (legal_auto g.a J)) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty g.a) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto (b g) J)))))) (plot_proof fun i => g.ma)) (plot_proof fun i => m (x i))))
    (m := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (err g) J)) (Plot.app (Plot.app (Plot.app (Flag.legal_wiggle J) (legal_auto V J)) (legal_auto X J)) (Plot.app (Plot.app (Plot.app
    (Flag.legal_cut J) (legal_auto V J)) (legal_auto Z J)) ‹Plot x›))) (n := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Flag.legal_moment J_1) (legal_auto V J_1)) (legal_auto X J_1))
                                                                                  (Plot.app (Plot.app (Sector.legal_lo J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_part g J_1) (legal_auto V J_1)) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto Z J_1)) ‹Plot x_1›))) F (fun t => g.err * X.wiggle (Z.cut t))
    (fun p i => X.moment (g.part p Z i).lo) ?_ ?_).trans
  · rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (X.wiggle_range ..) g.err_nn
  · intro p i hi t e l u
    have n : 0 ≤ g.error := by unfold error; (set_option backward.isDefEq.respectTransparency false in
                                              have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              have qq3 := Tropic.Op.divRow ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) g.h (hnatCast g.k)
                                              have qq4 := Tropic.Step.inv_good ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) (hnatCast g.k)
                                                (Tropic.Op.inv { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (hnatCast g.k)) rfl true false
                                              have qq5 := Tropic.Step.prod_sign ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) g.h
                                                (Tropic.Op.inv { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (hnatCast g.k)) (g.h / hnatCast g.k) qq3 false false (@nn G g) (Iff.mpr qq4
                                                (trop_hnatCast g.k))
                                              exact Classical.byContradiction (fun (qq1 : ¬0 ≤ g.h / hnatCast g.k) => qq1 qq5))
    rw [q t l (by (set_option backward.isDefEq.respectTransparency false in
                   have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                   let qq4 := Tropic.Op.sub qq3 t (b g)
                   have qq5 := Tropic.spot_intro qq3 ({ base := 13, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => qq4) (Tropic.fork qq3 1 (fun h => b g) fun h => t)) (Tropic.fork qq3 3 (fun h => error g) (Tropic.fork qq3 4 (fun h =>
                     t + error g) fun h => Tropic.Op.sub qq3 (t + error g) (b g))) }) 2 t 13 rfl rfl
                   have qq6 := Tropic.spot_intro qq3 ({ base := 13, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => qq4) (Tropic.fork qq3 1 (fun h => b g) fun h => t)) (Tropic.fork qq3 3 (fun h => error g) (Tropic.fork qq3 4 (fun h =>
                     t + error g) fun h => Tropic.Op.sub qq3 (t + error g) (b g))) }) 3 (error g) 13 rfl rfl
                   have qq7 := Tropic.spot_intro qq3 ({ base := 13, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => qq4) (Tropic.fork qq3 1 (fun h => b g) fun h => t)) (Tropic.fork qq3 3 (fun h => error g) (Tropic.fork qq3 4 (fun h =>
                     t + error g) fun h => Tropic.Op.sub qq3 (t + error g) (b g))) }) 4 (t + error g) 13 rfl rfl
                   have qq8 := Tropic.Lin.radd _ _ _ _ qq5 _ _ qq6 _ _ qq7 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (t + error g))
                   have qq9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq3 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq3 _ 1 _ 13 rfl rfl) _ _ qq7 (Tropic.Op.subRow qq3 (t + error g) (b g))
                   have qq10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq8) _ qq9
                   have qq11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq3 _ qq4 _ (@Tropic.spot_intro qq3 _ 0 qq4 13 rfl rfl) _ _ (@Tropic.spot_intro qq3 _ 1 _ 13 rfl rfl) t _ qq5 (@Tropic.Op.subRow qq3 t _))
                   have qq12 := Tropic.Lin.ofZero _ _ true qq4 _ (Tropic.Lin.rzPlus _ _ _ qq11 _ qq10)
                   have qq13 := Tropic.spot_intro qq3 ({ base := 13, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => qq4) (Tropic.fork qq3 1 (fun h => b g) fun h => t)) (Tropic.fork qq3 3 (fun h => error g) (Tropic.fork qq3 4
                     (fun h => t + error g) fun h => Tropic.Op.sub qq3 (t + error g) (b g))) }) 5 (Tropic.Op.sub qq3 (t + error g) (b g)) 13 rfl rfl
                   have qq14 := @Iff.mp _ (Tropic.Good qq3 true true (Tropic.Op.sub qq3 (t + error g) (b g))) (Tropic.Op.leSub qq3 (t + error g) (b g)) u
                   have qq15 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Lin.ofGood _ _ true qq4 false _ _ qq6 n) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ qq4 _ _ _ qq13 qq14)
                   have qq20 := fun (qq1 : ¬t ≤ b g) => have qq18 := (fun (qq16 : Tropic.Good qq3 true true qq4) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq3 t _) qq16) :);
                     (Tropic.Lin.finish qq3 ({ base := 13, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => qq4) (Tropic.fork qq3 1 (fun h => b g) fun h => t)) (Tropic.fork qq3 3 (fun h => error g) (Tropic.fork qq3 4 (fun h =>
                        t + error g) fun h => Tropic.Op.sub qq3 (t + error g) (b g))) }) true qq4 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                        (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))
                        (Tropic.Lin.plus _ _ _ _ _ qq12 _ qq15) 0 (@Tropic.checked qq3 _ _ 13 rfl rfl) qq18 :)
                   exact Classical.byContradiction qq20)) (by (set_option backward.isDefEq.respectTransparency false in
                                                               have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                               let qq5 := Tropic.Step.two qq4
                                                               let qq7 := Tropic.Step.one qq4
                                                               have qq9 := fun (qq6 : Tropic.Good qq4 false false qq7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq6)
                                                               let qq11 := Tropic.Op.sub qq4 (t + error g) (b g)
                                                               let qq12 : (Tropic.Basis qq4) := { base := 15, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => b g) fun h => t) (Tropic.fork qq4 2 (fun h => qq11)
                                                                                                    fun h => qq7)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Tropic.Op.sub qq4 g.a t) fun h => g.a) (Tropic.fork qq4 6 (fun h => error g)
                                                                 fun h => t + error g)) }
                                                               have qq15 := Tropic.checked qq4 qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                                                               have qq19 := Tropic.spot_intro qq4 qq12 4 (Tropic.Op.sub qq4 g.a t) 15 rfl rfl
                                                               have qq20 := Tropic.Lin.radd _ _ _ _ qq19 _ _ (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 5 g.a 15 rfl rfl) (Tropic.Op.subRow qq4 g.a t)
                                                               have qq21 := Tropic.spot_intro qq4 qq12 7 (t + error g) 15 rfl rfl
                                                               have qq22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq12 2 qq11 15 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 0 (b g) 15 rfl rfl) _ _ qq21 (Tropic.Op.subRow qq4
                                                                 (t + error g) (b g))
                                                               have qq23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq12 _ (@Tropic.Lin.radd qq4 qq12 t _ (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) _ _
                                                                 (@Tropic.spot_intro qq4 qq12 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq12 7 _ 15 rfl rfl) rfl)) _ qq22
                                                               have qq24 := Tropic.Lin.ofZero _ _ true qq11 _ (Tropic.Lin.rzPlus _ _ _ qq20 _ qq23)
                                                               have qq27 := Tropic.Lin.ofZero _ _ false t _ (@Tropic.Lin.rzPlus qq4 qq12 _ (@Tropic.Lin.radd qq4 qq12 t _ (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) _ _
                                                                 (@Tropic.spot_intro qq4 qq12 6 _ 15 rfl rfl) _ _ qq21 rfl) _ (@Tropic.Lin.rzNeg qq4 qq12 _ qq22))
                                                               have qq30 := Tropic.spot_intro qq4 qq12 6 (error g) 15 rfl rfl
                                                               have qq43 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 g.a t)) (Tropic.Op.leSub qq4 g.a t) l
                                                               have qq44 := Tropic.Lin.ofGood _ _ _ (error g) _ _ _ qq19 qq43
                                                               have qq45 := @Iff.mp _ (Tropic.Good qq4 true true qq11) (Tropic.Op.leSub qq4 (t + error g) (b g)) u
                                                               have qq46 := Tropic.Lin.ofGood _ _ _ (error g) _ _ _ (Tropic.spot_intro qq4 qq12 2 qq11 15 rfl rfl) qq45
                                                               have qq47 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) qq44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) qq46
                                                               have qq71 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq19 qq43) (Tropic.Pack.spot (Nat.pow 15 6))
                                                                 (Tropic.Lin.ofGood _ _ true qq11 false _ _ qq30 n)
                                                               have qq81 := Tropic.checked qq4 qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                               have qq83 := fun (qq1 : ¬Scale.Mod G t) => have qq17 := (fun (qq2 : Tropic.Cmp qq4 qq5 t (b g)) => have qq10 := (Tropic.Step.cmp_link _ _ _ _ qq2 (Tropic.Step.cmp_z qq4
                                                                 (Scale.v G) t qq7 qq1) :); have qq13 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 0 (b g) 15 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 3 qq7 15 rfl rfl)
                                                                 (@mb G g) qq10 (Tropic.Mag.rootMark qq4 (Scale.v G)) :); have qq14 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) _ _
                                                                 (Tropic.spot_intro qq4 qq12 0 (b g) 15 rfl rfl) qq2 (Tropic.Step.cmp_z qq4 (Scale.v G) t qq7 qq1) (Tropic.Mag.twoMark qq4 (Scale.v G)) :);
                                                                 have qq16 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 3 qq7 15 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) qq1 qq9 _
                                                                 (Tropic.Mag.plus _ _ _ _ qq13 _ qq14) qq15 :); (Tropic.Mag.finish _ _ qq16 :) :); have qq28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq4 qq12 0
                                                                 (b g) 15 rfl rfl) qq17 :); have qq29 := (Tropic.Lin.plus _ _ _ _ _ qq27 (Tropic.Pack.spot (Nat.pow 15 0)) qq28 :); have qq56 := (fun (qq31 : Tropic.Cmp qq4 qq5 t (error g)) =>
                                                                 have qq34 := (Tropic.Step.cmp_link _ _ _ _ qq31 (Tropic.Step.cmp_z qq4 (Scale.v G) t qq7 qq1) :); have qq39 := (fun (qq33 : Tropic.Promo qq4 false (error g) g.a) =>
                                                                 have qq35 := (Tropic.Step.cmp_link _ qq5 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq33) qq34 :); have qq36 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                 (Tropic.spot_intro qq4 qq12 5 g.a 15 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 3 qq7 15 rfl rfl) (@ma G g) qq35 (Tropic.Mag.rootMark qq4 (Scale.v G)) :);
                                                                 have qq37 := (Tropic.Mag.plus _ _ _ _ qq36 _ (@Tropic.Mag.plus qq4 qq12 _ _ (@Tropic.Mag.weak qq4 qq12 _ qq5 t _ (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) _ _ qq30 qq31
                                                                 (Tropic.Step.cmp_z qq4 (Scale.v G) t qq7 qq1) (Tropic.Mag.twoMark qq4 (Scale.v G))) _ (@Tropic.Mag.weak qq4 qq12 _ qq5 _ _ qq30 _ _
                                                                 (Tropic.spot_intro qq4 qq12 5 g.a 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq33) qq34 (Tropic.Mag.twoMark qq4 (Scale.v G)))) :);
                                                                 have qq38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 3 qq7 15 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) qq1 qq9 _ qq37
                                                                 (@Tropic.checked qq4 qq12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq38 :) :); have qq40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                 (Tropic.spot_intro qq4 qq12 5 g.a 15 rfl rfl) qq39 :); have qq41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 qq12 _ _ _ (Tropic.Lin.rzPlus _ _ _ qq20 _ qq23))
                                                                 (Tropic.Pack.spot (Nat.pow 15 5)) qq40 :); have qq51 := (fun (qq49 : Tropic.Good qq4 true true (error g)) => Tropic.Step.cmp_link _ _ _ _ qq31 (Tropic.Step.cmp_z qq4
                                                                 (Scale.v G) t qq7 qq1) (Tropic.Step.sign_zero qq4 (error g) n qq49) :); have qq53 := (fun (qq32 : ¬Tropic.Promo qq4 true (error g) (b g)) =>
                                                                 have qq42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 0 (b g) 15 rfl rfl) qq32 :); have qq48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 15 0))) qq42 _ qq47 :); (Tropic.Lin.finish qq4 qq12 true (error g) true (Tropic.Pack.spot (Nat.pow 15 6)) qq30 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 6)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) (Tropic.Lin.plus _ _ _ _ _ qq41 _ qq48) 0
                                                                 (@Tropic.checked qq4 qq12 _ 15 rfl rfl) qq51 :) :); have qq54 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq53) :);
                                                                 have qq55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 0 (b g) 15 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) qq17
                                                                 (Tropic.Step.cmp_link _ qq5 _ _ qq54 qq34) _ (@Tropic.Mag.plus qq4 qq12 qq5 _ (@Tropic.Mag.weak qq4 qq12 qq5 qq5 t _ (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) _ _ qq30 qq31
                                                                 (Tropic.Step.cmp_z qq4 (Scale.v G) t qq7 qq1) (@Tropic.Mag.rootMark qq4 qq5)) _ (@Tropic.Mag.weak qq4 qq12 qq5 qq5 _ _ qq30 _ _ (Tropic.spot_intro qq4 qq12 0
                                                                 (b g) 15 rfl rfl) qq54 qq34 (@Tropic.Mag.rootMark qq4 qq5))) (@Tropic.checked qq4 qq12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq55 :) :);
                                                                 have qq57 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq30 qq56 :); have qq61 := (fun (qq26 : ¬Tropic.Cmp qq4 qq5 t qq11) =>
                                                                 have qq58 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq4 qq12 2 qq11 15 rfl rfl) qq26 :); have qq59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 15 6))) qq57 (Tropic.Pack.spot (Nat.pow 15 2)) qq58 :); (Tropic.Lin.finish qq4 qq12 false t false (Tropic.Pack.spot (Nat.pow 15 1))
                                                                 (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                                                                 (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Lin.plus _ _ _ _ _ qq29 _ qq59) 0 (@Tropic.checked qq4 qq12 _ 15 rfl rfl)
                                                                 (Tropic.Step.cmp_z qq4 (Scale.v G) t qq7 qq1) :) :); have qq62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq61) (Tropic.Step.cmp_z qq4
                                                                 (Scale.v G) t qq7 qq1) :); have qq67 := (fun (qq25 : Tropic.Promo qq4 false qq11 g.a) => have qq63 := (Tropic.Step.cmp_link _ qq5 _ _
                                                                 (Tropic.Step.promo_cmp _ _ _ _ qq25) qq62 :); have qq64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 5 g.a 15 rfl rfl) _ _
                                                                 (Tropic.spot_intro qq4 qq12 3 qq7 15 rfl rfl) (@ma G g) qq63 (Tropic.Mag.rootMark qq4 (Scale.v G)) :); have qq65 := (Tropic.Mag.plus _ _ _ _ qq64 _
                                                                 (@Tropic.Mag.plus qq4 qq12 _ _ (@Tropic.Mag.weak qq4 qq12 _ qq5 t _ (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) qq11 _ (Tropic.spot_intro qq4 qq12 2 qq11 15 rfl rfl)
                                                                 (Classical.byContradiction qq61) (Tropic.Step.cmp_z qq4 (Scale.v G) t qq7 qq1) (Tropic.Mag.twoMark qq4 (Scale.v G))) _ (@Tropic.Mag.weak qq4 qq12 _ qq5 qq11 _
                                                                 (Tropic.spot_intro qq4 qq12 2 qq11 15 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 5 g.a 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq25) qq62 (Tropic.Mag.twoMark qq4
                                                                 (Scale.v G)))) :); have qq66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 3 qq7 15 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) qq1 qq9 _ qq65
                                                                 (@Tropic.checked qq4 qq12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq66 :) :); have qq68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                 (Tropic.spot_intro qq4 qq12 5 g.a 15 rfl rfl) qq67 :); have qq69 := (Tropic.Lin.plus _ _ _ _ _ qq24 (Tropic.Pack.spot (Nat.pow 15 5)) qq68 :); have qq75 := (fun
                                                                 (qq73 : Tropic.Good qq4 true false qq11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq61) (Tropic.Step.cmp_z qq4 (Scale.v G) t qq7 qq1)
                                                                 (Tropic.Step.sign_zero _ _ qq73 qq45) :); have qq77 := (fun (qq18 : ¬Tropic.Promo qq4 true qq11 (b g)) => have qq70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                 (Tropic.spot_intro qq4 qq12 0 (b g) 15 rfl rfl) qq18 :); have qq72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) qq70 _ qq71 :);
                                                                 (Tropic.Lin.finish qq4 qq12 true qq11 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro qq4 qq12 2 qq11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 6)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ qq69 _ qq72) 0
                                                                 (@Tropic.checked qq4 qq12 _ 15 rfl rfl) qq75 :) :); have qq78 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq77) :); have qq79 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                 (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 2 qq11 15 rfl rfl) (Classical.byContradiction qq61) (Tropic.Step.cmp_z qq4 (Scale.v G) t qq7 qq1)
                                                                 (Tropic.Mag.rootMark qq4 qq5) :); have qq80 := (Tropic.Mag.weak _ _ _ qq5 _ _ (Tropic.spot_intro qq4 qq12 2 qq11 15 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 0
                                                                 (b g) 15 rfl rfl) qq78 qq62 (Tropic.Mag.rootMark qq4 qq5) :); have qq82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 0 (b g) 15 rfl rfl) _ _
                                                                 (Tropic.spot_intro qq4 qq12 1 t 15 rfl rfl) qq17 (Tropic.Step.cmp_link _ qq5 _ _ qq78 qq62) _ (Tropic.Mag.plus _ _ _ _ qq79 _ qq80) qq81 :); (Tropic.Mag.finish _ _ qq82 :)
                                                               exact Classical.byContradiction qq83)),
      q (t + g.error) (by (set_option backward.isDefEq.respectTransparency false in
                           have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                           let qq4 := Tropic.Op.sub qq3 g.a (t + error g)
                           have qq5 := Tropic.spot_intro qq3 ({ base := 13, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => t) (Tropic.fork qq3 1 (fun h => error g) fun h => t + error g)) (Tropic.fork qq3 3 (fun h => qq4)
                             (Tropic.fork qq3 4 (fun h => g.a) fun h => Tropic.Op.sub qq3 g.a t)) }) 3 qq4 13 rfl rfl
                           have qq6 := Tropic.spot_intro qq3 ({ base := 13, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => t) (Tropic.fork qq3 1 (fun h => error g) fun h => t + error g)) (Tropic.fork qq3 3 (fun h => qq4)
                             (Tropic.fork qq3 4 (fun h => g.a) fun h => Tropic.Op.sub qq3 g.a t)) }) 2 (t + error g) 13 rfl rfl
                           have qq7 := Tropic.spot_intro qq3 ({ base := 13, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => t) (Tropic.fork qq3 1 (fun h => error g) fun h => t + error g)) (Tropic.fork qq3 3 (fun h => qq4)
                             (Tropic.fork qq3 4 (fun h => g.a) fun h => Tropic.Op.sub qq3 g.a t)) }) 4 g.a 13 rfl rfl
                           have qq8 := Tropic.Lin.radd _ _ _ _ qq5 _ _ qq6 _ _ qq7 (Tropic.Op.subRow qq3 g.a (t + error g))
                           have qq9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq3 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq3 _ 0 t 13 rfl rfl) _ _ qq7 (Tropic.Op.subRow qq3 g.a t)
                           have qq10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq8) _ qq9
                           have qq11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq3 _ t _ (@Tropic.spot_intro qq3 _ 0 t 13 rfl rfl) _ _ (@Tropic.spot_intro qq3 _ 1 _ 13 rfl rfl) _ _ qq6 rfl)
                           have qq12 := Tropic.Lin.ofZero _ _ true qq4 _ (Tropic.Lin.rzPlus _ _ _ qq11 _ qq10)
                           have qq13 := Tropic.spot_intro qq3 ({ base := 13, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => t) (Tropic.fork qq3 1 (fun h => error g) fun h => t + error g)) (Tropic.fork qq3 3 (fun h => qq4)
                             (Tropic.fork qq3 4 (fun h => g.a) fun h => Tropic.Op.sub qq3 g.a t)) }) 1 (error g) 13 rfl rfl
                           have qq14 := Tropic.spot_intro qq3 ({ base := 13, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => t) (Tropic.fork qq3 1 (fun h => error g) fun h => t + error g)) (Tropic.fork qq3 3 (fun h => qq4)
                             (Tropic.fork qq3 4 (fun h => g.a) fun h => Tropic.Op.sub qq3 g.a t)) }) 5 (Tropic.Op.sub qq3 g.a t) 13 rfl rfl
                           have qq15 := @Iff.mp _ (Tropic.Good qq3 true true (Tropic.Op.sub qq3 g.a t)) (Tropic.Op.leSub qq3 g.a t) l
                           have qq16 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Lin.ofGood _ _ true qq4 false _ _ qq13 n) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                             (Tropic.Lin.ofGood _ _ _ qq4 _ _ _ qq14 qq15)
                           have qq21 := fun (qq1 : ¬g.a ≤ t + error g) => have qq19 := (fun (qq17 : Tropic.Good qq3 true true qq4) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq3 _ _) qq17) :);
                             (Tropic.Lin.finish qq3 ({ base := 13, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => t) (Tropic.fork qq3 1 (fun h => error g) fun h => t + error g)) (Tropic.fork qq3 3 (fun h => qq4) (Tropic.fork qq3 4
                                (fun h => g.a) fun h => Tropic.Op.sub qq3 g.a t)) }) true qq4 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Lin.plus _ _ _ _ _ qq12 _ qq16) 0 (@Tropic.checked qq3 _ _ 13 rfl rfl) qq19 :)
                           exact Classical.byContradiction qq21)) u (by (set_option backward.isDefEq.respectTransparency false in
                                                                         let qq2 := t + error g
                                                                         have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                                         let qq6 := Tropic.Step.two qq5
                                                                         let qq8 := Tropic.Step.one qq5
                                                                         have qq10 := fun (qq7 : Tropic.Good qq5 false false qq8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq7)
                                                                         let qq12 := Tropic.Op.sub qq5 qq2 (b g)
                                                                         have qq13 := Tropic.spot_intro qq5 ({ base := 15, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => b g) fun h => qq2) (Tropic.fork qq5 2
                                                                                                                 (fun h => qq12) fun h => qq8)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => t) fun h => error g) (Tropic.fork qq5 6
                                                                           (fun h => Tropic.Op.sub qq5 g.a t) fun h => g.a)) }) 0 (b g) 15 rfl rfl
                                                                         have qq14 := Tropic.spot_intro qq5 ({ base := 15, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => b g) fun h => qq2) (Tropic.fork qq5 2
                                                                                                                 (fun h => qq12) fun h => qq8)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => t) fun h => error g) (Tropic.fork qq5 6
                                                                           (fun h => Tropic.Op.sub qq5 g.a t) fun h => g.a)) }) 3 qq8 15 rfl rfl
                                                                         have qq17 := Tropic.spot_intro qq5 ({ base := 15, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => b g) fun h => qq2) (Tropic.fork qq5 2
                                                                                                                 (fun h => qq12) fun h => qq8)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => t) fun h => error g) (Tropic.fork qq5 6
                                                                           (fun h => Tropic.Op.sub qq5 g.a t) fun h => g.a)) }) 1 qq2 15 rfl rfl
                                                                         have qq18 := Tropic.checked qq5 ({ base := 15, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => b g) fun h => qq2) (Tropic.fork qq5 2 (fun h =>
                                                                                                              qq12) fun h => qq8)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => t) fun h => error g) (Tropic.fork qq5 6 (fun h =>
                                                                           Tropic.Op.sub qq5 g.a t) fun h => g.a)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                                                                         have qq22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 _ _ (@Tropic.Lin.radd qq5 _ t _ (@Tropic.spot_intro qq5 _ 4 t 15 rfl rfl) _ _
                                                                           (@Tropic.spot_intro qq5 _ 5 _ 15 rfl rfl) qq2 _ qq17 rfl)) _ (@Tropic.Lin.rzPlus qq5 _ _ (@Tropic.Lin.radd qq5 _ _ _ (@Tropic.spot_intro qq5 _ 6 _ 15 rfl rfl) t _
                                                                           (@Tropic.spot_intro qq5 _ 4 t 15 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 7 _ 15 rfl rfl) (@Tropic.Op.subRow qq5 _ t)) _ (@Tropic.Lin.radd qq5 _ qq12 _
                                                                           (@Tropic.spot_intro qq5 _ 2 qq12 15 rfl rfl) _ _ qq13 qq2 _ qq17 (@Tropic.Op.subRow qq5 qq2 _)))
                                                                         have qq23 := Tropic.spot_intro qq5 ({ base := 15, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => b g) fun h => qq2) (Tropic.fork qq5 2
                                                                                                                 (fun h => qq12) fun h => qq8)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => t) fun h => error g) (Tropic.fork qq5 6
                                                                           (fun h => Tropic.Op.sub qq5 g.a t) fun h => g.a)) }) 5 (error g) 15 rfl rfl
                                                                         have qq24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq12 _ qq22) (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Lin.ofGood _ _ true qq12 false _ _ qq23 n)
                                                                         have qq27 := Tropic.Lin.ofZero _ _ false qq2 _ (@Tropic.Lin.rzNeg qq5 _ _ (@Tropic.Lin.radd qq5 _ qq12 _
                                                                           (@Tropic.spot_intro qq5 _ 2 qq12 15 rfl rfl) _ _ qq13 qq2 _ qq17 (@Tropic.Op.subRow qq5 qq2 _)))
                                                                         have qq29 := Tropic.spot_intro qq5 ({ base := 15, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => b g) fun h => qq2) (Tropic.fork qq5 2
                                                                                                                 (fun h => qq12) fun h => qq8)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => t) fun h => error g) (Tropic.fork qq5 6
                                                                           (fun h => Tropic.Op.sub qq5 g.a t) fun h => g.a)) }) 2 qq12 15 rfl rfl
                                                                         have qq40 := Tropic.spot_intro qq5 ({ base := 15, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => b g) fun h => qq2) (Tropic.fork qq5 2
                                                                                                                 (fun h => qq12) fun h => qq8)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => t) fun h => error g) (Tropic.fork qq5 6
                                                                           (fun h => Tropic.Op.sub qq5 g.a t) fun h => g.a)) }) 7 g.a 15 rfl rfl
                                                                         have qq41 := Tropic.spot_intro qq5 ({ base := 15, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => b g) fun h => qq2) (Tropic.fork qq5 2
                                                                                                                 (fun h => qq12) fun h => qq8)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => t) fun h => error g) (Tropic.fork qq5 6
                                                                           (fun h => Tropic.Op.sub qq5 g.a t) fun h => g.a)) }) 6 (Tropic.Op.sub qq5 g.a t) 15 rfl rfl
                                                                         have qq42 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 g.a t)) (Tropic.Op.leSub qq5 g.a t) l
                                                                         have qq53 := Tropic.checked qq5 ({ base := 15, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => b g) fun h => qq2) (Tropic.fork qq5 2 (fun h =>
                                                                                                              qq12) fun h => qq8)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => t) fun h => error g) (Tropic.fork qq5 6 (fun h =>
                                                                           Tropic.Op.sub qq5 g.a t) fun h => g.a)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                                         have qq55 := fun (qq1 : ¬Scale.Mod G qq2) => have qq20 := (fun (qq3 : Tropic.Cmp qq5 qq6 qq2 (b g)) => have qq11 := (Tropic.Step.cmp_link _ _ _ _ qq3
                                                                           (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1) :); have qq15 := (Tropic.Mag.weak _ _ _ _ _ _ qq13 _ _ qq14 (@mb G g) qq11 (Tropic.Mag.rootMark qq5 (Scale.v G)) :);
                                                                           have qq16 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 1 qq2 15 rfl rfl) _ _ qq13 qq3 (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1)
                                                                           (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq19 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq14 _ _ qq17 qq1 qq10 _ (Tropic.Mag.plus _ _ _ _ qq15 _ qq16) qq18 :);
                                                                           (Tropic.Mag.finish _ _ qq19 :) :); have qq28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq13 qq20 :); have qq33 := (fun (qq26 : ¬Tropic.Cmp qq5 qq6 qq2 qq12) =>
                                                                           have qq30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq29 qq26 :); have qq31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) qq28 (Tropic.Pack.spot
                                                                           (Nat.pow 15 2)) qq30 :); (Tropic.Lin.finish _ _ _ _ false _ qq17 _ (Tropic.Lin.plus _ _ _ _ _ qq27 _ qq31) 0 (@Tropic.checked qq5 _ _ 15 rfl rfl)
                                                                           (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1) :) :); have qq34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq33) (Tropic.Step.cmp_z qq5
                                                                           (Scale.v G) qq2 qq8 qq1) :); have qq39 := (fun (qq25 : Tropic.Promo qq5 false qq12 g.a) => have qq35 := (Tropic.Step.cmp_link _ qq6 _ _
                                                                           (Tropic.Step.promo_cmp _ _ _ _ qq25) qq34 :); have qq36 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 7 _ 15 rfl rfl) _ _ qq14 (@ma G g) qq35
                                                                           (Tropic.Mag.rootMark qq5 (Scale.v G)) :); have qq37 := (Tropic.Mag.plus _ _ _ _ qq36 _ (@Tropic.Mag.plus qq5 _ _ _
                                                                           (@Tropic.Mag.weak qq5 _ _ qq6 qq2 _ qq17 qq12 _ qq29 (Classical.byContradiction qq33) (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1) (Tropic.Mag.twoMark qq5
                                                                           (Scale.v G))) _ (@Tropic.Mag.weak qq5 _ _ qq6 qq12 _ qq29 _ _ (@Tropic.spot_intro qq5 _ 7 _ 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq25) qq34
                                                                           (Tropic.Mag.twoMark qq5 (Scale.v G)))) :); have qq38 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq14 _ _ qq17 qq1 qq10 _ qq37 (@Tropic.checked qq5 _ _ 15 rfl rfl) :);
                                                                           (Tropic.Mag.finish _ _ qq38 :) :); have qq48 := (fun (qq45 : Tropic.Good qq5 true false qq12) => have qq46 := (Tropic.Step.sign_zero _ _ qq45 (@Iff.mp _ _
                                                                           (@Tropic.Op.leSub qq5 qq2 _) u) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq33) (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1) qq46 :) :);
                                                                           have qq50 := (fun (qq21 : ¬Tropic.Promo qq5 true qq12 (b g)) => have qq43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq13 qq21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq41 qq42) :);
                                                                           have qq44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq40 qq39) _ qq43 :); (Tropic.Lin.finish qq5
                                                                           ({ base := 15, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => b g) fun h => qq2) (Tropic.fork qq5 2 (fun h => qq12) fun h => qq8))
                                                                                (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => t) fun h => error g) (Tropic.fork qq5 6 (fun h => Tropic.Op.sub qq5 g.a t) fun h => g.a)) }) true qq12 false
                                                                           (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro qq5 _ 2 qq12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.plus _ _ _ _ _ qq24 _ qq44) 0 (@Tropic.checked qq5 _ _ 15 rfl rfl) qq48 :) :);
                                                                           have qq51 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq50) :); have qq52 := (Tropic.Mag.plus _ _ _ _
                                                                           (@Tropic.Mag.weak qq5 _ qq6 qq6 qq2 _ qq17 qq12 _ qq29 (Classical.byContradiction qq33) (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1)
                                                                           (@Tropic.Mag.rootMark qq5 qq6)) _ (@Tropic.Mag.weak qq5 _ qq6 qq6 qq12 _ qq29 _ _ qq13 qq51 qq34 (@Tropic.Mag.rootMark qq5 qq6)) :);
                                                                           have qq54 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq13 _ _ qq17 qq20 (Tropic.Step.cmp_link _ qq6 _ _ qq51 qq34) _ qq52 qq53 :); (Tropic.Mag.finish _ _ qq54 :)
                                                                         exact Classical.byContradiction qq55)),
      show (g.part p Z i).lo = Z.cut t by
        change g.post p Z (hval i + 1) = _
        rw [post_succ,if_pos hi, e]]
    exact X.wiggle_cell _ _ _ _ l n
  · intro p i h
    change X.moment (g.post p Z (hval i + 1)) = _
    rw [post_succ,if_neg h,Flag.moment_bot]

end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
