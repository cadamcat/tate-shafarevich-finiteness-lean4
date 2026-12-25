-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Bits

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

theorem mean_eval {I : NSA.Obj} (μ : HMeasure I) [G.ModMass μ] [HMeasure.SlimSupport μ]
    (f : I → E.Ω → G.R) (hf : Legal f) :
    reval μ (fun i => E.mean (f i)) =
      E.mean (fun w => reval μ (fun i => f i w)) := by
  unfold mean ravg rexpect
  simp only [div_eq_inv_mul]
  rw [reval_mul _ _ (by exact fun I_1 => plot_fun fun J r x a => plot_reval (legal_auto E.Ω J) (legal_auto (HDist.measure (HDist.unif E.Ω)) J) (Plot.app (hf J) a)),reval_comm _ _ hf]

theorem mean_sum {I : NSA.Obj} [G.Small I] (f : I → E.Ω → G.R) (hf : Legal f) :
    Scale.sum (fun i => E.mean (f i)) =
      E.mean (fun w => Scale.sum (fun i => f i w)) :=
  mean_eval _ _ hf

namespace Ray
variable {p : G.R} {X X' Y Y' Z Z' : E.Ray}

/-- Horn implications on literals. -/
def Horn (p : G.R) (X Y Z : E.Ray) :=
  ∀ i j : ℤˢ, X.high p i ⊓ Y.high p j ≤ Z.high p (i+j)

theorem horn (e : X + Y ≈ᵣ[p] Z)
    (x : X.Whole p) (y : Y.Whole p) (z : Z.Whole p) :
    Horn p X Y Z := by
  intro i j
  rw [← e.high (x.add y).integral z.integral,high,high,high,← wall_inf]
  refine wall_mono p (fun w => ?_)
  exact Flag.le_cut_add (by push_cast; exact le_rfl)

set_option maxHeartbeats 4000000 in
/-- Sum over bits to get dominance. -/
theorem Horn.high (h : Horn p X Y Z) (x : X.Whole p) (t) :
    (X + Y).high p t ≤ Z.high p t := by
  obtain ⟨r,n,m,x⟩ := x
  let I := ZSeg (-r) r
  have : G.Small I := ZSeg.small _ _ (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : (Hy ℝ) := -hintCast r
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Tropic.Step.one q5
                                                     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                     let q10 := Tropic.Step.two q5
                                                     let q11 := Tropic.Step.cost q5 (Scale.R.val p)
                                                     let q12 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q11) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.R.val p)) (Tropic.fork q5 3 (fun h =>
                                                       q2) (Tropic.fork q5 4 (fun h => hintCast r) fun h => Tropic.Step.zero q5)) }
                                                     have q13 := Tropic.spot_intro q5 q12 4 (hintCast r) 7 rfl rfl
                                                     have q14 := Tropic.spot_intro q5 q12 5 (Tropic.Step.zero q5) 7 rfl rfl
                                                     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q2 7 rfl rfl) _ _ q13 _ _ q14 (Tropic.Op.negRow q5 (hintCast r))
                                                     have q16 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                     have q22 := Tropic.Mag.ofOne q5 q12 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q5 q12 1 q6 7 rfl rfl)
                                                     have q23 := Tropic.Mag.negUnit q5 q12 (Tropic.Pack.spot (Nat.pow 7 1)) q22
                                                     have q24 := Tropic.Mag.ofUnit q5 q12 (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q23
                                                     have q25 := Tropic.spot_intro q5 q12 2 (Scale.R.val p) 7 rfl rfl
                                                     have q29 := fun (q27 : Tropic.Good q5 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q27)
                                                     have q42 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 7 3)))))) 7 rfl rfl
                                                     have q44 := fun (q1 : ¬Scale.Mod G q2) => have q20 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hintCast r)) => have q17 := (@Tropic.Lin.plus.{0} q5 q12 false q2 (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 7 5))) (Tropic.Lin.ofGood _ _ false q2 true _ _ q14 rfl) (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q9) :);
                                                       have q18 := (Tropic.Lin.plus q5 q12 false q2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 7 5))))) q16 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) (Tropic.Pack.spot (Nat.pow 7 4))) q17 :);
                                                       (Tropic.Lin.finish q5 q12 false q2 true (Tropic.Pack.spot (Nat.pow 7 3)) (@Tropic.spot_intro q5 _ 3 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 7 5))) (Tropic.Pack.spot (Nat.pow 7 4)))) q18 0 (@Tropic.checked q5 q12 _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :);
                                                       have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro q5 q12 3 q2 7 rfl rfl) _ _ q13 (Classical.byContradiction q20) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q35 := (fun
                                                       (q26 : Tropic.Cmp q5 q10 q11 q6) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q11 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q6 7 rfl rfl) q26 q29
                                                       (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q31 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q11 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q24 _ q30)
                                                       (@Tropic.checked q5 q12 _ 7 rfl rfl) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q5 q12 1 q6 7 rfl rfl) m q21 q31 :);
                                                       have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q32 _ q33)
                                                       (@Tropic.checked q5 q12 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Mag.weak q5 q12 (Scale.v G) q10 q11 (Tropic.Pack.spot (Nat.pow 7 0))
                                                       (Tropic.spot_intro q5 q12 0 q11 7 rfl rfl) (Scale.R.val p) (Tropic.Pack.spot (Nat.pow 7 2)) q25 (Tropic.Step.cost_ub _ _ q35) q29 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                       have q37 := (Tropic.Step.cmp_link _ q10 _ _ (Tropic.Step.cost_ub _ _ q35) q29 :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q12 1 q6 7 rfl rfl)
                                                       (@Scale.R.mod G p) q37 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q39 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q36 _ q38) :);
                                                       have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q11 7 rfl rfl) _ q39 (@Tropic.checked q5 q12 _ 7 rfl rfl) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _
                                                       (Tropic.spot_intro q5 q12 1 q6 7 rfl rfl) m q21 q40 :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q6 7 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q12 3 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q41 _ q33) q42 :); (Tropic.Mag.finish _ _ q43 :)
                                                     exact Classical.byContradiction q44)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                let q4 := Tropic.Step.one q3
                                                                                                let q7 := Tropic.Step.cost q3 (Scale.R.val p)
                                                                                                have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                  Scale.R.val p) fun h => hintCast r) }) 1 q4 7 rfl rfl
                                                                                                have q9 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q8)
                                                                                                let q11 := Tropic.Step.two q3
                                                                                                have q14 := fun (q12 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q12)
                                                                                                have q16 := Tropic.Mag.ofUnit q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                  Scale.R.val p) fun h => hintCast r) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9
                                                                                                have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                  Scale.R.val p) fun h => hintCast r) }) 0 q7 7 rfl rfl
                                                                                                have q22 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                  Scale.R.val p) fun h => hintCast r) }) 2 (Scale.R.val p) 7 rfl rfl
                                                                                                have q26 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                  Scale.R.val p) fun h => hintCast r) }) 3 (hintCast r) 7 rfl rfl
                                                                                                have q27 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                                                                                  Scale.R.val p) fun h => hintCast r) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 7 3))))) 7 rfl rfl
                                                                                                have q29 := fun (q1 : ¬Scale.Mod G (hintCast r)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (hintCast r) q4 q1 :);
                                                                                                  have q6 := (Tropic.Step.cmp_link q3 (Scale.R.val p) (hintCast r) q4 m q5 :); have q20 := (fun (q10 : Tropic.Cmp q3 q11 q7 q4) =>
                                                                                                  have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 7 rfl rfl) _ _ q8 q10 q14 (Tropic.Mag.twoMark q3 (Scale.v G)) :);
                                                                                                  have q17 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q15)
                                                                                                  (@Tropic.checked q3 _ _ 7 rfl rfl) :); have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ q8 m q5 q17 :);
                                                                                                  have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) q1 q6 _ q18 (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                                                                                                  (Tropic.Mag.finish _ _ q19 :) :); have q23 := (Tropic.Mag.weak _ _ _ q11 _ _ q21 _ _ q22 (Tropic.Step.cost_ub _ _ q20) q14
                                                                                                  (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q3 _ _ _ _ _ q22 q4 _ q8
                                                                                                  (@Scale.R.mod G p) (@Tropic.Step.cmp_link q3 q11 q7 _ (Tropic.Step.cost_ub _ _ q20) q14) (@Tropic.Mag.rootMark q3 _)) :);
                                                                                                  have q25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q24)
                                                                                                  (@Tropic.checked q3 _ _ 7 rfl rfl) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q26 q1 q6 _
                                                                                                  (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q8 m q5 q25) q27 :); (Tropic.Mag.finish _ _ q28 :)
                                                                                                exact Classical.byContradiction q29))
  have : G.res (hcard I) ≼ₐ[p] 1 := by unfold I; rw [ZSeg.card]; push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                             let q2 : (Hy ℝ) := hintCast r + 1
                                                                             let q3 := q2 - -hintCast r
                                                                             let q4 := max q3 0
                                                                             let q5 := Scale.res G q4
                                                                             have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                             let q9 := Tropic.Step.one q8
                                                                             let q11 := Scale.R.val q5
                                                                             let q15 := Tropic.Step.two q8
                                                                             let q17 := q4 - q11
                                                                             let q18 := Tropic.Step.zero q8
                                                                             let q19 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q17) fun h => q9) (Tropic.fork q8 2 (fun h =>
                                                                                                                q11) (Tropic.fork q8 3 (fun h => q4) fun h => Tropic.Op.sub q8 q4 q18))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q18)
                                                                               (Tropic.fork q8 6 (fun h => hintCast r) fun h => q2)) (Tropic.fork q8 8 (fun h => -hintCast r) (Tropic.fork q8 9 (fun h => q3) fun h =>
                                                                               Tropic.Op.sub q8 q4 q3))) }
                                                                             have q20 := Tropic.spot_intro q8 q19 6 (hintCast r) 19 rfl rfl
                                                                             have q24 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                               (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                             have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ q20 q9 _ (Tropic.spot_intro q8 q19 1 q9 19 rfl rfl) q2 _
                                                                               (@Tropic.spot_intro q8 q19 7 q2 19 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _
                                                                               (@Tropic.spot_intro q8 q19 8 _ 19 rfl rfl) _ _ q20 q18 _ (@Tropic.spot_intro q8 q19 5 q18 19 rfl rfl) (@Tropic.Op.negRow q8 _)))
                                                                             have q29 := Tropic.spot_intro q8 q19 8 (-hintCast r) 19 rfl rfl
                                                                             have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 9 q3 19 rfl rfl) _ _ q29 _ _ (Tropic.spot_intro q8 q19 7 q2 19 rfl rfl) (Tropic.Op.subRow q8 q2
                                                                               (-hintCast r))
                                                                             have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 10 _ 19 rfl rfl) q3 _
                                                                               (Tropic.spot_intro q8 q19 9 q3 19 rfl rfl) q4 _ (Tropic.spot_intro q8 q19 3 q4 19 rfl rfl) (@Tropic.Op.subRow q8 q4 q3)))
                                                                             have q32 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q31)
                                                                             have q33 := Tropic.Lin.ofGood _ _ false q4 true _ _ (Tropic.spot_intro q8 q19 5 q18 19 rfl rfl) rfl
                                                                             have q34 := Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q33
                                                                             have q41 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 4 _ 19 rfl rfl) q18 _
                                                                               (Tropic.spot_intro q8 q19 5 q18 19 rfl rfl) q4 _ (Tropic.spot_intro q8 q19 3 q4 19 rfl rfl) (@Tropic.Op.subRow q8 q4 q18)))
                                                                             have q42 := Tropic.Lin.ofGood _ _ false q4 false _ _ (Tropic.spot_intro q8 q19 5 q18 19 rfl rfl) rfl
                                                                             have q56 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                               (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))) 19 rfl rfl
                                                                             have q66 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 q17 _ (@Tropic.spot_intro q8 q19 0 q17 19 rfl rfl) q11 _
                                                                               (Tropic.spot_intro q8 q19 2 q11 19 rfl rfl) q4 _ (Tropic.spot_intro q8 q19 3 q4 19 rfl rfl) (@Tropic.Op.subRow q8 q4 q11)))
                                                                             have q75 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                               (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                             have q77 := fun (q1 : ¬Grow p q5 1) => have q12 := (fun (q10 : Tropic.Cmp q8 (Scale.R.val p) q11 q9) => q1 (@Iff.mpr _ _ (@RTrop.grow G p q5 _) q10) :);
                                                                               have q13 := (Tropic.Step.cmp_link q8 (Scale.v G) q11 q9 (@Scale.R.mod G q5) (Tropic.Step.cmp_z _ _ _ _ q12) :); have q26 := (fun (q16 : Tropic.Cmp q8 q15 q11
                                                                               (hintCast r)) => have q21 := (Tropic.Step.cmp_link _ _ _ _ q16 (Tropic.Step.cmp_z _ _ _ _ q12) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _
                                                                               (Tropic.spot_intro q8 q19 1 q9 19 rfl rfl) m q21 (Tropic.Mag.rootMark q8 (Scale.R.val p)) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                               (Tropic.spot_intro q8 q19 2 q11 19 rfl rfl) _ _ q20 q16 (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q8 (Scale.R.val p)) :);
                                                                               have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 2 q11 19 rfl rfl) q12 q13 _
                                                                               (Tropic.Mag.plus _ _ _ _ q22 _ q23) q24 :); (Tropic.Mag.finish _ _ q25 :) :); have q58 := (fun (q14 : Tropic.Cmp q8 q15 q11 q4) => have q37 := (fun
                                                                               (q35 : Tropic.Cmp q8 q15 q4 q9) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q9 19 rfl rfl) _ _
                                                                               (Tropic.spot_intro q8 q19 2 q11 19 rfl rfl) q12 q13 _ (@Tropic.Mag.plus q8 q19 _ _ (@Tropic.Mag.weak q8 q19 _ q15 q11 _
                                                                               (Tropic.spot_intro q8 q19 2 q11 19 rfl rfl) q4 _ (Tropic.spot_intro q8 q19 3 q4 19 rfl rfl) q14 (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q8
                                                                               (Scale.R.val p))) _ (@Tropic.Mag.weak q8 q19 _ q15 q4 _ (Tropic.spot_intro q8 q19 3 q4 19 rfl rfl) q9 _ (Tropic.spot_intro q8 q19 1 q9 19 rfl rfl) q35
                                                                               (@Tropic.Step.cmp_link q8 q15 q11 q4 q14 (Tropic.Step.cmp_z _ _ _ _ q12)) (Tropic.Mag.twoMark q8 (Scale.R.val p)))) (@Tropic.checked q8 q19 _ 19 rfl rfl) :);
                                                                               (Tropic.Mag.finish _ _ q36 :) :); have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q19 1 q9 19 rfl rfl) q37 :);
                                                                               have q45 := (Tropic.Step.cmp_link _ _ _ _ q14 (Tropic.Step.cmp_z _ _ _ _ q12) :); have q47 := (fun (q40 : ¬Tropic.Good q8 false false
                                                                               (Tropic.Op.sub q8 q4 q3)) => have q43 := (Tropic.Lin.ofGood _ _ false q4 false _ _ (@Tropic.spot_intro q8 q19 4 _ 19 rfl rfl)
                                                                               (Tropic.Op.maxComp q8 q3 q18 q40) :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q42 (Tropic.Pack.spot (Nat.pow 19 4)) q43 :);
                                                                               (Tropic.Lin.finish q8 q19 false q4 false (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q8 q19 3 q4 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 0
                                                                               (@Tropic.checked q8 q19 _ 19 rfl rfl) q45 :) :); have q48 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q8 q19 10 _ 19 rfl rfl)
                                                                               (Classical.byContradiction q47) :); have q52 := (fun (q27 : ¬Tropic.Cmp q8 q15 q4 (hintCast r)) => have q39 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                                                               (Nat.pow 19 6)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q20 q27) 2 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ q39 (Tropic.Pack.spot (Nat.pow 19 10)) q48 :);
                                                                               have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) q38 _ q49 :); (Tropic.Lin.finish q8 q19 false q4 false (Tropic.Pack.spot (Nat.pow 19 3))
                                                                               (Tropic.spot_intro q8 q19 3 q4 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 19 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 19 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                                                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 2) (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q50) 0
                                                                               (@Tropic.checked q8 q19 _ 19 rfl rfl) q45 :) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q45 :);
                                                                               have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 2 q11 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 3 q4 19 rfl rfl) q14
                                                                               (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rootMark q8 q15) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 3 q4 19 rfl rfl) _ _ q20
                                                                               (Classical.byContradiction q52) q45 (Tropic.Mag.rootMark q8 q15) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _
                                                                               (Tropic.spot_intro q8 q19 2 q11 19 rfl rfl) q26 q53 _ (Tropic.Mag.plus _ _ _ _ q54 _ q55) q56 :); (Tropic.Mag.finish _ _ q57 :) :); have q62 := (fun
                                                                               (q6 : ¬Tropic.Cmp q8 (Scale.v G) q4 q9) => have q59 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q8 q19 3 q4 19 rfl rfl) _ _
                                                                               (Tropic.spot_intro q8 q19 2 q11 19 rfl rfl) q58 (Tropic.Step.cmp_z _ _ _ _ q6) :); have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ _ _ q11 _
                                                                               (@Tropic.spot_intro q8 _ 2 q11 19 rfl rfl) q9 _ (@Tropic.spot_intro q8 _ 1 q9 19 rfl rfl) (@Scale.R.mod G q5) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                                               (@Tropic.Mag.rootMark q8 _)) _ q59 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 1 q9 19 rfl rfl) _ _
                                                                               (@Tropic.spot_intro q8 _ 3 q4 19 rfl rfl) q6 q13 _ q60 (@Tropic.checked q8 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :);
                                                                               have q63 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q62) :); have q64 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q17)
                                                                               (@Iff.refl _) q63 :); have q67 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q19 3 q4 19 rfl rfl) q58 :); have q71 := (fun
                                                                               (q65 : ¬Tropic.Cmp q8 q15 q11 q17) => have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q19 0 q17 19 rfl rfl) q65 :);
                                                                               have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q67 (Tropic.Pack.spot (Nat.pow 19 0)) q68 :);
                                                                               (Tropic.Lin.finish q8 q19 false q11 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q8 q19 2 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q69) 0
                                                                               (@Tropic.checked q8 q19 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q12) :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71)
                                                                               (Tropic.Step.cmp_z _ _ _ _ q12) :); have q73 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q8 q19 1 q9 19 rfl rfl) _ _
                                                                               (Tropic.spot_intro q8 q19 2 q11 19 rfl rfl) q12 q13 :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 2 q11 19 rfl rfl) _ _
                                                                               (Tropic.spot_intro q8 q19 0 q17 19 rfl rfl) (Classical.byContradiction q71) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q8 (Scale.v G)) :);
                                                                               have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q17 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q9 19 rfl rfl) q64 q72 _
                                                                               (Tropic.Mag.plus _ _ _ _ q73 _ q74) q75 :); (Tropic.Mag.finish _ _ q76 :)
                                                                             exact Classical.byContradiction q77)
  have b :
      ((X+Y).cut t).leak (Z.cut t) ≤
      Scale.sum (fun i : I =>
        (X.cut (ZSeg.val i) ⊓ Y.cut (t-ZSeg.val i:ℤˢ)).leak (Z.cut t)) := by
    unfold Cut.leak
    rw [@mean_sum]; swap; · exact fun I_1 => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_leak J_1) (Plot.app (E.legal_V J_1) a_1)) (Plot.app (Plot.app (Cut.legal_val J_1) (Plot.app
                              (Plot.app (Cut.legal_inf J_1) (Plot.app (Plot.app (legal_cut J_1) (legal_auto X J_1)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
                              (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                              ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ)
                              (fixed ℤ) Transfer.Prog.empty (-r)) r) J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))))))) (Plot.app (Plot.app (legal_cut J_1) (legal_auto Y J_1))
                              (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read
                              ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ)
                              (fixed ℤ) Transfer.Prog.empty t) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                              ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ)
                              (fixed ℤ) Transfer.Prog.empty (-r)) r) J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))))))))) a_1)) (Plot.app (Plot.app (Cut.legal_val J_1) (legal_auto
      (cut Z ↑t) J_1)) a_1)
    exact (stat_mean (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto (cut (X + Y) ↑t) J)) a)) (Plot.app (Plot.app
      (Cut.legal_val J) (legal_auto (cut Z ↑t) J)) a)) E _).le (stat_mean (l := by 
                                                                                                                                                                                                                                                                                                                           (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                                                                                                                                                                                                            rename_i qi1
                                                                                                                                                                                                                                                                                                                            have q22 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)))
                                                                                                                                                                                                                                                                                                                            have q34 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℤ)))
                                                                                                                                                                                                                                                                                                                            exact fun (q1 : Probe) => have q46 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El E.Ω) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q2 :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum G q2) q6) (fun (q7 : NSA.Obj.El q2.obj) => qi1) (plot_proof (fun (q7 : NSA.Obj.El q2.obj) => qi1)) :); have q44 := (fun (q9 : Probe) (q10 : NSA.Obj.El (Arr q9.obj q2.obj)) (q11 : NSA.Obj.El q9.obj → NSA.Obj.El I) (q12 : Plot q11) => have q13 := (Plot.app (@legal_ieval_const q9.obj q2.obj q10 q9) (plot_id q9) :); have q14 := (Plot.app (@legal_V G κ C E q9) (Plot.app (Plot.asLegal q5 q9) q13) :); have q15 := (Plot.app (@legal_cut G κ C E q9) (@legal_auto _ _ _ (@instAllLegal G κ C E) X q9) :); have q18 := (fun (q16 : NSA.Obj.El q9.obj) => @hintCast._proof_1 ℝ Real.instIntCast (ZSeg.val (q11 q16)) :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q9 :); have q21 := (fun (q20 : NSA.Obj.El q9.obj) => @ZSeg.val._proof_1 (-r) r (q11 q20) :); have q23 := (@legal_auto _ _ _ q22 (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty (-r)) r) q9 :); have q24 := (Transfer.Prog.plot_push _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) q23 q12 :); have q25 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q11 i)) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q24) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q15 (fun i => hintCast (ZSeg.val (q11 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q25) :); have q27 := (Plot.app (@legal_cut G κ C E q9) (@legal_auto _ _ _ (@instAllLegal G κ C E) Y q9) :); have q30 := (fun (q28 : NSA.Obj.El q9.obj) => @hintCast._proof_1 ℝ Real.instIntCast (t - ZSeg.val (q11 q28)) :); have q33 := (fun (q31 : NSA.Obj.El q9.obj) => @instSubHy._proof_1 ℤ Int.instSub t (ZSeg.val (q11 q31)) :); have q35 := (@legal_auto _ _ _ q34 (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty t) q9 :); have q36 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q11 i)) q35 (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q24) :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q36) :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ q27 (fun i => hintCast (t - ZSeg.val (q11 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q37) :); have q39 := (Plot.app (Plot.app (@Cut.legal_inf G κ C E q9) q26) q38 :); have q40 := (Plot.app (Plot.app (@Cut.legal_val G κ C E q9) q39) (Plot.app (Plot.asLegal q5 q9) q13) :); have q41 := (Plot.app (Plot.app (@Sub.legal_leak G κ C q9) q14) q40 :); have q42 := (@legal_auto _ _ _ (@Cut.instAllLegal G κ C E) (cut Z (hintCast t)) q9 :); have q43 := (Plot.app (Plot.app (@Cut.legal_val G κ C E q9) q42) (Plot.app (Plot.asLegal q5 q9) q13) :); (Plot.app q41 q43 :) :); have q45 := (@plot_fun q2 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Sub.leak ((cut X (hintCast (ZSeg.val i_1)) ⊓ cut Y (hintCast (t - ZSeg.val i_1))).val (q4 i)) ((cut Z (hintCast t)).val (q4 i))) q44 :); (Plot.app q8 q45 :) :); (@plot_fun q1 (fun i => NSA.Obj.El E.Ω) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn E.Ω) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El q1.obj) (w : NSA.Obj.El E.Ω) => Scale.sum fun (i : NSA.Obj.El I) => Sub.leak ((cut X (hintCast (ZSeg.val i)) ⊓ cut Y (hintCast (t - ZSeg.val i))).val w) ((cut Z (hintCast t)).val w)) q46 :))) E _) (by
      intro w
      dsimp only [_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val]
      rw [(x w).add_cut ((neg_nonpos.mpr n).trans n)]
      exact Sub.join_leak (hU := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto (E.V w) J)) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto (E.V w) J)) (legal_auto
                                      (X.val w) J)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
                                      ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto
                                      (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty (-r)) r) J) a)))))) (Plot.app (Plot.app (Plot.app
        (Flag.legal_cut J) (legal_auto (E.V w) J)) (legal_auto (Y.val w) J)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J)
        (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ)
        (fixed ℤ) Transfer.Prog.empty t) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ =>
        ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty (-r)) r) J) a)))))))) ..)
  rw [Ray.high,Ray.high,wall_le]
  suffices Scale.sum (fun i : I =>
        (X.cut (ZSeg.val i) ⊓ Y.cut (t-ZSeg.val i:ℤˢ)).leak (Z.cut t)) =ₐ[p] 0 by (set_option backward.isDefEq.respectTransparency false in
                                                                                   rename_i qi1 _
                                                                                   let q2 := cut (X + Y) (hintCast t)
                                                                                   have q4 := @Scale.instIsStrictOrderedRingR G
                                                                                   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                                                                   let q6 := Cut.leak q2 (cut Z (hintCast t))
                                                                                   let q7 := Scale.sum fun (i : NSA.Obj.El I) => Cut.leak (cut X (hintCast (ZSeg.val i)) ⊓ cut Y (hintCast (t - ZSeg.val i))) (cut Z (hintCast t))
                                                                                   let q8 := q7 - OfNat.ofNat (nat_lit 0)
                                                                                   let q9 := Tropic.Step.one q5
                                                                                   let q10 := Tropic.Op.sub q5 q6 q7
                                                                                   let q11 := Tropic.Step.zero q5
                                                                                   let q12 : (Tropic.Basis q5) := { base := nat_lit 11, env := Tropic.fork q5 (nat_lit 2) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q8) (Tropic.fork q5
                                                                                                                      (nat_lit 1) (fun (h : ℕ) => q9) fun (h : ℕ) => q6)) (Tropic.fork q5 (nat_lit 3) (fun (h : ℕ) => q10) (Tropic.fork q5
                                                                                     (nat_lit 4) (fun (h : ℕ) => q7) fun (h : ℕ) => q11)) }
                                                                                   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q7 11 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q5 q12 2 q6 11 rfl rfl) (Tropic.Op.subRow q5 q6 q7)
                                                                                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 5 q11 11 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q5 q12 4 q7 11 rfl rfl) (Tropic.Op.subRow q5 q7 q11)
                                                                                   have q15 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                                                                   have q16 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q11)
                                                                                   have q17 := Tropic.Lin.ofGood q5 q12 true q6 true q11 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q5 q12 5 q11 11 rfl rfl) q16
                                                                                   have q18 := Tropic.Lin.plus q5 q12 true q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                                     (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                     (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q17
                                                                                   have q19 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q6 q7) b
                                                                                   have q20 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q12 3 q10 11 rfl rfl) q19
                                                                                   have q26 := @Iff.mp _ (¬Tropic.Cmp q5 p q9 q8) (@Iff.refl _) this
                                                                                   have q37 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                                                     (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                                                   have q39 := fun (q1 : ¬Cut.Below p q2 (cut Z (hintCast t))) => have q25 := (fun (q24 : ¬Tropic.Cmp q5 p q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
                                                                                     have q29 := (fun (q23 : Tropic.Good q5 true true q6) => have q27 := (Tropic.Step.sign_zero q5 q6 (@Cut.nonneg G κ C E q2 (cut Z (hintCast t))) q23 :);
                                                                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q26) q27 :) :); have q31 := (fun
                                                                                     (q3 : ¬Tropic.Promo q5 true q6 q8) => have q21 := (Tropic.Lin.ofNotPromo q5 q12 q6 true q8 (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                     (Tropic.spot_intro q5 q12 0 q8 11 rfl rfl) q3 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q20
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q21 :); (Tropic.Lin.finish q5 q12 true q6 true (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                     (@Tropic.spot_intro q5 _ 2 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                     (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q22) 0 (@Tropic.checked q5 q12 _ 11 rfl rfl) q29 :) :); have q32 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                     (Classical.byContradiction q31) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q26) :);
                                                                                     have q34 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q32 q33 :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                     (Tropic.spot_intro q5 q12 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q6 11 rfl rfl) (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q26)
                                                                                     (Tropic.Mag.rootMark q5 p) :); have q36 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ (Tropic.spot_intro q5 q12 2 q6 11 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q5 q12 0 q8 11 rfl rfl) q32 q33 (Tropic.Mag.twoMark q5 p) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                     (Tropic.spot_intro q5 q12 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q9 11 rfl rfl) q26 q34 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) q37 :);
                                                                                     (Tropic.Mag.finish _ _ q38 :)
                                                                                   exact Classical.byContradiction q39)
  (suffices q0 : ∀ (i : NSA.Obj.El I), AlmostEq p (Cut.leak (cut X (hintCast (ZSeg.val i)) ⊓ cut Y (hintCast (t - ZSeg.val i))) (cut Z (hintCast t))) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q11 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)))
      have q23 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℤ)))
      have q31 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@legal_cut G κ C E q1) (@legal_auto _ _ _ (@instAllLegal G κ C E) X q1) :); have q7 := (fun (q5 : NSA.Obj.El q1.obj) =>
        @hintCast._proof_1 ℝ Real.instIntCast (ZSeg.val (q2 q5)) :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q10 := (fun (q9 : NSA.Obj.El q1.obj) => @ZSeg.val._proof_1 (-r) r
        (q2 q9) :); have q12 := (@legal_auto _ _ _ q11 (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty (-r)) r) q1 :);
        have q13 := (Transfer.Prog.plot_push _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) q12 q3 :); have q14 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q2 i)) q8 (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q13) :);
        have q15 := (@Plot.app _ _ _ _ _ _ _ _ q4 (fun i => hintCast (ZSeg.val (q2 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q7 q14) :); have q16 := (Plot.app (@legal_cut G κ C E q1) (@legal_auto _ _ _ (@instAllLegal G κ C E) Y q1) :);
        have q19 := (fun (q17 : NSA.Obj.El q1.obj) => @hintCast._proof_1 ℝ Real.instIntCast (t - ZSeg.val (q2 q17)) :); have q22 := (fun (q20 : NSA.Obj.El q1.obj) => @instSubHy._proof_1 ℤ Int.instSub t (ZSeg.val (q2 q20)) :);
        have q24 := (@legal_auto _ _ _ q23 (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty t) q1 :); have q25 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q2 i)) q24
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q13) :); have q26 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q8 (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q25) :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ q16 (fun i => hintCast (t - ZSeg.val
        (q2 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q19 q26) :); have q28 := (Plot.app (Plot.app (@Cut.legal_inf G κ C E q1) q15) q27 :); have q29 := (@legal_auto _ _ _ (@Cut.instAllLegal G κ C E) (cut Z (hintCast t)) q1 :);
        (Plot.app (Plot.app (@Cut.legal_leak G κ C E q1) q28) q29 :)
      have q32 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Cut.leak (cut X (hintCast
        (ZSeg.val i)) ⊓ cut Y (hintCast (t - ZSeg.val i))) (cut Z (hintCast t))) q31
      have q33 := @Scale.small_hFinite _ _ qi1
      have q34 := @testable_sub _ (HFinset.pred (HFinset.univ I)) (@Scale.Small.testable _ _ qi1)
      have q35 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q34
      have q36 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      have q37 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ I))) (fun i => Cut.leak (cut X (hintCast (ZSeg.val i)) ⊓ cut Y (hintCast (t - ZSeg.val i))) (cut Z
        (hintCast t))) q32
      have q38 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ I)))
      have q39 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q35 q36 _ (@instSupportCount I (HFinset.univ I))
      have q40 := @Scale.instIsStrictOrderedRingR G
      have q41 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q33 q36
      have q42 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q33 (@Scale.Small.testable _ _ qi1) q36
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay Scale.sum false p) _ _ _ _ q37 q38 this q0)); intro i
  have a := h (ZSeg.val i) (t-ZSeg.val i)
  rw [add_sub_cancel,Ray.high,Ray.high,Ray.high,← wall_inf,wall_le] at a
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Cut.leak (cut X (hintCast (ZSeg.val i)) ⊓ cut Y (hintCast (t - ZSeg.val i))) (cut Z (hintCast t))
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := q2 - 0
   have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Step.zero q5) }) 2 q6 7 rfl rfl
   have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Step.zero q5) }) 3 (Tropic.Step.zero q5) 7 rfl rfl
   have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Step.zero q5) }) 0 q2 7 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q5 q2 (Tropic.Step.zero q5))
   have q11 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q10)
   have q12 := Tropic.Lin.ofGood _ _ false q6 false _ _ q8 rfl
   have q17 := @Iff.mp _ (¬Tropic.Cmp q5 p (Tropic.Step.one q5) q2) (@Iff.refl _) a
   have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Step.zero q5) }) 1 (Tropic.Step.one q5) 7 rfl rfl
   have q24 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Step.zero q5) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q26 := fun (q1 : ¬AlmostEq p q2 0) => have q16 := (fun (q15 : ¬Tropic.Cmp q5 p (Tropic.Step.one q5) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16)
     (Tropic.Step.cmp_z _ _ _ _ q17) :); have q20 := (fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q6 q2) => have q13 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q9 q3 :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 7 3)) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q13 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 2 q6 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q14) 0
     (@Tropic.checked q5 _ _ 7 rfl rfl) q18 :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q18 :); have q23 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ p p _ _ q22 q6 _ q7
     (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.rootMark q5 p)) _ (@Tropic.Mag.weak q5 _ p _ q6 _ q7 q2 _ q9 (Classical.byContradiction q20) q18 (@Tropic.Mag.twoMark q5 p)) :);
     have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q22 q17 q21 _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
   exact Classical.byContradiction q26)

end Ray
variable {p : G.R} {X X' Y Y' Z Z' : E.Ray}
namespace Bay

/-- Paired integral rays. -/
structure Wave (F : Bay E p) (X X' : E.Ray) : Prop where
  beam : F.Beam X X'
  fst : X.Whole p
  snd : X'.Whole p

namespace Wave
variable {F : Bay E p}

theorem zero : F.Wave 0 0 := ⟨.zero,.zero,.zero⟩

theorem symm (x : F.Wave X X') : F.Wave X' X := ⟨x.beam.symm,x.snd,x.fst⟩

theorem add (x : F.Wave X X') (y : F.Wave Y Y') : F.Wave (X+Y) (X'+Y') :=
  ⟨x.beam.add y.beam,x.fst.add y.fst,x.snd.add y.snd⟩

theorem compl (x : F.Wave X X') : Ray.OppBits p X X' :=
  x.beam.opp.bits x.fst.integral x.snd.integral

theorem split (x : F.Wave X X') (y : F.Wave Y Y') : Ray.SplitBits p X Y Y' :=
  Ray.beam_bits y.beam x.beam.fst y.fst y.snd x.fst

theorem eq (x : F.Wave X X') (y : F.Wave Y Y')
    (a : ∀ i, X.high p i ≤ Y.high p i) (b : ∀ i, X'.high p i ≤ Y'.high p i) : X ≈ᵣ[p] Y := by
  apply Ray.near_of_high x.fst y.fst
  intro i
  apply wall_eq_of_dim (a i)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Cut.dim (Ray.cut Y (hintCast i))
   let q3 := Cut.dim (Ray.cut X (hintCast i))
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := q2 - q3
   let q7 := max q6 0
   let q8 := Tropic.Step.zero q5
   let q9 := Tropic.Op.sub q5 q7 q8
   let q10 : (Hy ℝ) := hintCast (1 - i)
   let q11 := q3 + Cut.dim (Ray.cut X' q10) - 1
   let q12 := Tropic.Step.one q5
   let q13 := q2 + Cut.dim (Ray.cut Y' q10) - 1
   let q14 := max (Cut.dim (Ray.cut X' q10) - Cut.dim (Ray.cut Y' q10)) 0
   let q15 : (Tropic.Basis q5) := { base := 35, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q8) (Tropic.fork q5 2 (fun h => q7) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4
                                      (fun h => q12) fun h => q13) (Tropic.fork q5 6 (fun h => q6) fun h => q3))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => q2) fun h => Tropic.Op.sub q5 q7 q6) (Tropic.fork q5 10
     (fun h => Cut.dim (Ray.cut X' q10)) fun h => q3 + Cut.dim (Ray.cut X' q10))) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Cut.dim (Ray.cut Y' q10)) fun h => q2 + Cut.dim (Ray.cut Y' q10)) (Tropic.fork q5 14 (fun h => Cut.dim
     (Ray.cut X' q10) - Cut.dim (Ray.cut Y' q10)) (Tropic.fork q5 15 (fun h => Tropic.Op.sub q5 q14 (Cut.dim (Ray.cut X' q10) - Cut.dim (Ray.cut Y' q10))) fun h => q14)))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 0 q9 35 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q8 35 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q7 35 rfl rfl) (Tropic.Op.subRow q5 q7 q8)
   have q17 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q15 1 q8 35 rfl rfl) rfl
   let q20 := Tropic.Step.two q5
   have q21 := @Iff.mp _ (¬Tropic.Cmp q5 p q12 q14) (@Iff.refl _) (wall_dim_le (b (1 - i)))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q6 _ (@Tropic.spot_intro q5 q15 6 q6 35 rfl rfl) q3 _ (@Tropic.spot_intro q5 q15 7 q3 35 rfl rfl) q2 _ (@Tropic.spot_intro q5 q15 8 q2 35 rfl rfl)
     (@Tropic.Op.subRow q5 q2 q3))) _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 9 _ 35 rfl rfl) q6 _ (@Tropic.spot_intro q5 q15 6 q6 35 rfl rfl) q7 _ (Tropic.spot_intro q5 q15 2 q7 35 rfl rfl) (@Tropic.Op.subRow q5 q7 q6))
   have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzPlus q5 q15 _ (Tropic.Lin.rzNeg _ _ _ q16) _ (@Tropic.Lin.radd q5 q15 q3 _ (@Tropic.spot_intro q5 q15 7 q3 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 10 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro q5 q15 11 _ 35 rfl rfl) rfl))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q11 _ (@Tropic.spot_intro q5 q15 3 q11 35 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 4 q12 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 11 _ 35 rfl rfl)
     (@Tropic.Op.subRow q5 _ q12))) _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q2 _ (@Tropic.spot_intro q5 q15 8 q2 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 12 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro q5 q15 13 _ 35 rfl rfl) rfl))
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 14 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 12 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 10 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 14 _ 35 rfl rfl) q14 _ (Tropic.spot_intro q5 q15 16 q14 35 rfl rfl) (@Tropic.Op.subRow q5 q14 _)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q15 q13 _ (@Tropic.spot_intro q5 q15 5 q13 35 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 4 q12 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 13 _ 35 rfl rfl)
     (@Tropic.Op.subRow q5 _ q12)) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27)
   have q29 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q8)
   have q30 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q15 1 q8 35 rfl rfl) q29
   have q42 := @Iff.mp _ (¬Tropic.Cmp q5 p q12 q11) (@Iff.refl _) (wall_compl_dim (compl x i))
   have q50 := @Iff.mp _ (¬Tropic.Cmp q5 p q12 q13) (@Iff.refl _) (wall_compl_dim (compl y i))
   have q58 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q15 15 _ 35 rfl rfl) (@Tropic.Op.maxX q5 _ q8)
   have q74 := fun (q1 : ¬AlmostLE p q2 q3) => have q33 := (fun (q32 : ¬Tropic.Cmp q5 p q12 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33)
     (Tropic.Step.cmp_z _ _ _ _ q21) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 4 q12 35 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q7 35 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q21)
     (Tropic.Mag.rootMark q5 p) :); have q70 := (fun (q19 : Tropic.Cmp q5 q20 q7 q9) => have q36 := (fun (q31 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => Tropic.Step.cmp_link _ _ _ _ q19 q34
     (Tropic.Op.maxComp q5 q6 q8 q31) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q5 q15 9 _ 35 rfl rfl) q37 :);
     have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 1)) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q28) _ q39 :);
     have q47 := (fun (q41 : Tropic.Promo q5 false q9 q11) => have q43 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.promo_cmp _ _ _ _ q41) (Tropic.Step.cmp_link _ _ _ _ q19 q34) :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _
     (@Tropic.Mag.plus q5 q15 p _ (@Tropic.Mag.weak q5 q15 p q20 q7 _ (Tropic.spot_intro q5 q15 2 q7 35 rfl rfl) q9 _ (Tropic.spot_intro q5 q15 0 q9 35 rfl rfl) q19 q34 (@Tropic.Mag.twoMark q5 p)) _ (@Tropic.Mag.weak q5 q15 p q20 q9 _
     (Tropic.spot_intro q5 q15 0 q9 35 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 3 q11 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q41) (Tropic.Step.cmp_link _ _ _ _ q19 q34) (@Tropic.Mag.twoMark q5 p))) :);
     have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q11 35 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q12 35 rfl rfl) q42 q43 _ q45 (@Tropic.checked q5 q15 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :);
     have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q11 35 rfl rfl) q47 :); have q54 := (fun (q49 : Tropic.Promo q5 true q9 q13) => have q51 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.promo_cmp _ _ _ _ q49)
     (Tropic.Step.cmp_link _ _ _ _ q19 q34) :); have q52 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q5 q15 p _ (@Tropic.Mag.weak q5 q15 p q20 q7 _ (Tropic.spot_intro q5 q15 2 q7 35 rfl rfl) q9 _
     (Tropic.spot_intro q5 q15 0 q9 35 rfl rfl) q19 q34 (@Tropic.Mag.twoMark q5 p)) _ (@Tropic.Mag.weak q5 q15 p q20 q9 _ (Tropic.spot_intro q5 q15 0 q9 35 rfl rfl) q13 _ (Tropic.spot_intro q5 q15 5 q13 35 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q49) (Tropic.Step.cmp_link _ _ _ _ q19 q34) (@Tropic.Mag.twoMark q5 p))) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q13 35 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 4 q12 35 rfl rfl) q50 q51 _ q52 (@Tropic.checked q5 q15 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q13 35 rfl rfl) q54 :);
     have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 3)) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) q55 :); have q63 := (fun (q61 : Tropic.Good q5 true true q9) => have q62 := (Tropic.Step.sign_zero _ q9
     (Tropic.Op.maxY q5 q6 q8) q61 :); (Tropic.Step.cmp_link _ _ _ _ q19 q34 q62 :) :); have q65 := (fun (q22 : ¬Tropic.Promo q5 true q9 q14) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 16 q14 35 rfl rfl) q22 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) q57 (Tropic.Pack.spot (Nat.pow 35 15)) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ q40 _
     (Tropic.Lin.plus _ _ _ _ _ q56 _ q59) :); (Tropic.Lin.finish q5 q15 true q9 true (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.spot_intro q5 q15 0 q9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
     (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot
     (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 16))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.spot (Nat.pow 35 15))))) q60 0 (@Tropic.checked q5 q15 _ 35 rfl rfl) q63 :) :);
     have q66 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65) :); have q67 := (Tropic.Step.cmp_link _ q20 _ _ q66 (Tropic.Step.cmp_link _ _ _ _ q19 q34) :); have q68 := (Tropic.Mag.plus _ _ _ _ q44 _
     (@Tropic.Mag.plus q5 q15 p _ (@Tropic.Mag.weak q5 q15 p q20 q7 _ (Tropic.spot_intro q5 q15 2 q7 35 rfl rfl) q9 _ (Tropic.spot_intro q5 q15 0 q9 35 rfl rfl) q19 q34 (@Tropic.Mag.twoMark q5 p)) _ (@Tropic.Mag.weak q5 q15 p q20 q9 _
     (Tropic.spot_intro q5 q15 0 q9 35 rfl rfl) q14 _ (Tropic.spot_intro q5 q15 16 q14 35 rfl rfl) q66 (Tropic.Step.cmp_link _ _ _ _ q19 q34) (@Tropic.Mag.twoMark q5 p))) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 16 q14 35 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q12 35 rfl rfl) q21 q67 _ q68 (@Tropic.checked q5 q15 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :);
     have q71 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q15 0 q9 35 rfl rfl) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 1)) q18 (Tropic.Pack.spot (Nat.pow 35 0)) q71 :);
     (Tropic.Lin.finish q5 q15 false q7 false (Tropic.Pack.spot (Nat.pow 35 2)) (@Tropic.spot_intro _ _ 2 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
        (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q72) 0
        (@Tropic.checked q5 q15 _ 35 rfl rfl) q34 :)
   exact Classical.byContradiction q74)

theorem add_iff (x : F.Wave X X') (y : F.Wave Y Y') (z : F.Wave Z Z') :
    X + Y ≈ᵣ[p] Z ↔ Ray.Horn p X Y Z ∧ Ray.Horn p X' Y' Z' :=
  ⟨fun e => ⟨Ray.horn e x.fst y.fst z.fst,
    Ray.horn ((x.add y).beam.dual z.beam e) x.snd y.snd z.snd⟩,
   fun h => (x.add y).eq z (h.1.high x.fst) (h.2.high x.snd)⟩

end Wave
end Bay

theorem Curve.Whole.flip {f : Curve G} (h : f.Whole) : f.flip.Whole := by
  intro x; rw [Curve.flip_run,← hintCast_neg,← h,← hintCast_neg]
  (suffices q0 : ∀ (capture : ℝ), @Eq ℝ (@Int.cast ℝ _ (@Int.floor ℝ _ _ _ (@Int.cast ℝ Real.instRing.toAddGroupWithOne.toIntCast (-⌊capture⌋)))) (@Int.cast ℝ Real.instRing.toAddGroupWithOne.toIntCast (-⌊capture⌋)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := f.run (hintCast (-x))
      let q5 := hfloor q4
      let q6 := -q5
      let q7 : (Hy ℝ) := hintCast q6
      let q8 := hfloor q7
      have q9 := @hintCast._proof_1 ℝ Real.instRing.toAddGroupWithOne.toIntCast q6
      have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (f.run (hintCast (-x))) q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 q4) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q5 _ (fun i => ⌊q2 i⌋)
        (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt q5) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q6 _ (fun i => -⌊q2 i⌋)
        (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Int.cast (-⌊q2 i⌋)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q14) :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 q7) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q8 _ (fun (i : ShelfModel.Sample) => Int.floor (α := ℝ) (Int.cast (-⌊q2 i⌋)))
        (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q8) _ q17 :); have q19 := (Transfer.tr_eq _ _ (hintCast q8) q7 _ _ q18
        (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q14) :); have q21 := (Transfer.finish _ _ q19 (fun (q20 : ShelfModel.Sample) => q0 (q2 q20)) :); (Transfer.doneBase q1 _ q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q22 :)
      exact Transfer.doneClose _ _ q24); intro capture); push_cast; rw [← Int.cast_neg,Int.floor_intCast]

theorem Bay.Wave.bend {F : Bay E p} {f : Curve G}
    (x : F.Wave X X') (t : f.Tame p) (w : f.Whole) :
    F.Wave (X.bend f) (X'.bend f.flip) :=
  ⟨x.beam.bendZ t x.fst x.snd,x.fst.bend t w,x.snd.bend t.flip w.flip⟩

end OAI.NumberTheory.RankCircuits.XTR.Lab
