-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Page
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Cable

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

open scoped Classical

def weigh (x : ℝˢ) : ℝˢ := min |x| (clip*K) ^ 2

def sign (s : Bit) : ℝˢ := if s = plus then 1 else -1

/-- Rescore in integer units. Variance: clipped square plus
a linear term to make it monotone (reflected rule for opposite sign).
Coefficient: scale by absolute coefficient; swap input signs via
`side` if negative. -/
def effect (c : Cell) (s : Bit) (x : ℝˢ) : ℝˢ :=
  if c = variance then sign s * weigh x + 2*(clip*K)*x
  else |(val c : ℝˢ)| * x

theorem legal_effect : Legal effect := by unfold effect weigh sign; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2)
                                            (legal_auto Cell J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (legal_auto variance J_2))
                                            (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2)
                                            (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (plot_ite (Plot.app (Plot.app (Plot.app
                                            (legal_internal_eq J_2) (legal_auto Bit J_2)) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (legal_auto plus J_2)) (legal_auto 1 J_2) (legal_auto
                                            (-1) J_2))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ 2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2)
                                            (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Plot.app (legal_abs J_2) ‹Plot x_2›)) (legal_auto (clip * K) J_2)))))))) (Transfer.Prog.plot_read
                                            ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ)
                                            (fixed ℝ) Transfer.Prog.empty (2 * (clip * K))) J_2) ‹Plot x_2›)))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Plot.app (legal_abs J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (ρ.2 + ρ.2 + 1 + 1)) (fun ρ => ℤ) (fun ρ => ↑↑ρ.2 - ↑ρ.1.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + ρ.2 + 1 + 1)) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 503600000)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
  (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))))))) ‹Plot x_2›))

@[simp] theorem sign_plus : sign plus = 1 := by simp [sign]
@[simp] theorem sign_minus : sign minus = -1 := by simp [sign]

theorem sign_rev (s) : sign (rev s) = - sign s := by
  rcases signs s with rfl | rfl <;> simp

theorem weigh_gap (x y : ℝˢ) :
    |weigh x - weigh y| ≤ 2*(clip*K)*|x-y| := by
  have t : 0 ≤ clip*K := by (set_option backward.isDefEq.respectTransparency false in
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Q 504000000
                             let q6 := Tropic.Step.zero q4
                             have q8 := fun (q2 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q2)
                             let q10 := Q 507000000
                             have q12 := fun (q9 : ¬Tropic.Good q4 true false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 q6 q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q9)
                             have q13 := Tropic.Step.prod_sign q4 q5 q10 (clip * K) rfl false false (Classical.byContradiction q8) (Classical.byContradiction q12)
                             exact Classical.byContradiction (fun (q1 : ¬0 ≤ clip * K) => q1 q13))
  unfold weigh
  rw [sq_sub_sq, abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · rw [abs_of_nonneg (by positivity)]
    linarith [min_le_right |x| (clip*K), min_le_right |y| (clip*K)]
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := clip * K
     let q3 := min |x| q2 - min |y| q2
     let q4 := |q3|
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Op.sub q6 |x| x
     let q8 := Tropic.Op.sub q6 |x| (min |x| q2)
     let q9 := Tropic.Op.sub q6 |y| y
     let q10 := Tropic.Op.sub q6 |y| (min |y| q2)
     let q11 := Tropic.Op.sub q6 q4 q3
     let q12 := Tropic.Op.sub q6 q4 |x - y|
     let q13 := Tropic.Op.neg q6 q3
     let q14 := Tropic.Op.sub q6 q4 q13
     let q15 := Tropic.Op.neg q6 y
     let q16 := Tropic.Op.sub q6 |y| q15
     let q17 : (Tropic.Basis q6) := { base := 51, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => x) fun h => |x|)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q8)
                                        fun h => min |x| q2) (Tropic.fork q6 5 (fun h => q9) fun h => y))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => |y|) (Tropic.fork q6 8 (fun h => q10) fun h => min |y| q2)) (Tropic.fork q6 11
                                        (Tropic.fork q6 10 (fun h => q3) fun h => q11) (Tropic.fork q6 12 (fun h => q4) fun h => x - y)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 |x - y| (x - y))
       (Tropic.fork q6 15 (fun h => |x - y|) fun h => q12)) (Tropic.fork q6 18 (Tropic.fork q6 17 (fun h => Tropic.Op.sub q6 q2 (min |x| q2)) fun h => q2) (Tropic.fork q6 19 (fun h => Tropic.Op.sub q6 q2 (min |y| q2)) fun h => q13)))
       (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Tropic.Step.zero q6) fun h => q14) (Tropic.fork q6 23 (fun h => Tropic.Op.neg q6 (x - y)) fun h => Tropic.Op.sub q6 |x - y| (Tropic.Op.neg q6 (x - y))))
       (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => Tropic.Op.neg q6 x) fun h => Tropic.Op.sub q6 |x| (Tropic.Op.neg q6 x)) (Tropic.fork q6 27 (fun h => q15) fun h => q16)))) }
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 0 q7 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 x 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 (|x|) 51 rfl rfl) (Tropic.Op.subRow q6 (|x|) x)
     have q19 := Tropic.spot_intro q6 q17 4 (min |x| q2) 51 rfl rfl
     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 3 q8 51 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q6 q17 2 (|x|) 51 rfl rfl) (Tropic.Op.subRow q6 (|x|) (min |x| q2))
     have q21 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q20)
     have q22 := Tropic.spot_intro q6 q17 9 (min |y| q2) 51 rfl rfl
     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 8 q10 51 rfl rfl) _ _ q22 _ _ (Tropic.spot_intro q6 q17 7 (|y|) 51 rfl rfl) (Tropic.Op.subRow q6 (|y|) (min |y| q2))
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q9 _ (@Tropic.spot_intro q6 q17 5 q9 51 rfl rfl) y _ (@Tropic.spot_intro q6 q17 6 y 51 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 7 _ 51 rfl rfl)
       (@Tropic.Op.subRow q6 _ y))) _ q23
     have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 11 q11 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 10 q3 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 12 q4 51 rfl rfl) (Tropic.Op.subRow q6 q4 q3)
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q3 _ (@Tropic.spot_intro q6 q17 10 q3 51 rfl rfl) _ _ q22 _ _ q19 (@Tropic.Op.subRow q6 _ _))) _ q25
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 13 (x - y) 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 y 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 x 51 rfl rfl) (Tropic.Op.subRow q6 x y)
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 14 _ 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 13 (x - y) 51 rfl rfl) _ _
       (@Tropic.spot_intro q6 q17 15 _ 51 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q12 _ (@Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 15 _ 51 rfl rfl) q4 _
       (Tropic.spot_intro q6 q17 12 q4 51 rfl rfl) (@Tropic.Op.subRow q6 q4 _)))
     have q29 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
     have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q24) _ q29
     have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 5 q9 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 y 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 7 (|y|) 51 rfl rfl) (Tropic.Op.subRow q6 (|y|) y)
     have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rzNeg q6 q17 _ q23) _ (@Tropic.Lin.radd q6 q17 q3 _ (Tropic.spot_intro q6 q17 10 q3 51 rfl rfl) _ _ q22 _ _ q19 (@Tropic.Op.subRow q6 _ _)))
     have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rzNeg q6 q17 _ q18) _ q20) _ q33
     have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q13 _ (@Tropic.spot_intro q6 q17 20 q13 51 rfl rfl) q3 _ (Tropic.spot_intro q6 q17 10 q3 51 rfl rfl) _ _
       (@Tropic.spot_intro q6 q17 21 _ 51 rfl rfl) (@Tropic.Op.negRow q6 q3))) _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q14 _ (@Tropic.spot_intro q6 q17 22 q14 51 rfl rfl) q13 _
       (@Tropic.spot_intro q6 q17 20 q13 51 rfl rfl) q4 _ (Tropic.spot_intro q6 q17 12 q4 51 rfl rfl) (@Tropic.Op.subRow q6 q4 q13)) _ (@Tropic.Lin.rzNeg q6 q17 _ q27))
     have q36 := Tropic.spot_intro q6 q17 23 (Tropic.Op.neg q6 (x - y)) 51 rfl rfl
     have q37 := Tropic.spot_intro q6 q17 21 (Tropic.Step.zero q6) 51 rfl rfl
     have q38 := Tropic.Lin.radd _ _ _ _ q36 _ _ (Tropic.spot_intro q6 q17 13 (x - y) 51 rfl rfl) _ _ q37 (Tropic.Op.negRow q6 (x - y))
     have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 24 _ 51 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro q6 q17 15 _ 51 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _
       (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q12 _ (@Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 15 _ 51 rfl rfl) q4 _ (Tropic.spot_intro q6 q17 12 q4 51 rfl rfl) (@Tropic.Op.subRow q6 q4 _)))
     have q40 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q39)
     have q41 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q40)
     have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 25 _ 51 rfl rfl) x _ (Tropic.spot_intro q6 q17 1 x 51 rfl rfl) _ _ q37 (@Tropic.Op.negRow q6 x))) _
       (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 26 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 25 _ 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 (|x|) 51 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _
       (Tropic.Lin.rzNeg _ _ _ q20))
     have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 27 q15 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 y 51 rfl rfl) _ _ q37 (Tropic.Op.negRow q6 y)
     have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (@Tropic.spot_intro q6 q17 28 q16 51 rfl rfl) q15 _ (Tropic.spot_intro q6 q17 27 q15 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 7
       (|y|) 51 rfl rfl) (@Tropic.Op.subRow q6 _ q15))) _ q23
     have q46 := Tropic.Lin.rzPlus _ _ _ q43 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q45)
     have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q3 _ (Tropic.spot_intro q6 q17 10 q3 51 rfl rfl) _ _ q22 _ _ q19 (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzPlus q6 q17 _ q25 _
       (@Tropic.Lin.rzNeg q6 q17 _ q27))
     have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q39)
     have q49 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q48)
     have q50 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
     have q51 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q37 (Tropic.Step.of_zero _ _ false q50)
     have q52 := Tropic.Lin.plus _ _ _ _ _ q49 (Tropic.Pack.spot (Nat.pow 51 21)) q51
     have q53 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q6 q17 28 q16 51 rfl rfl) (Tropic.Op.maxY q6 y q15)
     have q54 := Tropic.spot_intro q6 q17 26 (Tropic.Op.sub q6 |x| (Tropic.Op.neg q6 x)) 51 rfl rfl
     have q58 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 17 _ 51 rfl rfl) _ _ q19 q2 _ (@Tropic.spot_intro q6 q17 18 q2 51 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) 2
     have q59 := Tropic.Lin.rzPlus _ _ _ q58 _ (@Tropic.Lin.rzTimes q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 19 _ 51 rfl rfl) _ _ q22 q2 _ (@Tropic.spot_intro q6 q17 18 q2 51 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) 2)
     have q60 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q3 _ (Tropic.spot_intro q6 q17 10 q3 51 rfl rfl) _ _ q22 _ _ q19 (@Tropic.Op.subRow q6 _ _))) 2
     have q61 := Tropic.Lin.rzPlus _ _ _ q60 _ (@Tropic.Lin.rzTimes q6 q17 _ q25 2)
     have q62 := Tropic.Lin.rzPlus _ _ _ q38 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 14 _ 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 13 (x - y) 51 rfl rfl) _ _
       (@Tropic.spot_intro q6 q17 15 _ 51 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q63 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q12 _ (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 15 _ 51 rfl rfl) q4 _
       (Tropic.spot_intro q6 q17 12 q4 51 rfl rfl) (@Tropic.Op.subRow q6 q4 _))) 2
     have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 24 _ 51 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro q6 q17 15 _ 51 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q63
     have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q59 _ q61) _ (Tropic.Lin.rzPlus _ _ _ q62 _ q64)
     have q66 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q37 (Tropic.Step.of_zero _ _ false q50)
     have q67 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q6 q17 17 _ 51 rfl rfl) (Tropic.Op.minY q6 (|x|) q2)
     have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 17)) q67 2
     have q69 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 21)) q66 _ q68
     have q70 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q65) _ q69
     have q71 := Tropic.spot_intro q6 q17 19 (Tropic.Op.sub q6 q2 (min |y| q2)) 51 rfl rfl
     let q75 := Tropic.Step.two q6
     have q80 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ q71 _ _ q22 q2 _ (@Tropic.spot_intro q6 q17 18 q2 51 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) 2
     have q81 := Tropic.Lin.rzPlus _ _ _ q80 _ (@Tropic.Lin.rzTimes q6 q17 _ (@Tropic.Lin.radd q6 q17 q3 _ (Tropic.spot_intro q6 q17 10 q3 51 rfl rfl) _ _ q22 _ _ q19 (@Tropic.Op.subRow q6 _ _)) 2)
     have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 17 _ 51 rfl rfl) _ _ q19 q2 _ (@Tropic.spot_intro q6 q17 18 q2 51 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) 2) _ q81
     have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q13 _ (@Tropic.spot_intro q6 q17 20 q13 51 rfl rfl) q3 _ (Tropic.spot_intro q6 q17 10 q3 51 rfl rfl) _ _ q37 (@Tropic.Op.negRow q6 q3))) _
       (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rzNeg q6 q17 _ q25) _ (@Tropic.Lin.radd q6 q17 q14 _ (@Tropic.spot_intro q6 q17 22 q14 51 rfl rfl) q13 _ (@Tropic.spot_intro q6 q17 20 q13 51 rfl rfl) q4 _
       (Tropic.spot_intro q6 q17 12 q4 51 rfl rfl) (@Tropic.Op.subRow q6 q4 q13)))
     have q84 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q82 _ q83)
     have q85 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q37 (Tropic.Step.of_zero _ _ true q50)
     have q86 := Tropic.Lin.plus _ _ _ _ _ q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))) q85
     have q87 := Tropic.spot_intro q6 q17 17 (Tropic.Op.sub q6 q2 (min |x| q2)) 51 rfl rfl
     have q90 := Tropic.Lin.ofGood _ _ true q11 false _ _ q71 (Tropic.Op.minY q6 (|y|) q2)
     have q91 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 19)) q90 2
     have q105 := Tropic.Op.maxX q6 (x - y) (Tropic.Op.neg q6 (x - y))
     have q106 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q6 q17 14 _ 51 rfl rfl) q105
     have q107 := Tropic.Op.maxY q6 (x - y) (Tropic.Op.neg q6 (x - y))
     have q108 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q6 q17 24 _ 51 rfl rfl) q107
     have q109 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 14)) q106 (Tropic.Pack.spot (Nat.pow 51 24)) q108
     have q125 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q17 24 _ 51 rfl rfl) q107
     have q136 := Tropic.spot_intro q6 q17 25 (Tropic.Op.neg q6 x) 51 rfl rfl
     have q137 := Tropic.Lin.radd _ _ _ _ q136 _ _ (Tropic.spot_intro q6 q17 1 x 51 rfl rfl) _ _ q37 (Tropic.Op.negRow q6 x)
     have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ q54 _ _ q136 _ _ (Tropic.spot_intro q6 q17 2 (|x|) 51 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q20
     have q139 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ q44) _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (Tropic.spot_intro q6 q17 28 q16 51 rfl rfl) q15 _ (Tropic.spot_intro q6 q17 27 q15 51 rfl rfl) _ _
       (Tropic.spot_intro q6 q17 7 (|y|) 51 rfl rfl) (@Tropic.Op.subRow q6 _ q15)) _ (@Tropic.Lin.rzNeg q6 q17 _ q23))
     have q140 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q137 _ q138) _ q139
     have q141 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 10 q3 51 rfl rfl) _ _ q22 _ _ q19 (Tropic.Op.subRow q6 (min |x| q2) (min |y| q2))
     have q142 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 22 q14 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 20 q13 51 rfl rfl) _ _ (Tropic.spot_intro q6 q17 12 q4 51 rfl rfl) (Tropic.Op.subRow q6 q4 q13)
     have q143 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q13 _ (@Tropic.spot_intro q6 q17 20 q13 51 rfl rfl) q3 _ (Tropic.spot_intro q6 q17 10 q3 51 rfl rfl) _ _ q37 (@Tropic.Op.negRow q6 q3))) _ q142
     have q144 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q141 _ q143) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
     have q145 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q140 _ q144)
     have q146 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q37 (Tropic.Step.of_zero _ _ true q50)
     have q147 := Tropic.Lin.plus _ _ _ _ _ q145 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))) q146
     have q152 := Tropic.Lin.ofGood _ _ true q12 false _ _ q54 (Tropic.Op.maxY q6 x (Tropic.Op.neg q6 x))
     have q156 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q6 q17 8 q10 51 rfl rfl) (Tropic.Op.minX q6 (|y|) q2)
     have q160 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q6 q17 28 q16 51 rfl rfl) (Tropic.Op.maxY q6 y q15)
     have q176 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q6 q17 3 q8 51 rfl rfl) (Tropic.Op.minX q6 (|x|) q2)
     have q178 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q12 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q48)) (Tropic.Pack.spot (Nat.pow 51 21)) q66
     have q192 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q6 q17 8 q10 51 rfl rfl) (Tropic.Op.minX q6 (|y|) q2)
     have q197 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q6 q17 24 _ 51 rfl rfl) q107
     have q209 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q6 q17 5 q9 51 rfl rfl) (Tropic.Op.maxX q6 y q15)
     have q222 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q6 q17 0 q7 51 rfl rfl) (Tropic.Op.maxX q6 x (Tropic.Op.neg q6 x))
     have q316 := fun (q1 : ¬q4 ≤ |x - y|) => have q78 := (fun (q76 : Tropic.Good q6 false false q12) => have q77 := (@Iff.mpr _ (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 q4 (|x - y|)) (Tropic.Step.of_zero _ _ true q76) :);
       (q1 q77 :) :); have q113 := (fun (q111 : Tropic.Good q6 true true q12) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q6 q4 (|x - y|)) q111) :); have q123 := (fun (q121 : ¬Tropic.Good q6 true false q12) => q1 (@Iff.mpr _ _
       (Tropic.Op.leSub q6 q4 (|x - y|)) (@Tropic.Step.sign_cover q6 q12 q121)) :); have q124 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) (Classical.byContradiction q123) :);
       have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 24)) q125 (Tropic.Pack.spot (Nat.pow 51 16)) q124 :); have q196 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl)
       (Classical.byContradiction q123) :); have q198 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 24)) q197 (Tropic.Pack.spot (Nat.pow 51 16)) q196 :); have q204 := (fun (q31 : ¬Tropic.Good q6 false false q7) =>
       have q55 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 |x| (Tropic.Op.neg q6 x)) true (Tropic.Op.maxComp q6 x (Tropic.Op.neg q6 x) q31) :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 26)))
       (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q54 q55) (Tropic.Pack.spot (Nat.pow 51 28)) q53 :); have q132 := (fun (q42 : ¬Tropic.Good q6 false false q8) => have q88 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp _ _ _ q42) :);
       have q89 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q87 q88) 2 :); have q100 := (fun (q79 : ¬Tropic.Good q6 false false q11) =>
       have q92 := (Tropic.Step.of_zero _ q14 true (Tropic.Op.maxComp q6 q3 q13 q79) :); have q93 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q17 22 q14 51 rfl rfl) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ q91
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ q86 _ (Tropic.Lin.plus _ _ _ _ _ q89 _ q94) :); have q98 := (fun (q96 : Tropic.Good q6 true true q11) =>
       have q97 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxX q6 q3 q13) q96 :); (q79 q97 :) :); (Tropic.Lin.finish q6 q17 true q11 true (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.spot_intro q6 q17 11 q11 51 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 18)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 18))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4)))) 2))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 20)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 22))
       (Tropic.Pack.spot (Nat.pow 51 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 17))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 19)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22)))))) q95 0 (@Tropic.checked q6 q17 _ 51 rfl rfl) q98 :) :); have q102 := (fun
       (q74 : Tropic.Cmp q6 q75 q12 q11) => Tropic.Step.cmp_link _ _ _ _ q74 q78 (Classical.byContradiction q100) :); have q103 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 11 q11 51 rfl rfl) q102 :);
       have q104 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) q103 2 :); have q115 := (fun (q57 : ¬Tropic.Good q6 false false q10) => have q72 := (Tropic.Step.of_zero _ _ true
       (Tropic.Op.minComp _ _ _ q57) :); have q73 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q71 q72) 2 :); have q110 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q73 _ q104) _ q109 :); (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 18))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18)))) 2)) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))) 2) (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14))
       (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot
       (Nat.pow 51 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 15)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 17)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 24)))))
       (Tropic.Lin.plus _ _ _ _ _ q70 _ q110) 1 (@Tropic.checked q6 q17 _ 51 rfl rfl) q113 :) :); have q116 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q115) :); have q117 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
       (Tropic.spot_intro q6 q17 8 q10 51 rfl rfl) q116 :); have q118 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q100) :); have q119 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q17 11 q11 51 rfl rfl) q118 :);
       have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) q117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) q119 :); have q127 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q52 _ q56) _ (Tropic.Lin.plus _ _ _ _ _ q120 _ q126) :); have q130 := (fun (q128 : Tropic.Good q6 true true q8) => have q129 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q6 (|x|) q2) q128 :);
       (q42 q129 :) :); (Tropic.Lin.finish q6 q17 true q8 true (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.spot_intro q6 q17 3 q8 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.spot (Nat.pow 51 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3))
       (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 27)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 28)) (Tropic.Pack.spot (Nat.pow 51 27))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot
       (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot (Nat.pow 51 23))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))))) (Tropic.Pack.spot
       (Nat.pow 51 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 26))) (Tropic.Pack.spot (Nat.pow 51 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot (Nat.pow 51 16))))) q127 0 (@Tropic.checked q6 q17 _ 51 rfl rfl) q130 :) :); have q133 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q132) :); have q134 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q17 3 q8 51 rfl rfl) q133 :); have q150 := (fun (q148 : Tropic.Cmp q6 q75 q12 q8) => Tropic.Step.cmp_link _ _ _ _ q148 q78
       (Classical.byContradiction q132) :); have q151 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 3 q8 51 rfl rfl) q150 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 26)) q152
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))) q151 :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 26))) (@Tropic.Lin.ofGood q6 q17 _ q12 _ _ _ q54 q55) (Tropic.Pack.spot
       (Nat.pow 51 3)) q176 :); have q181 := (fun (q159 : Tropic.Good q6 false false q11) => have q165 := (fun (q164 : Tropic.Cmp q6 q75 q12 q11) => Tropic.Step.cmp_link _ _ _ _ q164 q78 q159 :);
       have q166 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 11 q11 51 rfl rfl) q165 :); have q167 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) q166 2 :); have q170 := (fun
       (q161 : ¬Tropic.Good q6 false false q10) => have q162 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp _ _ _ q161) :); have q163 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19)))
       (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q71 q162) 2 :); have q168 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q163 _ q167) _ q109 :); (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 51 16))
       (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 51 17)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Pack.spot
       (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot
       (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 12)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15)))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot (Nat.pow 51 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21))
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 17)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 11))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 24))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q168) 1 (@Tropic.checked q6 q17 _ 51 rfl rfl) q113 :) :);
       have q171 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q170) :); have q172 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q17 8 q10 51 rfl rfl) q171 :); have q173 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 51 28)) q160 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) q172 :); have q174 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q17 11 q11 51 rfl rfl)
       (Tropic.Step.of_zero _ _ true q159) :); have q175 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) q174 (Tropic.Pack.spot (Nat.pow 51 24)) q108 :); have q179 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q178 _ q177) _ (Tropic.Lin.plus _ _ _ _ _ q173 _ q175) :); (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.spot (Nat.pow 51 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 27)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 28))
       (Tropic.Pack.spot (Nat.pow 51 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24))
       (Tropic.Pack.spot (Nat.pow 51 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 15)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))))) (Tropic.Pack.spot (Nat.pow 51 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 26))) (Tropic.Pack.spot (Nat.pow 51 3)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.spot (Nat.pow 51 24))))) q179 0
       (@Tropic.checked q6 q17 _ 51 rfl rfl) q113 :) :); have q183 := (fun (q158 : Tropic.Cmp q6 q75 q12 q14) => Tropic.Step.cmp_link _ _ _ _ q158 q78 (Tropic.Op.maxComp q6 q3 q13 q181) :);
       have q184 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 22 q14 51 rfl rfl) q183 :); have q185 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))) q184 (Tropic.Pack.spot
       (Nat.pow 51 14)) q106 :); have q188 := (fun (q135 : ¬Tropic.Good q6 false false q9) => have q154 := (Tropic.Step.of_zero _ q16 true (Tropic.Op.maxComp q6 y q15 q135) :); have q155 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
       (Tropic.spot_intro q6 q17 28 q16 51 rfl rfl) q154 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 28))) q155 (Tropic.Pack.spot (Nat.pow 51 8)) q156 :); have q186 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q147 _ q153) _ (Tropic.Lin.plus _ _ _ _ _ q157 _ q185) :); (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.spot (Nat.pow 51 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 27)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 28)) (Tropic.Pack.spot
       (Nat.pow 51 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 20)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 22)) (Tropic.Pack.spot (Nat.pow 51 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot
       (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 12))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 28))) (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.spot (Nat.pow 51 14))))) q186 0
       (@Tropic.checked q6 q17 _ 51 rfl rfl) q113 :) :); have q189 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q188) :); have q190 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q17 5 q9 51 rfl rfl) q189 :);
       have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))) q134 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) q190 :); have q193 := (Tropic.Step.of_zero _ q14 true
       (Tropic.Op.maxComp q6 q3 q13 q181) :); have q194 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q17 22 q14 51 rfl rfl) q193 :); have q195 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 8)) q192
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))) q194 :); have q199 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q41 _ q191) _ (Tropic.Lin.plus _ _ _ _ _ q195 _ q198) :); have q202 := (fun
       (q200 : Tropic.Good q6 true true q7) => have q201 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q6 x (Tropic.Op.neg q6 x)) q200 :); (q31 q201 :) :); (Tropic.Lin.finish q6 q17 true q7 true (Tropic.Pack.spot (Nat.pow 51 0))
       (Tropic.spot_intro q6 q17 0 q7 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0))
       (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10))
       (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 20))
       (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 22)) (Tropic.Pack.spot (Nat.pow 51 20)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 1))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot (Nat.pow 51 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24))
       (Tropic.Pack.spot (Nat.pow 51 16))))) q199 0 (@Tropic.checked q6 q17 _ 51 rfl rfl) q202 :) :); have q205 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q204) :); have q206 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
       (Tropic.spot_intro q6 q17 0 q7 51 rfl rfl) q205 :); have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0))) q206 (Tropic.Pack.spot (Nat.pow 51 3)) q176 :); have q208 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q12 _ q30) _ q207 :); have q291 := (fun (q215 : Tropic.Good q6 false false q8) => have q218 := (fun (q217 : Tropic.Cmp q6 q75 q12 q8) => Tropic.Step.cmp_link _ _ _ _ q217 q78 q215 :);
       have q219 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 3 q8 51 rfl rfl) q218 :); have q220 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 26)) q152 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 3))) q219 :); have q223 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q17 3 q8 51 rfl rfl) (Tropic.Step.of_zero _ _ true q215) :); have q224 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 0)) q222
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))) q223 :); have q225 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q12 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q40)) _ q224 :); have q267 := (fun
       (q229 : Tropic.Good q6 false false q10) => have q230 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q17 8 q10 51 rfl rfl) (Tropic.Step.of_zero _ _ true q229) :); have q231 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 51 5)) q209 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) q230 :); have q243 := (fun (q238 : ¬Tropic.Cmp q6 q75 q12 q11) => have q239 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q6 q17 11 q11 51 rfl rfl) q238 :); have q240 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) q239 (Tropic.Pack.spot (Nat.pow 51 14)) q106 :);
       have q241 := (Tropic.Lin.plus _ _ _ _ _ q208 _ (Tropic.Lin.plus _ _ _ _ _ q231 _ q240) :); (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot
       (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16))
       (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0))) (Tropic.Pack.spot (Nat.pow 51 3)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.spot (Nat.pow 51 14))))) q241 0
       (@Tropic.checked q6 q17 _ 51 rfl rfl) q113 :) :); have q244 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q243) q78 :); have q245 := (Tropic.Step.of_zero _ q14 true (Tropic.Op.maxComp q6 q3 q13 q244) :);
       have q246 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q17 22 q14 51 rfl rfl) q245 :); have q247 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))) q246 (Tropic.Pack.spot
       (Nat.pow 51 24)) q108 :); have q250 := (fun (q235 : Tropic.Good q6 false false q9) => have q236 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q17 5 q9 51 rfl rfl) (Tropic.Step.of_zero _ _ true q235) :);
       have q237 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) q236 (Tropic.Pack.spot (Nat.pow 51 8)) q156 :); have q248 := (Tropic.Lin.plus _ _ _ _ _ q225 _ (Tropic.Lin.plus _ _ _ _ _ q237 _ q247) :);
       (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3))
       (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 20)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 22)) (Tropic.Pack.spot (Nat.pow 51 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot
       (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot (Nat.pow 51 23))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.spot (Nat.pow 51 24))))) q248 0 (@Tropic.checked q6 q17 _ 51 rfl rfl) q113 :) :); have q251 := (Tropic.Step.of_zero _ q16 true (Tropic.Op.maxComp q6 y q15 q250) :);
       have q252 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q17 28 q16 51 rfl rfl) q251 :); have q253 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 28))) q252 (Tropic.Pack.spot
       (Nat.pow 51 8)) q156 :); have q258 := (fun (q234 : ¬Tropic.Cmp q6 q75 q12 q14) => have q254 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 22 q14 51 rfl rfl) q234 :); have q255 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))) q254 (Tropic.Pack.spot (Nat.pow 51 14)) q106 :); have q256 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q147 _ q220) _ (Tropic.Lin.plus _ _ _ _ _ q253 _ q255) :);
       (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.spot (Nat.pow 51 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 4)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 27)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 28)) (Tropic.Pack.spot (Nat.pow 51 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 51 20)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 22)) (Tropic.Pack.spot (Nat.pow 51 20))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 28))) (Tropic.Pack.spot (Nat.pow 51 8)))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.spot (Nat.pow 51 14))))) q256 0 (@Tropic.checked q6 q17 _ 51 rfl rfl) q113 :) :); have q260 := (fun (q233 : ¬Tropic.Good q6 false false q11) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q258) q78 (Tropic.Op.maxComp q6 q3 q13 q233) :); have q262 := (fun (q232 : Tropic.Cmp q6 q75 q12 q11) => Tropic.Step.cmp_link _ _ _ _ q232 q78
       (Classical.byContradiction q260) :); have q263 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 11 q11 51 rfl rfl) q262 :); have q264 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 11))) q263 (Tropic.Pack.spot (Nat.pow 51 14)) q106 :); have q265 := (Tropic.Lin.plus _ _ _ _ _ q208 _ (Tropic.Lin.plus _ _ _ _ _ q231 _ q264) :); (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 51 16))
       (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot
       (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 10)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 0))) (Tropic.Pack.spot (Nat.pow 51 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 11))) (Tropic.Pack.spot (Nat.pow 51 14))))) q265 0 (@Tropic.checked q6 q17 _ 51 rfl rfl) q113 :) :); have q268 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp _ _ _ q267) :); have q269 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q71 q268) 2 :); have q274 := (fun (q228 : ¬Tropic.Cmp q6 q75 q12 q11) => have q270 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q6 q17 11 q11 51 rfl rfl) q228 :); have q271 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) q270 2 :); have q272 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q269 _ q271) _ q109 :); (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 18))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18)))) 2)) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))) 2) (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14))
       (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot
       (Nat.pow 51 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 15)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 17)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 24)))))
       (Tropic.Lin.plus _ _ _ _ _ q70 _ q272) 1 (@Tropic.checked q6 q17 _ 51 rfl rfl) q113 :) :); have q275 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q274) q78 :); have q276 := (Tropic.Step.of_zero _ q14 true
       (Tropic.Op.maxComp q6 q3 q13 q275) :); have q277 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q17 22 q14 51 rfl rfl) q276 :); have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 22))) q277 (Tropic.Pack.spot (Nat.pow 51 24)) q108 :); have q281 := (fun (q221 : Tropic.Good q6 false false q9) => have q226 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q17 5 q9 51 rfl rfl)
       (Tropic.Step.of_zero _ _ true q221) :); have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) q226 (Tropic.Pack.spot (Nat.pow 51 8)) q156 :); have q279 := (Tropic.Lin.plus _ _ _ _ _ q225 _
       (Tropic.Lin.plus _ _ _ _ _ q227 _ q278) :); (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5))
       (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4)))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 20)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 22)) (Tropic.Pack.spot (Nat.pow 51 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot
       (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot (Nat.pow 51 23))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))))))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.spot (Nat.pow 51 8)))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.spot (Nat.pow 51 24))))) q279 0 (@Tropic.checked q6 q17 _ 51 rfl rfl) q113 :) :); have q282 := (Tropic.Step.of_zero _ q16 true
       (Tropic.Op.maxComp q6 y q15 q281) :); have q283 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q17 28 q16 51 rfl rfl) q282 :); have q284 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 28))) q283 (Tropic.Pack.spot (Nat.pow 51 8)) q156 :); have q289 := (fun (q216 : ¬Tropic.Cmp q6 q75 q12 q14) => have q285 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 22 q14 51 rfl rfl) q216 :);
       have q286 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))) q285 (Tropic.Pack.spot (Nat.pow 51 14)) q106 :); have q287 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q147 _ q220) _
       (Tropic.Lin.plus _ _ _ _ _ q284 _ q286) :); (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.spot (Nat.pow 51 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 27)) (Tropic.Pack.spot
       (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 28)) (Tropic.Pack.spot (Nat.pow 51 27))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 20)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 22)) (Tropic.Pack.spot
       (Nat.pow 51 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 28))) (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.spot (Nat.pow 51 14))))) q287 0 (@Tropic.checked q6 q17 _ 51 rfl rfl) q113 :) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q289) q78 (Tropic.Op.maxComp q6 q3 q13 q275) :) :); have q292 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp _ _ _ q291) :); have q293 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q87 q292) 2 :); have q302 := (fun (q214 : ¬Tropic.Good q6 false false q11) => have q294 := (Tropic.Step.of_zero _ q14 true
       (Tropic.Op.maxComp q6 q3 q13 q214) :); have q295 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q17 22 q14 51 rfl rfl) q294 :); have q296 := (Tropic.Lin.plus _ _ _ _ _ q91 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 22))) q295 :); have q297 := (Tropic.Lin.plus _ _ _ _ _ q86 _ (Tropic.Lin.plus _ _ _ _ _ q293 _ q296) :); have q300 := (fun (q298 : Tropic.Good q6 true true q11) => have q299 := (Tropic.Step.sign_zero _ q11
       (Tropic.Op.maxX q6 q3 q13) q298 :); (q214 q299 :) :); (Tropic.Lin.finish q6 q17 true q11 true (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.spot_intro q6 q17 11 q11 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18)))) 2) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18))))) 2) (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 20)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 22)) (Tropic.Pack.spot (Nat.pow 51 20)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17))) 2) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 19)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22)))))) q297 0 (@Tropic.checked q6 q17 _ 51 rfl rfl) q300 :) :); have q304 := (fun (q213 : Tropic.Cmp q6 q75 q12 q11) =>
       Tropic.Step.cmp_link _ _ _ _ q213 q78 (Classical.byContradiction q302) :); have q305 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 11 q11 51 rfl rfl) q304 :); have q306 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) q305 2 :); have q309 := (fun (q210 : ¬Tropic.Good q6 false false q10) => have q211 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp _ _ _ q210) :);
       have q212 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q71 q211) 2 :); have q307 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q212 _ q306) _ q109 :); (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.spot_intro q6 q17 16 q12 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 18))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18)))) 2)) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))) 2) (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14))
       (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot
       (Nat.pow 51 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 15)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 17)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 24)))))
       (Tropic.Lin.plus _ _ _ _ _ q70 _ q307) 1 (@Tropic.checked q6 q17 _ 51 rfl rfl) q113 :) :); have q310 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q309) :); have q311 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
       (Tropic.spot_intro q6 q17 8 q10 51 rfl rfl) q310 :); have q312 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 5)) q209 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) q311 :); have q313 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) q305 (Tropic.Pack.spot (Nat.pow 51 14)) q106 :); have q314 := (Tropic.Lin.plus _ _ _ _ _ q208 _ (Tropic.Lin.plus _ _ _ _ _ q312 _ q313) :);
       (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 51 16)) (@Tropic.spot_intro _ _ 16 _ 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3))
          (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot
          (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 51 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 51 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16))
          (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0))) (Tropic.Pack.spot (Nat.pow 51 3)))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.spot (Nat.pow 51 14))))) q314 0
          (@Tropic.checked q6 q17 _ 51 rfl rfl) q113 :)
     exact Classical.byContradiction q316)

theorem effect_mono (c s) : Monotone (effect c s) := by
  intro x y h
  unfold effect; split
  · have := (abs_le.mp (weigh_gap y x))
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at this
    rcases signs s with rfl | rfl <;> simp only [sign_plus,sign_minus] <;> linarith
  · gcongr

theorem effect_flip (c s x) : effect c (rev s) x = -effect c s (-x) := by
  unfold effect; split
  · rw [sign_rev]; unfold weigh; rw [abs_neg]; ring
  · ring

set_option maxHeartbeats 4000000 in
theorem effect_mod (c s) {x p : ℝˢ} (m : K ≼ₐ[p] 1)
    (h : x ≼ₐ[p] 1) : effect c s x ≼ₐ[p] 1 := by
  unfold effect sign weigh
  split_ifs <;> (first
                 | (set_option backward.isDefEq.respectTransparency false in
                    let q2 := fixed ℝ
                    let q3 := clip * K
                    let q4 := min |x| q3
                    let q5 := q4 ^ 2
                    let q6 := 1 * q5
                    have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q8 := 2 * q3
                    let q9 := q8 * x
                    let q10 := q6 + q9
                    have q11 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 507000000 rfl
                    have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q13 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
                    let q14 := Q 504000000
                    let q15 := Q 507000000
                    let q16 := Tropic.Step.one q13
                    have q17 := @Iff.mp _ (¬Tropic.Cmp q13 q14 q15 q16) (@Iff.refl _) (Q_gap q11)
                    have q18 := Tropic.Step.cmp_link q13 p q15 q16 m (Tropic.Step.cmp_z _ _ _ _ q17)
                    let q19 := Q 503600000
                    let q20 := Tropic.Op.neg q13 x
                    let q21 := Tropic.Op.sub q13 |x| q20
                    let q22 := Tropic.Op.mul q13 q21 q21
                    let q23 := Tropic.Op.sub q13 |x| q4
                    let q24 := Tropic.Op.mul q13 q4 q23
                    let q25 := Tropic.Op.sub q13 q3 q4
                    let q26 := Tropic.Op.mul q13 q21 q25
                    let q27 := Tropic.Op.sub q13 |x| x
                    let q28 := Tropic.Op.mul q13 q27 q25
                    let q29 := Tropic.Op.mul q13 q21 q3
                    let q30 : (Tropic.Basis q13) := { base := 27, env := Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q16) fun h => q15) (Tropic.fork q13 2 (fun h => q14) (Tropic.fork q13 3 (fun h =>
                                                        Tropic.Step.cost q13 q14) fun h => q10))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => x) fun h => q19) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13 q19) (Tropic.fork q13 8
                                                        (fun h => q21) fun h => q22)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => q4) fun h => q5) (Tropic.fork q13 12 (fun h => q23) (Tropic.fork q13 13 (fun h =>
                      q24) fun h => q3))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q25) (Tropic.fork q13 16 (fun h => q26) fun h => q27)) (Tropic.fork q13 18 (fun h => q28) (Tropic.fork q13 19 (fun h => q29) fun h =>
                      Tropic.Op.mul q13 q27 q27)))) }
                    let q31 := Tropic.Step.two q13
                    have q32 := @Iff.mp _ (¬Tropic.Cmp q13 q31 q15 q16) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                    let q33 := Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q31 q19) q14) p
                    have q34 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q13 q33)
                    have q35 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q30 1 q15 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) m (Tropic.Step.cmp_z _ _ _ _ q17) q34
                    have q36 := Tropic.checked q13 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) 27 rfl rfl
                    have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 1 q15 27 rfl rfl) q32 q18 _ q35 q36
                    have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl)
                    have q39 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q30 3 _ 27 rfl rfl) (@Tropic.Mag.rightMark q13 q33 _ q14 (@Tropic.Mag.leftMark q13 q33 _ p (Tropic.Mag.rootMark q13 q33)))
                    have q40 := @Nat.le_of_ble_eq_true (Nat.succ 503600000) 504000000 rfl
                    have q41 := @Iff.mp _ (¬Tropic.Cmp q13 q19 q14 q16) (@Iff.refl _) (Q_gap q40)
                    have q42 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q13 q33 _ q14 (@Tropic.Mag.leftMark q13 q33 _ p (Tropic.Mag.rootMark q13 q33)))
                    have q43 := Tropic.spot_intro q13 q30 3 (Tropic.Step.cost q13 q14) 27 rfl rfl
                    have q44 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q13 q30 2 q14 27 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q13 q14) (Tropic.Step.cmp_z _ _ _ _ q41) q42
                    have q45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q38) _ (Tropic.Mag.plus _ _ _ _ q39 _ q44)
                    have q46 := Tropic.checked q13 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))) 27 rfl rfl
                    have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 2 q14 27 rfl rfl) q41 q18 _ q45 q46
                    have q48 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q47) (@Tropic.Mag.forceOut q13 q30 q33 q14 q16 _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) q15 _
                      (Tropic.spot_intro q13 q30 1 q15 27 rfl rfl) q17 q18 _ q35 q36)
                    have q52 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    have q53 := @Cash.Proof.preB _ (Tropic.X.NF.setup q13) q4 _ _ _ 1 1 q52
                    have q54 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                    let q55 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    have q56 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q55
                    have q57 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) (|x|) _ _ _ 1 q56
                    have q58 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q57 (@Eq.refl Bool true)
                    let q59 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q4 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    let q60 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q59
                    let q61 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (|x|) (nat_lit 1) q55
                    let q62 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q61
                    have q63 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60 q62
                    have q64 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q54 q58 q63
                    have q65 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q55
                    have q66 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (|x|) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q55 q55 1 q65
                    have q67 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q66 (@Eq.refl Bool true)
                    have q68 := @Cash.Proof.preB _ (Tropic.X.NF.setup q13) (|x|) _ _ _ 1 1 q52
                    have q69 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                    let q70 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (|x|) (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    let q71 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q70
                    have q72 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q62 q71
                    let q73 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q55
                    let q74 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (|x|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    have q75 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q73 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q74) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨1, 0, 0⟩) q74) q62 q71 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q62 q71) q67 q69 q72
                    have q76 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                    have q77 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60 q71
                    let q78 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q61
                    let q79 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60 q71
                    have q80 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q78 q79
                    have q81 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q76 q77 q80
                    have q82 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q64 q75 q81
                    have q83 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q13 q23 q23)
                    have q84 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q85 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q74)
                    let q86 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q55
                    have q87 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q73 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q74) q86 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                      (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q74) q84 q85
                    have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 (|x|) q4) (Tropic.X.NF.atom q13 (|x|)) (Tropic.X.NF.atom q13 q4) q87
                    let q92 := Tropic.Step.zero q13
                    have q94 := fun (q91 : ¬Tropic.Good q13 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q13 true true q14) (Tropic.Op.ltNot q13 q92 q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q91)
                    have q97 := fun (q95 : ¬Tropic.Good q13 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q13 true true q15) (Tropic.Op.ltNot q13 q92 q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q95)
                    have q98 := Tropic.Step.prod_sign q13 q14 q15 q3 rfl false false (Classical.byContradiction q94) (Classical.byContradiction q97)
                    let q101 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    let q102 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q101
                    have q106 := Tropic.Step.prod_nz q13 q14 q15 q3 rfl (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Step.cmp_z _ _ _ _ q17)
                    have q111 := Tropic.Mag.strong _ _ q33 _ _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 6 q19 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q18
                    have q112 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 q33 _ q14 (@Tropic.Mag.leftMark q13 q33 _ p (Tropic.Mag.rootMark q13 q33)))
                    have q113 := Tropic.spot_intro q13 q30 7 (Tropic.Step.cost q13 q19) 27 rfl rfl
                    have q116 := fun (q114 : Tropic.Good q13 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q13 true true q19) (Tropic.Op.ltNot q13 q92 q19) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q13 q19 true q114)
                    have q117 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q13 q30 6 q19 27 rfl rfl) _ _ q113 (Tropic.Step.cost_lb q13 q19) q116 q42
                    have q118 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q113 q112) _ q117
                    have q121 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                    have q122 := @Tropic.X.NF.mul.{0} q13 q4 q4 q5 q86 q86 q60 (Tropic.Op.powTwo q13 q4) (Tropic.X.NF.atom q13 q4) (Tropic.X.NF.atom q13 q4) q121
                    have q132 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q59
                    have q133 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q132 (@Eq.refl Bool true)
                    have q141 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q142 := Tropic.X.NF.sub _ q92 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) _ _ (Tropic.Op.negRow q13 x) rfl (Tropic.X.NF.atom q13 x) q141
                    have q143 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q144 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q143 q85
                    have q145 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 (|x|) q20) (Tropic.X.NF.atom q13 (|x|)) q142 q144
                    have q146 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q147 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    have q148 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q143 q146 q147
                    have q154 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q155 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q73 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q74) q86 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                      (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q74) q154 q85
                    have q156 := Tropic.X.D.good _ true x false _ _ q88 (Tropic.Op.minX q13 (|x|) q3)
                    have q157 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q158 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q101
                    have q159 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q158
                    have q160 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q157 q159
                    have q173 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q141 q85
                    have q174 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 (|x|) x) (Tropic.X.NF.atom q13 (|x|)) (Tropic.X.NF.atom q13 x) q173
                    have q175 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q141 q146 q147
                    let q177 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q74
                    have q178 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q177
                    have q179 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q141 q178
                    let q181 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    have q182 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q181
                    have q183 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q14 _ _ _ 1 q182
                    have q184 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q183 rfl
                    let q185 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q14 (nat_lit 1) q181
                    let q186 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q185
                    have q187 := Tropic.X.NF.mul q13 q14 q15 q3 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q181) q186 (@Eq.refl (NSA.Obj.El q2) q3) (Tropic.X.NF.atom q13 q14) (Tropic.X.NF.atom q13 q15) q184
                    have q189 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q186
                    have q190 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q84 q189
                    have q191 := Tropic.X.NF.sub q13 q3 q4 q25 q186 q86 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q186 q73) (Tropic.Op.subRow q13 q3 q4) q187 (Tropic.X.NF.atom q13 q4) q190
                    have q192 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q185 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q193 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q192 q84 q147
                    have q195 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86
                    have q196 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q192 q195
                    have q198 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q177 q86
                    have q199 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q154 q157 q147
                    have q201 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q13 q21 q23)
                    have q203 := Tropic.Step.prod_sign _ _ _ _ q201 false false (Tropic.Op.maxY q13 x q20) (Tropic.Op.minX q13 (|x|) q3)
                    have q212 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q53 rfl
                    have q213 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                    let q214 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q61
                    have q215 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q59) q214
                    have q216 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q212 q213 q215
                    have q217 := Tropic.X.NF.mul _ q4 _ q24 _ _ _ (@Eq.refl (NSA.Obj.El q2) q24) (Tropic.X.NF.atom q13 q4) q88 q216
                    have q218 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61
                    have q219 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q218 (@Eq.refl Bool true)
                    have q220 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q132 rfl
                    let q221 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q61
                    have q222 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q221 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q59)
                    have q223 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q219 q220 q222
                    have q225 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q59 (⟨3, 0, 0⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q226 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q221 q60
                    have q227 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q221 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q59) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨3, 0, 0⟩) q59) q60 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q221 q60) q225 q226
                    have q228 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q185
                    have q229 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) x _ _ _ 1 q228
                    have q230 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q229 rfl
                    have q231 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) (|x|) _ _ _ 1 q228
                    have q232 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
                    let q233 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) x (nat_lit 1) q185
                    let q234 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q233
                    let q235 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (|x|) (nat_lit 1) q185
                    let q236 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q235
                    have q237 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q234 q236
                    have q238 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q230 q232 q237
                    have q240 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q235
                    have q241 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q240 (@Eq.refl Bool true)
                    have q242 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q233
                    have q243 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q242 (@Eq.refl Bool true)
                    let q244 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q233
                    have q245 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q235) q244
                    have q246 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q241 q243 q245
                    have q247 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) x _ _ _ 1 q65
                    have q248 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q247 (@Eq.refl Bool true)
                    let q249 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) x (nat_lit 1) q55
                    let q250 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q249
                    have q251 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q234 q250
                    have q252 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q230 q248 q251
                    have q253 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q236 q62
                    let q254 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q236 q62
                    have q255 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q186 q73 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q74) q236 q62 q254 q232 q67 q253
                    have q256 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q234 q250) q254
                    have q257 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q252 q255 q256
                    have q260 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q229 rfl
                    have q261 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q247 rfl
                    let q262 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q233
                    let q263 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q249
                    have q264 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q262 q263
                    have q265 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q260 q261 q264
                    have q266 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q262 q263) q254
                    have q267 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q265 q255 q266
                    have q268 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q26) q145 q191 q267
                    have q269 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q233 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q270 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q249 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q271 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q234 q250 q262 q263 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (@Cash.Proof.z
                      (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q269 q270 q147
                    have q272 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q235 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    let q273 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q235
                    have q274 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q273 q78
                    have q275 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q272 q76 q274
                    have q276 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q273 q78)
                    have q277 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q275 q271 q276
                    have q279 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q78 q244
                    have q280 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q235 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q281 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q78
                    have q282 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q273 q78 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q235) (@Cash.Proof.z (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13)) q78 q280 q281
                    have q283 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q282 q279
                    have q285 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                    have q286 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60
                    have q287 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q221 q60 q78 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q60 q285 q286
                    have q288 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60 q244
                    have q289 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q78 q244 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q221 q60) q60 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q60 q244) q287 q288
                    have q291 := Tropic.Op.scaleMul _ q16 q5 q6 _ _ rfl (Tropic.Op.oneRow q13)
                    have q292 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
                    have q293 := Tropic.X.NF.scale q13 q5 q6 q60 q60 0 1 0 0 (@Eq.refl Bool true) q291 q122 q292
                    have q294 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q185
                    have q295 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) x _ _ _ 1 q294
                    have q296 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q295 rfl
                    have q297 := Tropic.Op.scaleMul q13 2 q3 q8 1 2 rfl (Tropic.Op.castRow q13 2)
                    have q298 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q228 rfl
                    let q299 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q185
                    have q300 := Tropic.X.NF.scale q13 q3 q8 q186 q299 0 2 1 0 rfl q297 q187 q298
                    have q301 := Tropic.X.NF.mul q13 q8 x q9 q299 q102 q244 (@Eq.refl (NSA.Obj.El q2) q9) q300 (Tropic.X.NF.atom q13 x) q296
                    have q302 := Tropic.X.NF.add q13 q6 q9 q10 q60 q244 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60 q244) rfl q293 q301 q288
                    let q317 := Tropic.Op.mul q13 x q25
                    have q324 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q84 q146 q147
                    let q327 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q185
                    have q328 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q327 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 q177)
                    have q331 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q143 q85
                    have q333 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86
                    have q334 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q146 q333
                    have q335 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q327 q86
                    have q336 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q327 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 q177) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨1, 0, 0⟩) q74) q86 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q327 q86) q334 q335
                    have q337 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q185 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q338 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q337 q154 q147
                    have q345 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q29) false false (Tropic.Op.maxY q13 x q20) q98
                    have q347 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q101
                    have q348 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q347 rfl
                    have q350 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q101 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q351 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q158 q177
                    have q352 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q350 q351
                    have q354 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q141 q157 q147
                    have q366 := Tropic.X.D.good _ true q4 false _ _ q88 (Tropic.Op.minX q13 (|x|) q3)
                    have q367 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q73
                    have q368 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q73 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q74) q177 (@Cash.Proof.z (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13)) q73 q157 q367
                    have q369 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q102 q73
                    have q370 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q102 q177 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q73 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨1, 0, 0⟩) q74)) q73 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q102 q73) q368 q369
                    have q371 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q73
                    have q372 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q102 q73 q158 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q73 q141 q371
                    have q379 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q158 q73
                    have q380 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q158 q177 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q73 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨1, 0, 0⟩) q74)) q73 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q158 q73) q368 q379
                    have q381 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q143 q371
                    have q397 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q412 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q143 q178
                    have q417 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q13 q27 q23)
                    have q419 := Tropic.Step.prod_sign _ _ _ _ q417 false false (Tropic.Op.maxX q13 x q20) (Tropic.Op.minX q13 (|x|) q3)
                    have q422 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q218 rfl
                    have q423 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q132 rfl
                    have q424 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q78 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q59)
                    have q425 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q422 q423 q424
                    have q427 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q59 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q428 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q78 q60
                    have q429 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q78 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q59) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨0, 1, 0⟩) q59) q60 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q78 q60) q427 q428
                    have q431 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q235 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q432 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q433 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q236 q62 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q235) q214 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                      (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q431 q432 q147
                    have q434 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q433 q271 q147
                    have q436 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q262 q236
                    have q437 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q102 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q74) q186 q262 q236 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q236 q262) q260 q232 q436
                    have q438 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q29) q145 q187 q437
                    have q439 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q240 rfl
                    have q440 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q242 rfl
                    have q441 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q273 q244
                    have q442 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q236 q262 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))) q273 q244
                      (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q273 q244) q439 q440 q441
                    have q445 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q233 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q446 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q249 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q447 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q262 q263 q234 q250 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (@Cash.Proof.z
                      (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q445 q446 q147
                    have q448 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q254 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q262 q263) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf
                      (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q235) q214) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q234 q250) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (@Cash.Proof.z
                      (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q433 q447 q147
                    have q450 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q235 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q451 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q236 q214
                    have q452 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q235) q214 q273 q236 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q236 q214) q450 q451
                    have q453 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q233 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q454 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q262 q250
                    have q455 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q234 q250 q244 q262 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q262 q250) q453 q454
                    have q456 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q236 q214) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q262 q250)
                    have q457 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q452 q455 q456
                    have q458 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q233 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q459 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q244
                    have q460 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q262 q263 q262 q250 q244 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q244 q458 q446 q459
                    have q461 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q221 q244
                    have q462 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q235 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q463 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q464 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q221
                    have q465 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q235) q214 q236 q214 (@Cash.Proof.z (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13)) q221 q221 q462 q463 q464
                    have q466 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q465 q460 q461
                    have q468 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q469 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q78 q60 q221 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q60 q468 q286
                    have q470 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q221 q244 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q78 q60) q60 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q60 q244) q469 q288
                    have q497 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q141 q85
                    have q507 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q143 q157 q147
                    have q509 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q347 rfl
                    have q511 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q101 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q512 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q102 q177
                    have q513 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q511 q512
                    have q516 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q13 q27 q3)
                    have q517 := Tropic.Step.prod_sign _ _ _ _ q516 false false (Tropic.Op.maxX q13 x q20) q98
                    have q527 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q327
                    have q528 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q327 q86 q73 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q327 q84 q527
                    have q583 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q26) false false (Tropic.Op.maxY q13 x q20) (Tropic.Op.minY q13 (|x|) q3)
                    have q604 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q214
                    have q605 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q235) q214 q236 (@Cash.Proof.z (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13)) q214 q462 q604
                    have q606 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q244 q263
                    let q607 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q244 q263
                    have q608 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q262 q263 q262 q244 q607 q458 q606
                    have q609 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q214 q607
                    have q610 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q605 q608 q609
                    have q612 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q613 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q62 q79
                    have q614 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q78 q79 q214 q62 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q62 q79) q612 q613
                    have q615 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q62 q79) q607
                    have q616 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q614 q615
                    have q617 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q74
                    have q618 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) x _ _ _ 1 q617
                    have q619 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q618 rfl
                    let q620 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) x (nat_lit 1) q74
                    let q621 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q620
                    have q622 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q263 q621
                    have q623 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q261 q619 q622
                    have q624 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q621 q263) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q62 q71)
                    have q625 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q623 q75 q624
                    have q627 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q628 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q432 q627 q147
                    have q629 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q620 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q630 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q629 q446 q147
                    have q631 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q628 q630 q147
                    have q632 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q74
                    have q633 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) x _ _ _ 1 q632
                    have q634 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q633 rfl
                    have q635 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q620) q71
                    have q636 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q634 q69 q635
                    have q637 := @Cash.Proof.preB _ (Tropic.X.NF.setup q13) x _ _ _ 1 1 q52
                    have q638 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q637 rfl
                    have q639 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q618 rfl
                    let q640 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) x (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    let q641 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q640
                    have q642 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q641 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q620)
                    have q643 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q638 q639 q642
                    have q644 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q641 q71
                    have q645 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q620 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                    let q646 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q641 q71
                    have q647 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q646 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q620)
                    have q648 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q644 q645 q647
                    have q649 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q643 q636 q648
                    have q670 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q620
                    have q671 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 3⟩) (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) q670 rfl
                    have q672 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q640
                    have q673 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 3⟩) (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) q672 rfl
                    have q674 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q70
                    have q675 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 3⟩) (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) q674 rfl
                    have q676 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 3⟩) q640) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 3⟩) q70)
                    have q677 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q673 q675 q676
                    have q678 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 3⟩) q640) (@Cash.Proof.leaf
                      (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 3⟩) q70)) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q620)
                    have q679 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q677 q671 q678
                    have q680 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q637 rfl
                    have q681 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q641 q621
                    have q682 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q102 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q74) q102 q641 q621 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q641 q621) q680 q619 q681
                    have q683 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q633 rfl
                    have q684 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q621 q71
                    have q685 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q102 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q74) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨1, 0, 0⟩) q74) q621 q71 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q71 q621) q683 q69 q684
                    have q686 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q620 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q687 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q646 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q620)
                    have q688 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q644 q686 q687
                    have q689 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q682 q685 q688
                    have q690 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q22) q145 q145 q689
                    have q691 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 3⟩) (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) q670 rfl
                    have q692 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q672 rfl
                    have q693 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q674 rfl
                    have q694 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 3⟩) q640) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 3⟩) q70)
                    have q695 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q692 q693 q694
                    have q696 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 3⟩) q640) (@Cash.Proof.leaf
                      (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 3⟩) q70)) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q620)
                    have q697 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q695 q691 q696
                    have q699 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q640 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                    have q700 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q70 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                    have q701 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q699 q700 q147
                    have q702 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q620 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                    have q703 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q621
                    have q704 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 3⟩) q640)
                      (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 3⟩) q70)) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q620) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 3⟩) q640) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 3⟩) q70)) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨1, 0, 1⟩) q620) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q621 q621 q701 q702 q703
                    have q706 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q620 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q707 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q250
                    have q708 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q620) q250 q621 (@Cash.Proof.z (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13)) q250 q706 q707
                    have q709 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q214 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q70)) q250
                    have q710 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q708 q709
                    have q712 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60
                    have q713 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q627 q712
                    have q714 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q432 q713 q286
                    have q715 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q446 q459
                    have q716 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q62 q79) q607 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q214
                      (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q70)) q250 q60 q244 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60 q244) q714 q715 q288
                    have q741 := fun (q1 : ¬Grow p q10 1) => have q525 := (fun (q99 : Tropic.Promo q13 true q3 q4) => have q107 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q99) q106 :); have q152 := (fun
                      (q150 : ¬Tropic.Good q13 true false q4) => Tropic.Step.promo_sign _ _ _ _ q99 (Tropic.Step.sign_cover _ _ q150) :); have q153 := (Tropic.X.D.good q13 true x false q4 q86 (Tropic.X.NF.atom q13 q4)
                      (Classical.byContradiction q152) :); have q363 := (fun (q105 : Tropic.Promo q13 true q4 x) => have q108 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q105) q107 :);
                      have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) h q108 q34 :); have q110 := (Tropic.Mag.plus _ _ _ _
                      (@Tropic.Mag.ofUnit q13 q30 q33 _ (@Tropic.Mag.ofMul q13 q30 q14 _ (Tropic.spot_intro q13 q30 2 q14 27 rfl rfl) q15 _ (Tropic.spot_intro q13 q30 1 q15 27 rfl rfl) q3 _ (@Tropic.spot_intro q13 q30 14 q3 27 rfl rfl) rfl
                      (@Tropic.Step.prod_nz q13 q14 q15 q3 rfl (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Step.cmp_z _ _ _ _ q17)))) _ (Tropic.Mag.plus _ _ _ _ q35 _ q109) :); have q119 := (Tropic.Mag.plus _ _ _ _ q110 _
                      (Tropic.Mag.plus _ _ _ _ q111 _ q118) :); have q124 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q30 q33 _ (@Tropic.Mag.ofMul q13 q30 q4 _ (@Tropic.spot_intro q13 q30 10 q4 27 rfl rfl) q4 _
                      (@Tropic.spot_intro q13 q30 10 q4 27 rfl rfl) q5 _ (@Tropic.spot_intro q13 q30 11 q5 27 rfl rfl) (Tropic.Op.powTwo q13 q4) (@Tropic.Step.prod_nz q13 q4 q4 q5 (Tropic.Op.powTwo q13 q4) q107 q107))) _
                      (@Tropic.Mag.plus q13 q30 q33 _ (@Tropic.Mag.times q13 q30 q33 _ q109 2) _ q111) :); have q130 := (fun (q123 : Tropic.Cmp q13 q31 q10 q5) => have q125 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 11 q5 27 rfl rfl) q123 (Tropic.Step.cmp_z q13 p q10 q16 q1) q42 :); have q126 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 q30 q33 _
                      (@Tropic.Mag.weak q13 q30 q33 q31 q4 _ (@Tropic.spot_intro q13 q30 10 q4 27 rfl rfl) x _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q105) q107 q42) 2) _ q125 :);
                      have q127 := (Tropic.Mag.plus _ _ _ _ q124 _ (Tropic.Mag.plus _ _ _ _ q118 _ q126) :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q1 q18 _ q127 (@Tropic.checked q13 q30 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q128) :) :);
                      have q131 := (@Tropic.X.D.small.{0} q13 false q10 false q5 q60 q122 q130 :); have q134 := (Tropic.X.D.scale q13 false q10 false 3 0 q60 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨3, 0, 0⟩) q59) q131 q133 :); have q136 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q13 q30 10 q4 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q105) q107 q42 :);
                      have q163 := (fun (q140 : ¬Tropic.Cmp q13 q31 x q21) => have q149 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q145 q140) q148 :); have q161 := (Tropic.X.D.plus _ _ _ _ _ _ q149
                      (Tropic.X.D.plus _ _ _ _ _ _ q153 q156 q155) q160 :); have q162 := (Tropic.X.D.doneNeg _ _ _ _ _ q161 (Tropic.X.NF.atom q13 x) q141 :); (Tropic.Step.promo_sign _ _ _ _ q105 q162 :) :);
                      have q164 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q163) q108 :); have q171 := (fun (q169 : ¬Tropic.Good q13 false false q27) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q163) q108
                      (Tropic.Op.maxComp q13 x q20 q169) :); have q172 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q171) :); have q176 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q174 q172) q175 :);
                      have q211 := (fun (q135 : Tropic.Cmp q13 q31 q10 q24) => have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q30 q33 _ (@Tropic.Mag.ofMul q13 q30 q4 _ (@Tropic.spot_intro q13 q30 10 q4 27 rfl rfl) q23 _
                      (@Tropic.spot_intro q13 q30 12 q23 27 rfl rfl) q24 _ (@Tropic.spot_intro q13 q30 13 q24 27 rfl rfl) rfl (@Tropic.Step.cmp_link q13 q31 q10 q24 q135 (Tropic.Step.cmp_z q13 p q10 q16 q1)))) _ q136 :);
                      have q138 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 13 q24 27 rfl rfl) q135 (Tropic.Step.cmp_z q13 p q10 q16 q1) q42 :); have q167 := (fun
                      (q165 : Tropic.Good q13 false false q23) => Tropic.Step.cmp_link _ _ _ _ q135 (Tropic.Step.cmp_z q13 p q10 q16 q1) (Tropic.Step.prod_right _ q4 _ q24 rfl q165) :); have q188 := (Tropic.Step.of_zero _ _ true
                      (Tropic.Op.minComp _ _ _ q167) :); have q194 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q191 q188) q193 :); have q197 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.good _ _ q23 false _ q186 q187 q98) q194 q196 :); have q205 := (fun (q139 : ¬Tropic.Cmp q13 q31 q23 x) => have q168 := (Tropic.X.D.small q13 true q23 true x q102 (Tropic.X.NF.atom q13 x) q139 :);
                      have q180 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q168 q143) q176 q179 :); have q200 := (Tropic.X.D.doneNeg q13 true q23 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 q177)
                      (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q73 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q74)) (Tropic.X.D.plus _ _ _ _ _ _ q180 q197 q198) q88 q199 :);
                      have q202 := (Tropic.Step.prod_sign _ _ _ _ q201 false _ (Tropic.Op.maxY q13 x q20) q200 :); (Tropic.Step.prod_nz _ _ _ _ rfl q164 q167 (Tropic.Step.sign_zero _ _ q203 q202) :) :);
                      have q206 := (Tropic.Mag.weak q13 q30 q33 q31 q23 (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.spot_intro q13 q30 12 q23 27 rfl rfl) x (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro q13 q30 5 x 27 rfl rfl)
                      (Classical.byContradiction q205) q167 q42 :); have q207 := (Tropic.Mag.plus _ _ _ _ q137 _ (Tropic.Mag.plus _ _ _ _ q138 _ q206) :); have q208 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q30 q33 _
                      (@Tropic.Mag.plus q13 q30 q33 _ (@Tropic.Mag.times q13 q30 q33 _ q109 2) _ q111) _ q118) _ q207 :); have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q1 q18 _ q208 (@Tropic.checked q13 q30 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q209) :) :);
                      have q224 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q217 q211) q223 :); have q239 := (Tropic.X.D.good _ false q10 true _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q174 q187 q238)
                      (@Tropic.Step.prod_left q13 q27 q3 _ rfl (Classical.byContradiction q171)) :); have q258 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q28) (Classical.byContradiction q171) :);
                      have q259 := (Tropic.X.D.good _ false q10 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q174 q191 q257) q258 :); have q304 := (fun (q120 : ¬Tropic.Cmp q13 q31 q10 q26) => have q278 := (Tropic.X.D.plus _ _ _ _ _ _ q259
                      (Tropic.X.D.small _ false _ false _ _ q268 q120) q277 :); have q284 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q239 q246) q278 q283 :); have q290 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.plus _ _ _ _ _ _ q134 q224 q227) q284 q289 :); (Tropic.Step.cmp_z q13 p q10 q16 q1 (Tropic.X.D.donePos _ _ _ _ q290 q302) :) :); have q305 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q304)
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) :); have q306 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q30 8 q21 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 15 q25 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q30 16 q26 27 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q26) q305 :); have q307 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.ofUnit _ _ q33 _ q306) :); have q308 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 16 q26 27 rfl rfl) (Classical.byContradiction q304) (Tropic.Step.cmp_z q13 p q10 q16 q1) q42 :); have q313 := (fun
                      (q310 : Tropic.Good q13 false false q25) => have q311 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q26) q310 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q304)
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) q311 :) :); have q316 := (fun (q314 : ¬Tropic.Good q13 true false x) => Tropic.Step.promo_sign _ _ _ _ q105 (Tropic.Step.sign_cover _ _ q314) :);
                      have q318 := (Tropic.Step.prod_sign _ _ q25 q317 rfl _ false (Classical.byContradiction q316) (Tropic.Op.minY q13 (|x|) q3) :); have q322 := (fun (q319 : ¬Tropic.Good q13 false false q23) =>
                      have q320 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q26) (Tropic.Op.minComp _ _ _ q319) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q304)
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) q320 :) :); have q323 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q322) :); have q325 := (Tropic.X.D.negate q13 true q25 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q73 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q74)) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 q177)
                      (Tropic.X.D.good _ _ q25 _ _ _ q88 q323) q324 :); have q330 := (Tropic.X.D.good _ _ q25 _ _ q102 (Tropic.X.NF.atom q13 x) (Classical.byContradiction q316) :); have q332 := (Tropic.X.D.plus _ _ _ _ _ _ q330
                      (@Tropic.X.D.good q13 _ q25 _ q27 _ q174 (@Tropic.Op.maxX q13 x q20)) q331 :); have q342 := (fun (q309 : ¬Tropic.Cmp q13 q31 q25 q3) => have q326 := (Tropic.X.D.small q13 true q25 true q3 q186 q187 q309 :);
                      have q329 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q326 q192) q325 q328 :); have q339 := (Tropic.X.D.doneNeg q13 true q25 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q327 q86)
                      (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q186 q73) (Tropic.X.D.plus _ _ _ _ _ _ q332 q329 q336) q191 q338 :); have q340 := (Tropic.Step.prod_sign _ _ _ q317 rfl _ _
                      (Classical.byContradiction q316) q339 :); (Tropic.Step.prod_nz _ x _ _ rfl q108 q313 (Tropic.Step.sign_zero _ _ q318 q340) :) :); have q343 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q13 q30 15 q25 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 14 q3 27 rfl rfl) (Classical.byContradiction q342) q313 q42 :); have q349 := (Tropic.X.D.negate _ _ _ _ _
                      (@Tropic.X.D.good q13 _ q21 _ q27 _ q174 q172) q175 :); have q357 := (fun (q344 : ¬Tropic.Cmp q13 q31 q21 x) => have q346 := (Tropic.X.D.small q13 true q21 true x q102 (Tropic.X.NF.atom q13 x) q344 :);
                      have q353 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q346 q348) q349 q352 :); have q355 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.X.D.doneNeg _ _ _ _ _ q353 q145 q354) q98 :);
                      (Tropic.Step.prod_nz _ _ _ _ rfl q164 q106 (Tropic.Step.sign_zero q13 q29 q345 q355) :) :); have q358 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q30 8 q21 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) (Classical.byContradiction q357) q164 q42 :); have q359 := (Tropic.Mag.plus _ _ _ _ q308 _ (Tropic.Mag.plus _ _ _ _ q343 _ q358) :); have q360 := (Tropic.Mag.plus _ _ _ _
                      (Tropic.Mag.plus _ _ _ _ q39 _ q307) _ q359 :); have q361 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q1 q18 _
                      (Tropic.Mag.plus _ _ _ _ q119 _ q360) (@Tropic.checked q13 q30 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q361) :) :); have q364 := (Tropic.X.D.lack q13 q4 true x q102
                      (Tropic.X.NF.atom q13 x) q363 :); have q375 := (fun (q104 : ¬Tropic.Cmp q13 q31 q4 q27) => have q365 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q174 q104) q175 :);
                      have q373 := (Tropic.X.D.plus q13 true q4 q158 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q102 q73) q73 (Tropic.X.D.negate _ _ _ _ _ q364 q143) (Tropic.X.D.plus _ _ _ _ _ _ q365 q366 q370) q372 :);
                      have q374 := (Tropic.X.D.doneNeg _ _ _ _ _ q373 (Tropic.X.NF.atom q13 q4) q84 :); (Tropic.Step.promo_sign _ _ _ _ q99 q374 :) :); have q376 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q375) q107 :);
                      have q377 := (Tropic.Step.of_zero _ q21 true (Tropic.Op.maxComp q13 x q20 q376) :); have q378 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q4 _ _ _ q145 q377) q148 :); have q384 := (fun
                      (q100 : ¬Tropic.Promo q13 false q4 x) => have q103 := (Tropic.X.D.lack q13 q4 false x q102 (Tropic.X.NF.atom q13 x) q100 :); have q382 := (Tropic.X.D.plus q13 true q4 q102 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q158 q73) q73 q103 (Tropic.X.D.plus _ _ _ _ _ _ q378 q366 q380) q381 :); have q383 := (Tropic.X.D.doneNeg _ _ _ _ _ q382 (Tropic.X.NF.atom q13 q4) q84 :);
                      (Tropic.Step.promo_sign _ _ _ _ q99 q383 :) :); have q385 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q384) :); have q386 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) h (Tropic.Step.cmp_link _ q31 _ _ q385 q107) q34 :); have q387 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q30 q33 _ (@Tropic.Mag.ofMul q13 q30 q14 _
                      (Tropic.spot_intro q13 q30 2 q14 27 rfl rfl) q15 _ (Tropic.spot_intro q13 q30 1 q15 27 rfl rfl) q3 _ (@Tropic.spot_intro q13 q30 14 q3 27 rfl rfl) rfl (@Tropic.Step.prod_nz q13 q14 q15 q3 rfl
                      (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Step.cmp_z _ _ _ _ q17)))) _ (Tropic.Mag.plus _ _ _ _ q35 _ q386) :); have q388 := (Tropic.Mag.plus _ _ _ _ q387 _ (Tropic.Mag.plus _ _ _ _ q111 _ q118) :);
                      have q391 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q30 q33 _ (@Tropic.Mag.ofMul q13 q30 q4 _ (Tropic.spot_intro q13 q30 10 q4 27 rfl rfl) q4 _ (Tropic.spot_intro q13 q30 10 q4 27 rfl rfl) q5 _
                      (Tropic.spot_intro q13 q30 11 q5 27 rfl rfl) (Tropic.Op.powTwo q13 q4) (@Tropic.Step.prod_nz q13 q4 q4 q5 (Tropic.Op.powTwo q13 q4) q107 q107))) _ (@Tropic.Mag.plus q13 q30 q33 _
                      (@Tropic.Mag.times q13 q30 q33 _ q386 2) _ q111) :); have q395 := (fun (q390 : Tropic.Cmp q13 q31 q10 q5) => have q392 := (Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.plus q13 q30 q33 _ (@Tropic.Mag.times q13 q30 q33 _
                      (@Tropic.Mag.weak q13 q30 q33 q31 q4 _ (Tropic.spot_intro q13 q30 10 q4 27 rfl rfl) x _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) q385 q107 q42) 2) _ (@Tropic.Mag.weak q13 q30 q33 q31 q10 _
                      (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q5 _ (Tropic.spot_intro q13 q30 11 q5 27 rfl rfl) q390 (Tropic.Step.cmp_z q13 p q10 q16 q1) q42)) :); have q393 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q391 _ q392) (@Tropic.checked q13 q30 _ 27 rfl (@Eq.refl Bool true)) :);
                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q393) :) :); have q396 := (Tropic.X.D.small q13 false q10 true q5 q60 q122 q395 :); have q398 := (Tropic.X.D.negate q13 false q10 q60 (@Cash.Proof.leaf
                      (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q59) q396 q397 :); have q404 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q13 q30 10 q4 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) q385 q107 q42 :); have q421 := (fun (q399 : Tropic.Cmp q13 q31 q10 q24) => have q402 := (fun (q400 : Tropic.Good q13 false false q23) => Tropic.Step.cmp_link _ _ _ _ q399
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) (Tropic.Step.prod_right _ q4 _ q24 rfl q400) :); have q405 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q30 q33 _ (@Tropic.Mag.ofMul q13 q30 q4 _
                      (Tropic.spot_intro q13 q30 10 q4 27 rfl rfl) q23 _ (Tropic.spot_intro q13 q30 12 q23 27 rfl rfl) q24 _ (Tropic.spot_intro q13 q30 13 q24 27 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q24)
                      (@Tropic.Step.cmp_link q13 q31 q10 q24 q399 (Tropic.Step.cmp_z q13 p q10 q16 q1)))) _ q404 :); have q410 := (fun (q403 : Tropic.Cmp q13 q31 q23 x) => have q406 := (Tropic.Mag.plus _ _ _ _ q405 _
                      (@Tropic.Mag.plus q13 q30 q33 _ (@Tropic.Mag.weak q13 q30 q33 q31 q10 _ (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q24 _ (Tropic.spot_intro q13 q30 13 q24 27 rfl rfl) q399 (Tropic.Step.cmp_z q13 p q10 q16 q1) q42) _
                      (@Tropic.Mag.weak q13 q30 q33 q31 q23 _ (Tropic.spot_intro q13 q30 12 q23 27 rfl rfl) x _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) q403 q402 q42)) :); have q407 := (Tropic.Mag.plus _ _ _ _
                      (@Tropic.Mag.plus q13 q30 q33 _ (@Tropic.Mag.plus q13 q30 q33 _ (@Tropic.Mag.times q13 q30 q33 _ q386 2) _ q111) _ q118) _ q406 :); have q408 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q1 q18 _ q407 (@Tropic.checked q13 q30 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
                      (Tropic.Mag.joinOut _ _ _ _ q48 q408) :) :); have q411 := (Tropic.X.D.small q13 true q23 false x q102 (Tropic.X.NF.atom q13 x) q410 :); have q413 := (Tropic.X.D.plus _ _ _ _ _ _ q411 (@Tropic.X.D.negate q13 _ q23 _ _
                      (@Tropic.X.D.good q13 _ q23 _ q21 _ q145 q377) q148) q412 :); have q414 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q13 _ q23 _ q25 _ q191 (@Tropic.Step.of_zero q13 q25 _
                      (@Tropic.Op.minComp q13 _ q3 q402))) q193 :); have q415 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q23 false _ q186 q187 q98) q414 q196 :); have q416 := (Tropic.X.D.doneNeg _ _ _ _ _
                      (Tropic.X.D.plus _ _ _ _ _ _ q413 q415 q198) q88 q199 :); have q418 := (Tropic.Step.prod_sign _ _ _ _ q417 false _ (Tropic.Op.maxX q13 x q20) q416 :); (Tropic.Step.prod_nz _ _ _ _ rfl q376 q402
                      (Tropic.Step.sign_zero _ _ q419 q418) :) :); have q426 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q217 q421) q425 :); have q435 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl
                      (NSA.Obj.El q2) q29) (Tropic.Op.maxComp q13 x q20 q376) :); have q443 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ false q10 false _ _ q438 q435) q442 :); have q444 := (Tropic.Step.prod_left _ _ _ _
                      (@Eq.refl (NSA.Obj.El q2) q26) (Tropic.Op.maxComp q13 x q20 q376) :); have q449 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ false q10 true _ _ q268 q444) q448 :); have q473 := (fun
                      (q389 : ¬Tropic.Cmp q13 q31 q10 q28) => have q430 := (Tropic.X.D.small _ false _ true _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q174 q191 q257) q389 :); have q467 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.negate _ _ _ _ _ q430 q434) (Tropic.X.D.plus _ _ _ _ _ _ q443 q449 q457) q466 :); have q471 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q398 q426 q429) q467 q470 :);
                      (Tropic.Step.cmp_z q13 p q10 q16 q1 (Tropic.X.D.donePos _ _ _ _ q471 q302) :) :); have q474 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q473) (Tropic.Step.cmp_z q13 p q10 q16 q1) :);
                      have q475 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q30 17 q27 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 15 q25 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 18 q28 27 rfl rfl) rfl q474 :);
                      have q476 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.ofUnit _ _ q33 _ q475) :); have q481 := (fun (q478 : Tropic.Good q13 false false q25) => have q479 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl
                      (NSA.Obj.El q2) q28) q478 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q473) (Tropic.Step.cmp_z q13 p q10 q16 q1) q479 :) :); have q484 := (fun (q482 : Tropic.Cmp q13 q31 x q21) =>
                      Tropic.Step.cmp_link _ _ _ _ q482 (Tropic.Step.cmp_link _ q31 _ _ q385 q107) (Tropic.Op.maxComp q13 x q20 q376) :); have q485 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q145 q484) q148 :);
                      have q486 := (Tropic.X.D.plus _ _ _ _ _ _ q485 (Tropic.X.D.plus _ _ _ _ _ _ q153 q156 q155) q160 :); have q487 := (Tropic.X.D.doneNeg _ _ _ _ _ q486 (Tropic.X.NF.atom q13 x) q141 :); have q492 := (fun
                      (q489 : ¬Tropic.Good q13 false false q23) => have q490 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q28) (Tropic.Op.minComp _ _ _ q489) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q473)
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) q490 :) :); have q493 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q492) :); have q494 := (Tropic.X.D.negate _ _ _ _ _
                      (Tropic.X.D.good _ _ q25 _ _ _ q88 q493) q324 :); have q496 := (Tropic.X.D.good _ _ q25 _ _ q102 (Tropic.X.NF.atom q13 x) q487 :); have q498 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q496 q143)
                      (@Tropic.X.D.good q13 _ q25 _ q21 _ q145 (Tropic.Op.maxY q13 x q20)) q497 :); have q501 := (Tropic.Step.prod_sign _ _ q25 q317 rfl _ false q487 (Tropic.Op.minY q13 (|x|) q3) :); have q503 := (fun
                      (q477 : ¬Tropic.Cmp q13 q31 q25 q3) => have q488 := (Tropic.X.D.small q13 true q25 true q3 q186 q187 q477 :); have q495 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q488 q192) q494 q328 :);
                      have q499 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q498 q495 q336) q191 q338 :); have q500 := (Tropic.Step.prod_sign _ _ _ q317 rfl _ _ q487 q499 :); (Tropic.Step.prod_nz q13 x q25 q317 (@Eq.refl
                      (NSA.Obj.El q2) q317) (Tropic.Step.cmp_link _ q31 _ _ q385 q107) q481 (Tropic.Step.sign_zero _ _ q500 q501) :) :); have q504 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q30 15 q25 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q30 14 q3 27 rfl rfl) (Classical.byContradiction q503) q481 q42 :); have q505 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q30 18 q28 27 rfl rfl) (Classical.byContradiction q473) (Tropic.Step.cmp_z q13 p q10 q16 q1) q42 :); have q510 := (Tropic.X.D.negate _ _ _ _ _
                      (@Tropic.X.D.good q13 _ q27 _ q21 _ q145 q377) q148 :); have q519 := (fun (q506 : ¬Tropic.Cmp q13 q31 q27 x) => have q508 := (Tropic.X.D.small q13 true q27 false x q102 (Tropic.X.NF.atom q13 x) q506 :);
                      have q514 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q508 q509) q510 q513 :); have q515 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.X.D.doneNeg _ _ _ _ _ q514 q174 q507) q98 :);
                      (Tropic.Step.prod_nz _ _ _ _ rfl q376 q106 (Tropic.Step.sign_zero _ _ q517 q515) :) :); have q520 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q30 17 q27 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) (Classical.byContradiction q519) q376 q42 :); have q521 := (Tropic.Mag.plus _ _ _ _ q504 _ (Tropic.Mag.plus _ _ _ _ q505 _ q520) :); have q522 := (Tropic.Mag.plus _ _ _ _
                      (Tropic.Mag.plus _ _ _ _ q39 _ q476) _ q521 :); have q523 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q1 q18 _
                      (Tropic.Mag.plus _ _ _ _ q388 _ q522) (@Tropic.checked q13 q30 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q523) :) :); have q526 := (Tropic.X.D.lack q13 q3 true q4 q86
                      (Tropic.X.NF.atom q13 q4) q525 :); have q533 := (fun (q90 : ¬Tropic.Cmp q13 q31 q3 q25) => have q529 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q191 q90) q193 :);
                      have q530 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q526 q154) q529 q528 :); have q531 := (Tropic.Step.sign_zero _ _ q98 (Tropic.X.D.doneNeg _ _ _ _ _ q530 q187 q337) :);
                      (Tropic.Step.prod_nz q13 q14 q15 q3 rfl (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Step.cmp_z _ _ _ _ q17) q531 :) :); have q535 := (fun (q89 : ¬Tropic.Good q13 false false q23) => Tropic.Step.cmp_link _ _ _ _
                      (Classical.byContradiction q533) q106 (Tropic.Op.minComp _ _ _ q89) :); have q536 := (Tropic.Step.prod_left _ _ _ _ q83 (Classical.byContradiction q535) :); have q537 := (Tropic.X.D.good _ false q10 false _ _
                      (Tropic.X.NF.mul _ _ _ _ _ _ _ q83 q88 q88 q82) q536 :); have q568 := (fun (q555 : ¬Tropic.Cmp q13 q31 q25 q3) => have q557 := (Tropic.X.D.small q13 true q25 true q3 q186 q187 q555 :);
                      have q558 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q557 q192) (@Tropic.X.D.negate q13 _ q25 _ _ (@Tropic.X.D.good q13 _ q25 _ q23 _ q88 (@Tropic.Step.of_zero q13 q23 _
                      (Classical.byContradiction q535))) q324) q328 :); have q562 := (fun (q556 : Tropic.Good q13 true false x) => have q559 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.plus q13 _ q25 q102 _ _
                      (@Tropic.X.D.good q13 _ q25 _ x q102 (Tropic.X.NF.atom q13 x) q556) (@Tropic.X.D.good q13 _ q25 _ q27 _ q174 (Tropic.Op.maxX q13 x q20)) q331) q558 q336 :); have q560 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q13
                      (|x|) q3) (Tropic.X.D.doneNeg _ _ _ _ _ q559 q191 q338) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q533) q106 q560 :) :); have q563 := (Tropic.X.D.good q13 true q25 true x q102
                      (Tropic.X.NF.atom q13 x) (Tropic.Step.sign_cover _ _ q562) :); have q564 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q563 q143) (@Tropic.X.D.good q13 _ q25 _ q21 _ q145
                      (Tropic.Op.maxY q13 x q20)) q497 :); have q565 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q564 q558 q336) q191 q338 :); have q566 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q13 (|x|) q3) q565 :);
                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q533) q106 q566 :) :); have q569 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q533) q106 :); have q570 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q13 q30 15 q25 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 14 q3 27 rfl rfl) (Classical.byContradiction q568) q569 q42 :); have q575 := (fun (q538 : Tropic.Cmp q13 q31 q10 q28) => have q543 := (fun
                      (q540 : Tropic.Good q13 false false q27) => have q541 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q28) q540 :); (Tropic.Step.cmp_link _ _ _ _ q538 (Tropic.Step.cmp_z q13 p q10 q16 q1) q541 :) :);
                      have q545 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q13 _ q27 _ q21 _ q145 (@Tropic.Step.of_zero q13 q21 _ (@Tropic.Op.maxComp q13 x q20 q543))) q148 :); have q549 := (fun (q539 : ¬Tropic.Cmp q13 q31 q27 x) =>
                      have q544 := (Tropic.X.D.small q13 true q27 false x q102 (Tropic.X.NF.atom q13 x) q539 :); have q546 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q544 q509) q545 q513 :);
                      have q547 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.X.D.doneNeg _ _ _ _ _ q546 q174 q507) q98 :); (Tropic.Step.prod_nz _ _ _ _ rfl q543 q106 (Tropic.Step.sign_zero _ _ q517 q547) :) :);
                      have q550 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q549) q543 :); have q551 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) h q550 q34 :); have q552 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q30 q33 _ (@Tropic.Mag.ofMul q13 q30 q14 _ (Tropic.spot_intro q13 q30 2 q14 27 rfl rfl) q15 _
                      (Tropic.spot_intro q13 q30 1 q15 27 rfl rfl) q3 _ (Tropic.spot_intro q13 q30 14 q3 27 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q3) q106)) _ (Tropic.Mag.plus _ _ _ _ q35 _ q551) :);
                      have q553 := (Tropic.Mag.plus _ _ _ _ q552 _ (Tropic.Mag.plus _ _ _ _ q111 _ q118) :); have q554 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.ofUnit q13 q30 q33 _ (@Tropic.Mag.ofMul q13 q30 q27 _
                      (Tropic.spot_intro q13 q30 17 q27 27 rfl rfl) q25 _ (Tropic.spot_intro q13 q30 15 q25 27 rfl rfl) q28 _ (Tropic.spot_intro q13 q30 18 q28 27 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q28)
                      (@Tropic.Step.cmp_link q13 q31 q10 q28 q538 (Tropic.Step.cmp_z q13 p q10 q16 q1)))) :); have q571 := (Tropic.Mag.plus _ _ _ _ q570 _ (@Tropic.Mag.plus q13 q30 q33 _ (@Tropic.Mag.weak q13 q30 q33 q31 q10 _
                      (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q28 _ (Tropic.spot_intro q13 q30 18 q28 27 rfl rfl) q538 (Tropic.Step.cmp_z q13 p q10 q16 q1) q42) _ (@Tropic.Mag.weak q13 q30 q33 q31 q27 _
                      (Tropic.spot_intro q13 q30 17 q27 27 rfl rfl) x _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) (Classical.byContradiction q549) q543 q42)) :); have q572 := (Tropic.Mag.plus _ _ _ _
                      (Tropic.Mag.plus _ _ _ _ q39 _ q554) _ q571 :); have q573 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q1 q18 _
                      (Tropic.Mag.plus _ _ _ _ q553 _ q572) (@Tropic.checked q13 q30 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q573) :) :); have q576 := (Tropic.X.D.small _ false _ true _ _
                      (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q174 q191 q257) q575 :); have q603 := (fun (q577 : Tropic.Cmp q13 q31 q10 q29) => have q582 := (fun (q579 : Tropic.Good q13 false false q21) =>
                      have q580 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q29) q579 :); (Tropic.Step.cmp_link _ _ _ _ q577 (Tropic.Step.cmp_z q13 p q10 q16 q1) q580 :) :); have q588 := (fun
                      (q585 : ¬Tropic.Good q13 false false q27) => have q586 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q29) (Tropic.Op.maxComp q13 x q20 q585) :); (Tropic.Step.cmp_link _ _ _ _ q577
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) q586 :) :); have q589 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q588) :); have q590 := (Tropic.X.D.negate _ _ _ _ _
                      (Tropic.X.D.good _ _ q21 _ _ _ q174 q589) q175 :); have q594 := (fun (q578 : ¬Tropic.Cmp q13 q31 q21 x) => have q584 := (Tropic.X.D.small q13 true q21 true x q102 (Tropic.X.NF.atom q13 x) q578 :);
                      have q591 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q584 q348) q590 q352 :); have q592 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.X.D.doneNeg _ _ _ _ _ q591 q145 q354)
                      (Tropic.Op.minY q13 (|x|) q3) :); (Tropic.Step.prod_nz _ _ _ _ rfl q582 q569 (Tropic.Step.sign_zero q13 q26 q583 q592) :) :); have q595 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q594) q582 :);
                      have q596 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) h q595 q34 :); have q597 := (Tropic.Mag.plus _ _ _ _ q596 _
                      (@Tropic.Mag.plus q13 q30 q33 _ q111 _ (Tropic.Mag.marked _ _ _ _ _ q113 q112)) :); have q598 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q30 q33 _ (@Tropic.Mag.ofUnit q13 q30 q33 _
                      (@Tropic.Mag.ofMul q13 q30 q14 _ (Tropic.spot_intro q13 q30 2 q14 27 rfl rfl) q15 _ (Tropic.spot_intro q13 q30 1 q15 27 rfl rfl) q3 _ (Tropic.spot_intro q13 q30 14 q3 27 rfl rfl) (@Eq.refl
                      (NSA.Obj.El q2) q3) q106)) _ q35) _ q597 :); have q599 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q30 q33 _ (@Tropic.Mag.ofMul q13 q30 q21 _ (Tropic.spot_intro q13 q30 8 q21 27 rfl rfl) q3 _
                      (Tropic.spot_intro q13 q30 14 q3 27 rfl rfl) q29 _ (@Tropic.spot_intro q13 q30 19 q29 27 (@Eq.refl (NSA.Obj.El q2) q29) rfl) (@Eq.refl (NSA.Obj.El q2) q29) (@Tropic.Step.cmp_link q13 q31 q10 q29 q577
                      (Tropic.Step.cmp_z q13 p q10 q16 q1)))) _ (@Tropic.Mag.plus q13 q30 q33 _ (@Tropic.Mag.weak q13 q30 q33 q31 q21 _ (Tropic.spot_intro q13 q30 8 q21 27 rfl rfl) x _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl)
                      (Classical.byContradiction q594) q582 q42) _ (@Tropic.Mag.weak q13 q30 q33 q31 q10 _ (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q29 _ (@Tropic.spot_intro q13 q30 19 q29 27 (@Eq.refl (NSA.Obj.El q2) q29) rfl) q577
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) q42)) :); have q600 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q30 q33 _ q117 _ (Tropic.Mag.plus _ _ _ _ q39 _ q44)) _ q599 :); have q601 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q598 _ q600) (@Tropic.checked q13 q30 _ 27 rfl (@Eq.refl Bool true)) :);
                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q601) :) :); have q611 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q576 q434) (Tropic.X.D.small _ false _ false _ _ q438 q603) q610 :);
                      have q626 := (Tropic.X.D.good _ false q10 true _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q145 q88 q625) (@Tropic.Step.prod_right q13 q21 q23 _ q201 (Classical.byContradiction q535)) :); have q668 := (fun
                      (q650 : Tropic.Cmp q13 q31 q10 (Tropic.Op.mul q13 q27 q27)) => have q654 := (fun (q652 : Tropic.Good q13 false false q27) => Tropic.Step.cmp_link _ _ _ _ q650 (Tropic.Step.cmp_z q13 p q10 q16 q1)
                      (@Tropic.Step.prod_left q13 q27 q27 _ rfl q652) :); have q656 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q13 _ q27 _ q21 _ q145 (@Tropic.Step.of_zero q13 q21 _ (@Tropic.Op.maxComp q13 x q20 q654))) q148 :);
                      have q660 := (fun (q651 : ¬Tropic.Cmp q13 q31 q27 x) => have q655 := (Tropic.X.D.small q13 true q27 false x q102 (Tropic.X.NF.atom q13 x) q651 :); have q657 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.scale _ _ _ _ _ _ _ _ q655 q509) q656 q513 :); have q658 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.X.D.doneNeg _ _ _ _ _ q657 q174 q507) q98 :); (Tropic.Step.prod_nz _ _ _ _ rfl q654 q106
                      (Tropic.Step.sign_zero _ _ q517 q658) :) :); have q661 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q660) q654 :); have q662 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) h q661 q34 :); have q663 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q662 2) _ (@Tropic.Mag.plus q13 q30 q33 _ q111 _ (Tropic.Mag.marked _ _ _ _ _ q113 q112)) :);
                      have q664 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.ofUnit q13 q30 q33 _ (@Tropic.Mag.ofMul q13 q30 q27 _ (Tropic.spot_intro q13 q30 17 q27 27 rfl rfl) q27 _ (Tropic.spot_intro q13 q30 17 q27 27 rfl rfl) _ _
                      (@Tropic.spot_intro q13 q30 20 _ 27 rfl rfl) rfl (@Tropic.Step.cmp_link q13 q31 q10 _ q650 (Tropic.Step.cmp_z q13 p q10 q16 q1)))) :); have q665 := (Tropic.Mag.plus _ _ _ _ q664 _ (@Tropic.Mag.plus q13 q30 q33 _
                      (@Tropic.Mag.times q13 q30 q33 _ (@Tropic.Mag.weak q13 q30 q33 q31 q27 _ (Tropic.spot_intro q13 q30 17 q27 27 rfl rfl) x _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) (Classical.byContradiction q660) q654 q42) 2) _
                      (@Tropic.Mag.weak q13 q30 q33 q31 q10 _ (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) _ _ (@Tropic.spot_intro q13 q30 20 _ 27 rfl rfl) q650 (Tropic.Step.cmp_z q13 p q10 q16 q1) q42)) :);
                      have q666 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q663 _ q665)
                      (@Tropic.checked q13 q30 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q666) :) :); have q669 := (Tropic.X.D.small _ false _ true _ _
                      (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q174 q174 q649) q668 :); have q719 := (fun (q51 : ¬Tropic.Cmp q13 q31 q10 q22) => have q698 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                      (Tropic.X.D.small _ false _ false _ _ q690 q51) q697 :); have q705 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q669 q679) q698 q704 :); have q711 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.negate _ _ _ _ _ q626 q631) q705 q710 :); have q717 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q537 q611 q616) q711 q716 :); (Tropic.Step.cmp_z q13 p q10 q16 q1
                      (Tropic.X.D.donePos _ _ _ _ q717 q302) :) :); have q722 := (fun (q50 : Tropic.Good q13 false false q21) => have q720 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q22) q50 :);
                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q719) (Tropic.Step.cmp_z q13 p q10 q16 q1) q720 :) :); have q727 := (fun (q724 : ¬Tropic.Good q13 false false q27) => have q725 := (Tropic.Step.prod_left _ _ _ _
                      (@Eq.refl (NSA.Obj.El q2) q22) (Tropic.Op.maxComp q13 x q20 q724) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q719) (Tropic.Step.cmp_z q13 p q10 q16 q1) q725 :) :);
                      have q728 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q727) :); have q729 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q174 q728) q175 :); have q733 := (fun
                      (q49 : ¬Tropic.Cmp q13 q31 q21 x) => have q723 := (Tropic.X.D.small q13 true q21 true x q102 (Tropic.X.NF.atom q13 x) q49 :); have q730 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.scale _ _ _ _ _ _ _ _ q723 q348) q729 q352 :); have q731 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.X.D.doneNeg _ _ _ _ _ q730 q145 q354) q98 :); (Tropic.Step.prod_nz _ _ _ _ rfl q722 q106
                      (Tropic.Step.sign_zero _ _ q345 q731) :) :); have q734 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q733) q722 :); have q735 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) h q734 q34 :); have q736 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q735 2) _ (@Tropic.Mag.plus q13 q30 q33 _ q111 _ (Tropic.Mag.marked _ _ _ _ _ q113 q112)) :);
                      have q737 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.ofUnit q13 q30 q33 _ (@Tropic.Mag.ofMul q13 q30 q21 _ (Tropic.spot_intro q13 q30 8 q21 27 rfl rfl) q21 _ (Tropic.spot_intro q13 q30 8 q21 27 rfl rfl) q22 _
                      (@Tropic.spot_intro q13 q30 9 q22 27 (@Eq.refl (NSA.Obj.El q2) q22) rfl) (@Eq.refl (NSA.Obj.El q2) q22) (@Tropic.Step.cmp_link q13 q31 q10 q22 (Classical.byContradiction q719)
                      (Tropic.Step.cmp_z q13 p q10 q16 q1)))) :); have q738 := (Tropic.Mag.plus _ _ _ _ q737 _ (@Tropic.Mag.plus q13 q30 q33 _ (@Tropic.Mag.times q13 q30 q33 _ (@Tropic.Mag.weak q13 q30 q33 q31 q21 _
                      (Tropic.spot_intro q13 q30 8 q21 27 rfl rfl) x _ (Tropic.spot_intro q13 q30 5 x 27 rfl rfl) (Classical.byContradiction q733) q722 q42) 2) _ (@Tropic.Mag.weak q13 q30 q33 q31 q10 _
                      (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q22 _ (@Tropic.spot_intro q13 q30 9 q22 27 (@Eq.refl (NSA.Obj.El q2) q22) rfl) (Classical.byContradiction q719) (Tropic.Step.cmp_z q13 p q10 q16 q1) q42)) :);
                      have q739 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q30 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q30 4 q10 27 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q736 _ q738)
                      (@Tropic.checked q13 q30 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q739) :)
                    exact Classical.byContradiction q741)
                 | (set_option backward.isDefEq.respectTransparency false in
                    let q2 := fixed ℝ
                    let q3 := clip * K
                    let q4 := min |x| q3
                    let q5 := q4 ^ 2
                    let q6 := -1 * q5
                    have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q8 := 2 * q3
                    let q9 := q8 * x
                    let q10 := q6 + q9
                    have q11 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 507000000 rfl
                    have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q13 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
                    let q14 := Q 504000000
                    let q15 := Q 507000000
                    let q16 := Tropic.Step.one q13
                    have q17 := @Iff.mp _ (¬Tropic.Cmp q13 q14 q15 q16) (@Iff.refl _) (Q_gap q11)
                    have q18 := Tropic.Step.cmp_link q13 p q15 q16 m (Tropic.Step.cmp_z _ _ _ _ q17)
                    let q19 := Q 503600000
                    let q20 := Tropic.Op.mul q13 x x
                    let q21 := Tropic.Op.sub q13 |x| q4
                    let q22 := Tropic.Op.mul q13 q4 q21
                    let q23 := Tropic.Op.neg q13 x
                    let q24 := Tropic.Op.sub q13 |x| q23
                    let q25 := Tropic.Op.sub q13 q3 q4
                    let q26 := Tropic.Op.mul q13 q24 q25
                    let q27 := Tropic.Op.sub q13 |x| x
                    let q28 := Tropic.Op.mul q13 q27 q25
                    let q29 := Tropic.Op.mul q13 x q25
                    let q30 := Tropic.Op.mul q13 x q24
                    let q31 : (Tropic.Basis q13) := { base := 27, env := Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q16) fun h => q15) (Tropic.fork q13 2 (fun h => q14) (Tropic.fork q13 3 (fun h =>
                                                        Tropic.Step.cost q13 q14) fun h => q10))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => x) fun h => q19) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13 q19) (Tropic.fork q13 8
                                                        (fun h => q20) fun h => q4)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => q5) fun h => q21) (Tropic.fork q13 12 (fun h => q22) (Tropic.fork q13 13 (fun h =>
                      q3) fun h => q24))) (Tropic.fork q13 17 (Tropic.fork q13 15 (fun h => q25) (Tropic.fork q13 16 (fun h => q26) fun h => q27)) (Tropic.fork q13 18 (fun h => q28) (Tropic.fork q13 19 (fun h => q29) fun h => q30)))) }
                    let q32 := Tropic.Step.two q13
                    have q33 := @Iff.mp _ (¬Tropic.Cmp q13 q32 q15 q16) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                    let q34 := Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q32 q19) q14) p
                    have q35 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q13 q34)
                    have q36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 1 q15 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) m (Tropic.Step.cmp_z _ _ _ _ q17) q35
                    have q37 := Tropic.checked q13 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) 27 rfl rfl
                    have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 1 q15 27 rfl rfl) q33 q18 _ q36 q37
                    have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl)
                    have q40 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q31 3 _ 27 rfl rfl) (@Tropic.Mag.rightMark q13 q34 _ q14 (@Tropic.Mag.leftMark q13 q34 _ p (Tropic.Mag.rootMark q13 q34)))
                    have q41 := @Nat.le_of_ble_eq_true (Nat.succ 503600000) 504000000 rfl
                    have q42 := @Iff.mp _ (¬Tropic.Cmp q13 q19 q14 q16) (@Iff.refl _) (Q_gap q41)
                    have q43 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q13 q34 _ q14 (@Tropic.Mag.leftMark q13 q34 _ p (Tropic.Mag.rootMark q13 q34)))
                    have q44 := Tropic.spot_intro q13 q31 3 (Tropic.Step.cost q13 q14) 27 rfl rfl
                    have q45 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q13 q31 2 q14 27 rfl rfl) _ _ q44 (Tropic.Step.cost_lb q13 q14) (Tropic.Step.cmp_z _ _ _ _ q42) q43
                    have q46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q39) _ (Tropic.Mag.plus _ _ _ _ q40 _ q45)
                    have q47 := Tropic.checked q13 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))) 27 rfl rfl
                    have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 2 q14 27 rfl rfl) q42 q18 _ q46 q47
                    have q49 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q48) (@Tropic.Mag.forceOut q13 q31 q34 q14 q16 _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) q15 _
                      (Tropic.spot_intro q13 q31 1 q15 27 rfl rfl) q17 q18 _ q36 q37)
                    have q52 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    have q53 := @Cash.Proof.preB _ (Tropic.X.NF.setup q13) q4 _ _ _ 1 1 q52
                    have q54 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q53 rfl
                    let q55 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    have q56 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q55
                    have q57 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) (|x|) _ _ _ 1 q56
                    have q58 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 (@Eq.refl Bool true)
                    let q59 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q4 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    let q60 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q59
                    let q61 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (|x|) (nat_lit 1) q55
                    let q62 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q61
                    have q63 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60 q62
                    have q64 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q54 q58 q63
                    have q65 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q66 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (|x|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    have q67 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q66)
                    let q68 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q55
                    let q69 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q55
                    have q70 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q66) q69 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                      (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q66) q65 q67
                    have q71 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 (|x|) q4) (Tropic.X.NF.atom q13 (|x|)) (Tropic.X.NF.atom q13 q4) q70
                    have q72 := Tropic.X.NF.mul _ q4 _ q22 _ _ _ (@Eq.refl (NSA.Obj.El q2) q22) (Tropic.X.NF.atom q13 q4) q71 q64
                    let q76 := Tropic.Step.zero q13
                    have q78 := fun (q75 : ¬Tropic.Good q13 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q13 true true q14) (Tropic.Op.ltNot q13 q76 q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q75)
                    have q81 := fun (q79 : ¬Tropic.Good q13 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q13 true true q15) (Tropic.Op.ltNot q13 q76 q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q79)
                    have q82 := Tropic.Step.prod_sign q13 q14 q15 q3 rfl false false (Classical.byContradiction q78) (Classical.byContradiction q81)
                    let q85 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    let q86 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q85
                    have q90 := Tropic.Step.prod_nz q13 q14 q15 q3 rfl (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Step.cmp_z _ _ _ _ q17)
                    have q95 := Tropic.Mag.strong _ _ q34 _ _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 6 q19 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q18
                    have q96 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 q34 _ q14 (@Tropic.Mag.leftMark q13 q34 _ p (Tropic.Mag.rootMark q13 q34)))
                    have q97 := Tropic.spot_intro q13 q31 7 (Tropic.Step.cost q13 q19) 27 rfl rfl
                    have q100 := fun (q98 : Tropic.Good q13 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q13 true true q19) (Tropic.Op.ltNot q13 q76 q19) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q13 q19 true q98)
                    have q101 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q13 q31 6 q19 27 rfl rfl) _ _ q97 (Tropic.Step.cost_lb q13 q19) q100 q43
                    have q102 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q97 q96) _ q101
                    have q114 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                    let q115 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q59
                    have q116 := @Tropic.X.NF.mul.{0} q13 q4 q4 q5 q69 q69 q115 (Tropic.Op.powTwo q13 q4) (Tropic.X.NF.atom q13 q4) (Tropic.X.NF.atom q13 q4) q114
                    have q126 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q127 := Tropic.X.NF.sub _ q76 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) _ _ (Tropic.Op.negRow q13 x) rfl (Tropic.X.NF.atom q13 x) q126
                    have q128 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q129 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q128 q67
                    have q130 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 (|x|) q23) (Tropic.X.NF.atom q13 (|x|)) q127 q129
                    have q131 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q132 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    have q133 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q128 q131 q132
                    have q139 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q140 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q66) q69 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                      (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q66) q139 q67
                    have q141 := Tropic.X.D.good _ true x false _ _ q71 (Tropic.Op.minX q13 (|x|) q3)
                    have q142 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q143 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q85
                    have q144 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q143
                    have q145 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q142 q144
                    have q158 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q126 q67
                    have q159 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 (|x|) x) (Tropic.X.NF.atom q13 (|x|)) (Tropic.X.NF.atom q13 x) q158
                    have q160 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q126 q131 q132
                    let q162 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q66
                    have q163 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q162
                    have q164 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q126 q163
                    let q166 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    have q167 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q166
                    have q168 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q14 _ _ _ 1 q167
                    have q169 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q168 rfl
                    let q170 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q14 (nat_lit 1) q166
                    let q171 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q170
                    have q172 := Tropic.X.NF.mul q13 q14 q15 q3 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q166) q171 (@Eq.refl (NSA.Obj.El q2) q3) (Tropic.X.NF.atom q13 q14) (Tropic.X.NF.atom q13 q15) q169
                    have q174 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q171
                    have q175 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q65 q174
                    have q176 := Tropic.X.NF.sub q13 q3 q4 q25 q171 q69 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q171 q68) (Tropic.Op.subRow q13 q3 q4) q172 (Tropic.X.NF.atom q13 q4) q175
                    have q177 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q170 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q178 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q177 q65 q132
                    have q180 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q69
                    have q181 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q177 q180
                    have q183 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q162 q69
                    have q184 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q139 q142 q132
                    have q186 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q13 q24 q21)
                    have q188 := Tropic.Step.prod_sign _ _ _ _ q186 false false (Tropic.Op.maxY q13 x q23) (Tropic.Op.minX q13 (|x|) q3)
                    have q197 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61
                    have q198 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q197 (@Eq.refl Bool true)
                    have q199 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q59
                    have q200 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q199 rfl
                    let q201 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q61
                    have q202 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q59)
                    have q203 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q198 q200 q202
                    have q205 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q59 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q206 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201 q60
                    have q207 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q59) q115 q60 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q201 q60) q205 q206
                    have q208 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q170
                    have q209 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) x _ _ _ 1 q208
                    have q210 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q209 rfl
                    have q211 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) (|x|) _ _ _ 1 q208
                    have q212 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 rfl
                    let q213 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) x (nat_lit 1) q170
                    let q214 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q213
                    let q215 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (|x|) (nat_lit 1) q170
                    let q216 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q215
                    have q217 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q214 q216
                    have q218 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q210 q212 q217
                    have q220 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q215
                    have q221 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q220 (@Eq.refl Bool true)
                    have q222 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q213
                    have q223 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q222 (@Eq.refl Bool true)
                    let q224 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q213
                    have q225 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q215) q224
                    have q226 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q221 q223 q225
                    have q227 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q55
                    have q228 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) x (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q55 q55 1 q227
                    have q229 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q228 (@Eq.refl Bool true)
                    let q230 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) x (nat_lit 1) q55
                    let q231 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q230
                    have q232 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q214 q231
                    have q233 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q210 q229 q232
                    have q234 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) (|x|) _ _ _ 1 q227
                    have q235 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q234 (@Eq.refl Bool true)
                    let q236 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q61
                    have q237 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q216 q236
                    have q238 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q212 q235 q237
                    let q239 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q216 q236
                    have q240 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q214 q231) q239
                    have q241 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q233 q238 q240
                    have q244 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q209 rfl
                    have q245 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q228 rfl
                    let q246 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q213
                    let q247 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q230
                    have q248 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q246 q247
                    have q249 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q244 q245 q248
                    have q250 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q246 q247) q239
                    have q251 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q249 q238 q250
                    have q252 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q26) q130 q176 q251
                    have q253 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q254 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q230 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q255 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q214 q231 q246 q247 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (@Cash.Proof.z
                      (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q253 q254 q132
                    have q256 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q215 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q257 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                    let q258 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q215
                    let q259 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q61
                    have q260 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q258 q259
                    have q261 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q256 q257 q260
                    have q262 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q258 q259)
                    have q263 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q261 q255 q262
                    have q265 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q259 q224
                    have q266 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q215 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q267 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q259
                    have q268 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q258 q259 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q215) (@Cash.Proof.z (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13)) q259 q266 q267
                    have q269 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q268 q265
                    have q271 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                    have q272 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60
                    have q273 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201 q60 q259 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q60 q271 q272
                    have q274 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60 q224
                    have q275 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q259 q224 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201 q60) q60 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q60 q224) q273 q274
                    have q277 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q278 := Tropic.X.NF.sub _ q76 _ (-1) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) _ _ (Tropic.Op.negRow q13 q16) rfl (Tropic.X.NF.one q13) q277
                    have q279 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q199 rfl
                    have q280 := Tropic.X.NF.mul q13 (-1) q5 q6 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))) q115 q60 rfl q278 q116 q279
                    have q281 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q170
                    have q282 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) x _ _ _ 1 q281
                    have q283 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q282 rfl
                    have q284 := Tropic.Op.scaleMul q13 2 q3 q8 1 2 rfl (Tropic.Op.castRow q13 2)
                    have q285 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q208 rfl
                    let q286 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q170
                    have q287 := Tropic.X.NF.scale q13 q3 q8 q171 q286 0 2 1 0 rfl q284 q172 q285
                    have q288 := Tropic.X.NF.mul q13 q8 x q9 q286 q86 q224 (@Eq.refl (NSA.Obj.El q2) q9) q287 (Tropic.X.NF.atom q13 x) q283
                    have q289 := Tropic.X.NF.add q13 q6 q9 q10 q60 q224 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60 q224) rfl q280 q288 q274
                    have q310 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q65 q131 q132
                    let q313 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q170
                    have q314 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q313 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q69 q162)
                    have q317 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q128 q67
                    have q319 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q69
                    have q320 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q131 q319
                    have q321 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q313 q69
                    have q322 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q313 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q69 q162) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨1, 0, 0⟩) q66) q69 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q313 q69) q320 q321
                    have q323 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q170 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q324 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q323 q139 q132
                    have q332 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q85
                    have q333 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q332 rfl
                    have q335 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q85 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q336 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q143 q162
                    have q337 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q335 q336
                    have q339 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q126 q142 q132
                    have q341 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q13 q24 q3)
                    have q342 := Tropic.Step.prod_sign _ _ _ _ q341 false false (Tropic.Op.maxY q13 x q23) q82
                    have q353 := Tropic.X.D.good _ true q4 false _ _ q71 (Tropic.Op.minX q13 (|x|) q3)
                    have q354 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q68
                    have q355 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q66) q162 (@Cash.Proof.z (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13)) q68 q142 q354
                    have q356 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 q68
                    have q357 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 q162 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨1, 0, 0⟩) q66)) q68 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 q68) q355 q356
                    have q358 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q68
                    have q359 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 q68 q143 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q68 q126 q358
                    have q366 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q143 q68
                    have q367 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q143 q162 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨1, 0, 0⟩) q66)) q68 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q143 q68) q355 q366
                    have q368 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q128 q358
                    have q384 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) q199 rfl
                    have q398 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q128 q163
                    have q403 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q13 q27 q21)
                    have q405 := Tropic.Step.prod_sign _ _ _ _ q403 false false (Tropic.Op.maxX q13 x q23) (Tropic.Op.minX q13 (|x|) q3)
                    have q408 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q197 rfl
                    have q409 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q199 rfl
                    have q410 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q259 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q59)
                    have q411 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q408 q409 q410
                    have q413 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q59 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q414 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q259 q60
                    have q415 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q259 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q59) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨0, 3, 0⟩) q59) q60 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q259 q60) q413 q414
                    have q418 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q419 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q420 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q216 q236 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q215) q62 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                      (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q418 q419 q132
                    have q421 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q420 q255 q132
                    have q422 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q246 q216
                    have q423 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q66) q171 q246 q216 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q216 q246) q244 q212 q422
                    have q424 := Tropic.X.NF.mul _ _ _ _ _ _ _ q341 q130 q172 q423
                    have q426 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q220 rfl
                    have q427 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q222 rfl
                    have q428 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q258 q224
                    have q429 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q216 q246 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))) q258 q224
                      (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q258 q224) q426 q427 q428
                    have q432 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q433 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q230 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q434 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q246 q247 q214 q231 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (@Cash.Proof.z
                      (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q432 q433 q132
                    have q435 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q239 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q246 q247) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf
                      (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q215) q62) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q214 q231) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q420 q434 q132
                    have q437 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q215 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q438 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q216 q62
                    have q439 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q215) q62 q258 q216 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q216 q62) q437 q438
                    have q440 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q213 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q441 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q246 q231
                    have q442 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q214 q231 q224 q246 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q246 q231) q440 q441
                    have q443 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q216 q62) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q246 q231)
                    have q444 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q439 q442 q443
                    have q445 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q213 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q446 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q224
                    have q447 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q246 q247 q246 q231 q224 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q224 q445 q433 q446
                    have q448 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201 q224
                    have q449 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q450 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q451 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201
                    have q452 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q215) q62 q216 q62 (@Cash.Proof.z (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13)) q201 q201 q449 q450 q451
                    have q453 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q452 q447 q448
                    have q455 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q456 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q259 q60 q201 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q60 q455 q272
                    have q457 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201 q224 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q259 q60) q60 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q60 q224) q456 q274
                    have q483 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q126 q67
                    have q493 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q128 q142 q132
                    have q495 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q332 rfl
                    have q497 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q85 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q498 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 q162
                    have q499 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q497 q498
                    have q502 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q13 q27 q3)
                    have q503 := Tropic.Step.prod_sign _ _ _ _ q502 false false (Tropic.Op.maxX q13 x q23) q82
                    have q513 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q313
                    have q514 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q313 q69 q68 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q313 q65 q513
                    have q523 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q197 rfl
                    have q524 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) q199 rfl
                    have q525 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨4, 0, 0⟩) q61) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 4, 0⟩) q59)
                    have q526 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q523 q524 q525
                    have q528 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                    have q529 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q57 rfl
                    have q530 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q115 q236
                    have q531 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q66) q68 q115 q236 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q236 q115) q528 q529 q530
                    have q532 := @Cash.Proof.preB _ (Tropic.X.NF.setup q13) (|x|) _ _ _ 1 1 q52
                    have q533 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q532 rfl
                    let q534 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (|x|) (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    let q535 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q534
                    have q536 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q236 q535
                    have q537 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q66) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨1, 0, 0⟩) q66) q236 q535 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q236 q535) q235 q533 q536
                    have q538 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q115 q535
                    have q539 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q259 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q115 q535)
                    have q540 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q257 q538 q539
                    have q541 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q531 q537 q540
                    have q543 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨3, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 6, 0⟩) q197 rfl
                    have q544 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q199 rfl
                    have q545 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q534
                    have q546 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q545 rfl
                    let q547 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨3, 0, 0⟩) q59
                    let q548 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨3, 0, 0⟩) q534
                    have q549 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q547 q548
                    have q550 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q544 q546 q549
                    let q551 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 6, 0⟩) q61
                    let q552 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q547 q548
                    have q553 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q551 q552
                    have q554 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q543 q550 q553
                    have q565 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q332 rfl
                    have q566 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q66
                    have q567 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q566 rfl
                    have q568 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q85) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q66)
                    have q569 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q565 q567 q568
                    have q571 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q85 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                    have q572 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q66 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                    have q573 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86
                    have q574 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q571 q572 q573
                    have q575 := Tropic.X.D.good _ true x false _ _ q130 (Tropic.Op.maxY q13 x q23)
                    have q576 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q332 rfl
                    have q577 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q566 rfl
                    have q578 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q85) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q66)
                    have q579 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q576 q577 q578
                    have q634 := Tropic.X.D.good _ true q4 false _ _ q130 (Tropic.Op.maxY q13 x q23)
                    have q636 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 q69
                    have q637 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q320 q636
                    have q638 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q126 q180
                    have q641 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q13 q27 q4)
                    have q673 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q230
                    have q674 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q673 (@Eq.refl Bool true)
                    let q675 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q230
                    have q676 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q224 q675
                    have q677 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q427 q674 q676
                    let q678 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q224 q675
                    have q679 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q551 q552) q678
                    have q681 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q61 (⟨4, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 2, 0⟩) rfl
                    have q682 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q59 (⟨0, 4, 0⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q683 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60 q548
                    have q684 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q682 q683
                    let q685 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60 q548
                    have q686 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q259 q685
                    have q687 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q681 q684 q686
                    have q688 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q259 q685) q678
                    have q689 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q687 q688
                    have q690 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) x _ _ _ 1 q566
                    have q691 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q690 rfl
                    let q692 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) x (nat_lit 1) q66
                    let q693 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q692
                    have q694 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q247 q693
                    have q695 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q245 q691 q694
                    have q696 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q693 q247) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q236 q535)
                    have q697 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q695 q537 q696
                    have q699 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q197 rfl
                    have q700 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q545 rfl
                    have q701 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q534)
                    have q702 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q236 q535 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))) q201
                      (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q534) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨0, 2, 0⟩) q534)) q699 q700 q701
                    have q703 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q692
                    have q704 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q703 rfl
                    have q705 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q673 rfl
                    let q706 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q230
                    have q707 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q692) q706
                    have q708 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q704 q705 q707
                    let q709 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q692) q706
                    have q710 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q534)) q709
                    have q711 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q702 q708 q710
                    have q712 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q66
                    have q713 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) x _ _ _ 1 q712
                    have q714 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q713 rfl
                    have q715 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q693 q535
                    have q716 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q66) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨1, 0, 0⟩) q66) q693 q535 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q535 q693) q714 q533 q715
                    have q717 := @Cash.Proof.preB _ (Tropic.X.NF.setup q13) x _ _ _ 1 1 q52
                    have q718 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q717 rfl
                    have q719 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q690 rfl
                    let q720 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q13) x (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q13))
                    let q721 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q720
                    have q722 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q721 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q692)
                    have q723 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q718 q719 q722
                    have q724 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q721 q535
                    have q725 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q692 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q726 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q721 q535)
                    have q727 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q724 q725 q726
                    have q728 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q723 q716 q727
                    let q730 := Tropic.Op.mul q13 q27 q24
                    have q736 := fun (q731 : ¬Tropic.Good q13 false false q730) => have q734 := (fun (q732 : Tropic.Good q13 false false q27) => have q733 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q730) q732 :);
                      (q731 q733 :) :); have q735 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q730) (Tropic.Op.maxComp q13 x q23 q734) :); (q731 q735 :)
                    have q740 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q720 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q741 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q534 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q742 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q740 q741 q132
                    have q743 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q534 (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) rfl
                    have q744 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 3, 0⟩) q534)
                    let q745 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 3, 0⟩) q534)
                    have q746 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q201 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q534) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨0, 1, 0⟩) q534) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 3, 0⟩) q534) q745 q743 q744
                    let q747 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q720
                    have q748 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q747 q745
                    have q749 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q746 q748
                    have q750 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q747 q745) q709
                    have q751 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q749 q750
                    have q786 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q717 rfl
                    have q787 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q747 q693
                    have q788 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q66) q86 q747 q693 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q747 q693) q786 q691 q787
                    have q789 := Tropic.X.NF.mul _ x _ q30 _ _ _ (@Eq.refl (NSA.Obj.El q2) q30) (Tropic.X.NF.atom q13 x) q130 q788
                    have q790 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q720
                    have q791 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q790 rfl
                    have q792 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q703 rfl
                    have q793 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q720) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q692)
                    have q794 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q791 q792 q793
                    have q796 := Tropic.X.NF.mul _ x x q20 _ _ _ rfl (Tropic.X.NF.atom q13 x) (Tropic.X.NF.atom q13 x) q786
                    have q797 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) q790 rfl
                    have q799 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q720 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q800 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q721 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q692)
                    have q801 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q799 q800
                    have q802 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q720 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q803 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q745
                    have q804 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q747 q745 q721 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q745 q802 q803
                    have q805 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q745 q706
                    have q806 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q692 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q807 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q706
                    have q808 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q692) q706 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13)
                      (⟨2, 0, 0⟩) q692) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q706 q806 q807
                    have q809 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q804 q808 q805
                    have q811 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q534 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                    have q812 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q60
                    have q813 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q811 q812
                    have q814 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q455 q813 q272
                    have q815 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q230 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q816 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q224 q675 q706 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q13)) q224 q815 q446
                    have q817 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q259 q685) q678 q745 q706 q60 q224 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q60 q224) q814 q816 q274
                    have q830 := fun (q1 : ¬Grow p q10 1) => have q511 := (fun (q83 : Tropic.Promo q13 true q3 q4) => have q91 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q83) q90 :);
                      have q106 := (Tropic.Step.prod_nz q13 q4 q4 q5 (Tropic.Op.powTwo q13 q4) q91 q91 :); have q107 := (Tropic.Mag.ofMul q13 q31 q4 (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro q13 q31 9 q4 27 rfl rfl) q4
                      (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro q13 q31 9 q4 27 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q13 q31 10 q5 27 rfl rfl) (Tropic.Op.powTwo q13 q4) q106 :);
                      have q108 := (Tropic.Mag.ofUnit q13 q31 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) q107 :);
                      have q137 := (fun (q135 : ¬Tropic.Good q13 true false q4) => Tropic.Step.promo_sign _ _ _ _ q83 (Tropic.Step.sign_cover _ _ q135) :); have q138 := (Tropic.X.D.good q13 true x false q4 q69 (Tropic.X.NF.atom q13 q4)
                      (Classical.byContradiction q137) :); have q350 := (fun (q89 : Tropic.Promo q13 true q4 x) => have q92 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q89) q91 :);
                      have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) h q92 q35 :); have q94 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q31 q34 _
                      (@Tropic.Mag.ofMul q13 q31 q14 _ (Tropic.spot_intro q13 q31 2 q14 27 rfl rfl) q15 _ (Tropic.spot_intro q13 q31 1 q15 27 rfl rfl) q3 _ (@Tropic.spot_intro q13 q31 13 q3 27 rfl rfl) rfl
                      (@Tropic.Step.prod_nz q13 q14 q15 q3 rfl (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Step.cmp_z _ _ _ _ q17)))) _ (Tropic.Mag.plus _ _ _ _ q36 _ q93) :); have q103 := (Tropic.Mag.plus _ _ _ _ q94 _
                      (Tropic.Mag.plus _ _ _ _ q95 _ q102) :); have q109 := (Tropic.Mag.plus _ _ _ _ q108 _ (@Tropic.Mag.plus q13 q31 q34 _ (@Tropic.Mag.times q13 q31 q34 _ q93 2) _ q95) :); have q113 := (fun
                      (q105 : Tropic.Cmp q13 q32 q10 q5) => have q110 := (Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.plus q13 q31 q34 _ (@Tropic.Mag.times q13 q31 q34 _ (@Tropic.Mag.weak q13 q31 q34 q32 q4 _
                      (Tropic.spot_intro q13 q31 9 q4 27 rfl rfl) x _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q89) q91 q43) 2) _ (@Tropic.Mag.weak q13 q31 q34 q32 q10 _
                      (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q5 _ (Tropic.spot_intro q13 q31 10 q5 27 rfl rfl) q105 (@Tropic.Step.cmp_z q13 p q10 q16 q1) q43)) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q109 _ q110) (@Tropic.checked q13 q31 _ 27 rfl (@Eq.refl Bool true)) :);
                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q111) :) :); have q117 := (Tropic.X.D.small q13 false q10 false q5 q115 q116 q113 :); have q121 := (Tropic.Mag.weak _ _ _ q32 _ _
                      (Tropic.spot_intro q13 q31 9 q4 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q89) q91 q43 :); have q148 := (fun (q125 : ¬Tropic.Cmp q13 q32 x q24) =>
                      have q134 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q130 q125) q133 :); have q146 := (Tropic.X.D.plus _ _ _ _ _ _ q134 (Tropic.X.D.plus _ _ _ _ _ _ q138 q141 q140) q145 :);
                      have q147 := (Tropic.X.D.doneNeg _ _ _ _ _ q146 (Tropic.X.NF.atom q13 x) q126 :); (Tropic.Step.promo_sign _ _ _ _ q89 q147 :) :); have q149 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q148) q92 :);
                      have q156 := (fun (q154 : ¬Tropic.Good q13 false false q27) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q148) q92 (Tropic.Op.maxComp q13 x q23 q154) :); have q157 := (Tropic.Step.of_zero _ _ true
                      (Classical.byContradiction q156) :); have q161 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q159 q157) q160 :); have q196 := (fun (q118 : Tropic.Cmp q13 q32 q10 q22) =>
                      have q119 := (Tropic.Step.cmp_link _ _ _ _ q118 (Tropic.Step.cmp_z q13 p q10 q16 q1) :); have q120 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q31 9 q4 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q31 11 q21 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 12 q22 27 rfl rfl) rfl q119 :); have q122 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q120) _ q121 :);
                      have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 12 q22 27 rfl rfl) q118 (Tropic.Step.cmp_z q13 p q10 q16 q1) q43 :); have q152 := (fun
                      (q150 : Tropic.Good q13 false false q21) => Tropic.Step.cmp_link _ _ _ _ q118 (Tropic.Step.cmp_z q13 p q10 q16 q1) (Tropic.Step.prod_right _ q4 _ q22 rfl q150) :); have q173 := (Tropic.Step.of_zero _ _ true
                      (Tropic.Op.minComp _ _ _ q152) :); have q179 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q176 q173) q178 :); have q182 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.good _ _ q21 false _ q171 q172 q82) q179 q181 :); have q190 := (fun (q124 : ¬Tropic.Cmp q13 q32 q21 x) => have q153 := (Tropic.X.D.small q13 true q21 true x q86 (Tropic.X.NF.atom q13 x) q124 :);
                      have q165 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q153 q128) q161 q164 :); have q185 := (Tropic.X.D.doneNeg q13 true q21 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q69 q162)
                      (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q66)) (Tropic.X.D.plus _ _ _ _ _ _ q165 q182 q183) q71 q184 :);
                      have q187 := (Tropic.Step.prod_sign _ _ _ _ q186 false _ (Tropic.Op.maxY q13 x q23) q185 :); (Tropic.Step.prod_nz _ _ _ _ rfl q149 q152 (Tropic.Step.sign_zero _ _ q188 q187) :) :);
                      have q191 := (Tropic.Mag.weak q13 q31 q34 q32 q21 (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.spot_intro q13 q31 11 q21 27 rfl rfl) x (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro q13 q31 5 x 27 rfl rfl)
                      (Classical.byContradiction q190) q152 q43 :); have q192 := (Tropic.Mag.plus _ _ _ _ q122 _ (Tropic.Mag.plus _ _ _ _ q123 _ q191) :); have q193 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q31 q34 _
                      (@Tropic.Mag.plus q13 q31 q34 _ (@Tropic.Mag.times q13 q31 q34 _ q93 2) _ q95) _ q102) _ q192 :); have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q1 q18 _ q193 (@Tropic.checked q13 q31 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q194) :) :);
                      have q204 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q72 q196) q203 :); have q219 := (Tropic.X.D.good _ false q10 true _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q159 q172 q218)
                      (@Tropic.Step.prod_left q13 q27 q3 _ rfl (Classical.byContradiction q156)) :); have q242 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q28) (Classical.byContradiction q156) :);
                      have q243 := (Tropic.X.D.good _ false q10 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q159 q176 q241) q242 :); have q291 := (fun (q104 : ¬Tropic.Cmp q13 q32 q10 q26) => have q264 := (Tropic.X.D.plus _ _ _ _ _ _ q243
                      (Tropic.X.D.small _ false _ false _ _ q252 q104) q263 :); have q270 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q219 q226) q264 q269 :); have q276 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.plus _ _ _ _ _ _ q117 q204 q207) q270 q275 :); (Tropic.Step.cmp_z q13 p q10 q16 q1 (Tropic.X.D.donePos _ _ _ _ q276 q289) :) :); have q292 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q291)
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) :); have q293 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q31 14 q24 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 15 q25 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q31 16 q26 27 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q26) q292 :); have q294 := (Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.ofUnit _ _ q34 _ q293) :); have q295 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 16 q26 27 rfl rfl) (Classical.byContradiction q291) (Tropic.Step.cmp_z q13 p q10 q16 q1) q43 :); have q300 := (fun
                      (q297 : Tropic.Good q13 false false q25) => have q298 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q26) q297 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q291)
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) q298 :) :); have q303 := (fun (q301 : ¬Tropic.Good q13 true false x) => Tropic.Step.promo_sign _ _ _ _ q89 (Tropic.Step.sign_cover _ _ q301) :);
                      have q304 := (Tropic.Step.prod_sign _ _ q25 q29 rfl _ false (Classical.byContradiction q303) (Tropic.Op.minY q13 (|x|) q3) :); have q308 := (fun (q305 : ¬Tropic.Good q13 false false q21) =>
                      have q306 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q26) (Tropic.Op.minComp _ _ _ q305) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q291)
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) q306 :) :); have q309 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q308) :); have q311 := (Tropic.X.D.negate q13 true q25 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q66)) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q69 q162)
                      (Tropic.X.D.good _ _ q25 _ _ _ q71 q309) q310 :); have q316 := (Tropic.X.D.good _ _ q25 _ _ q86 (Tropic.X.NF.atom q13 x) (Classical.byContradiction q303) :); have q318 := (Tropic.X.D.plus _ _ _ _ _ _ q316
                      (@Tropic.X.D.good q13 _ q25 _ q27 _ q159 (@Tropic.Op.maxX q13 x q23)) q317 :); have q328 := (fun (q296 : ¬Tropic.Cmp q13 q32 q25 q3) => have q312 := (Tropic.X.D.small q13 true q25 true q3 q171 q172 q296 :);
                      have q315 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q312 q177) q311 q314 :); have q325 := (Tropic.X.D.doneNeg q13 true q25 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q313 q69)
                      (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q171 q68) (Tropic.X.D.plus _ _ _ _ _ _ q318 q315 q322) q176 q324 :); have q326 := (Tropic.Step.prod_sign _ _ _ q29 rfl _ _
                      (Classical.byContradiction q303) q325 :); (Tropic.Step.prod_nz _ x _ _ rfl q92 q300 (Tropic.Step.sign_zero _ _ q304 q326) :) :); have q329 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q13 q31 15 q25 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 13 q3 27 rfl rfl) (Classical.byContradiction q328) q300 q43 :); have q334 := (Tropic.X.D.negate _ _ _ _ _
                      (@Tropic.X.D.good q13 _ q24 _ q27 _ q159 q157) q160 :); have q344 := (fun (q330 : ¬Tropic.Cmp q13 q32 q24 x) => have q331 := (Tropic.X.D.small q13 true q24 true x q86 (Tropic.X.NF.atom q13 x) q330 :);
                      have q338 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q331 q333) q334 q337 :); have q340 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.X.D.doneNeg _ _ _ _ _ q338 q130 q339) q82 :);
                      (Tropic.Step.prod_nz _ _ _ _ rfl q149 q90 (Tropic.Step.sign_zero _ _ q342 q340) :) :); have q345 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 14 q24 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) (Classical.byContradiction q344) q149 q43 :); have q346 := (Tropic.Mag.plus _ _ _ _ q295 _ (Tropic.Mag.plus _ _ _ _ q329 _ q345) :); have q347 := (Tropic.Mag.plus _ _ _ _
                      (Tropic.Mag.plus _ _ _ _ q40 _ q294) _ q346 :); have q348 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q1 q18 _
                      (Tropic.Mag.plus _ _ _ _ q103 _ q347) (@Tropic.checked q13 q31 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q348) :) :); have q351 := (Tropic.X.D.lack q13 q4 true x q86
                      (Tropic.X.NF.atom q13 x) q350 :); have q362 := (fun (q88 : ¬Tropic.Cmp q13 q32 q4 q27) => have q352 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q159 q88) q160 :);
                      have q360 := (Tropic.X.D.plus q13 true q4 q143 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q13) q86 q68) q68 (Tropic.X.D.negate _ _ _ _ _ q351 q128) (Tropic.X.D.plus _ _ _ _ _ _ q352 q353 q357) q359 :);
                      have q361 := (Tropic.X.D.doneNeg _ _ _ _ _ q360 (Tropic.X.NF.atom q13 q4) q65 :); (Tropic.Step.promo_sign _ _ _ _ q83 q361 :) :); have q363 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q362) q91 :);
                      have q364 := (Tropic.Step.of_zero _ q24 true (Tropic.Op.maxComp q13 x q23 q363) :); have q365 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q4 _ _ _ q130 q364) q133 :); have q371 := (fun
                      (q84 : ¬Tropic.Promo q13 false q4 x) => have q87 := (Tropic.X.D.lack q13 q4 false x q86 (Tropic.X.NF.atom q13 x) q84 :); have q369 := (Tropic.X.D.plus q13 true q4 q86 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q13) q143 q68) q68 q87 (Tropic.X.D.plus _ _ _ _ _ _ q365 q353 q367) q368 :); have q370 := (Tropic.X.D.doneNeg _ _ _ _ _ q369 (Tropic.X.NF.atom q13 q4) q65 :);
                      (Tropic.Step.promo_sign _ _ _ _ q83 q370 :) :); have q372 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q371) :); have q373 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) h (Tropic.Step.cmp_link _ q32 _ _ q372 q91) q35 :); have q374 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q31 q34 _ (@Tropic.Mag.ofMul q13 q31 q14 _
                      (Tropic.spot_intro q13 q31 2 q14 27 rfl rfl) q15 _ (Tropic.spot_intro q13 q31 1 q15 27 rfl rfl) q3 _ (@Tropic.spot_intro q13 q31 13 q3 27 rfl rfl) rfl (@Tropic.Step.prod_nz q13 q14 q15 q3 rfl
                      (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Step.cmp_z _ _ _ _ q17)))) _ (Tropic.Mag.plus _ _ _ _ q36 _ q373) :); have q375 := (Tropic.Mag.plus _ _ _ _ q374 _ (Tropic.Mag.plus _ _ _ _ q95 _ q102) :); have q382 := (fun
                      (q377 : Tropic.Cmp q13 q32 q10 q5) => have q378 := (Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.plus q13 q31 q34 _ (@Tropic.Mag.times q13 q31 q34 _ (@Tropic.Mag.weak q13 q31 q34 q32 q4 _
                      (Tropic.spot_intro q13 q31 9 q4 27 rfl rfl) x _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) q372 q91 q43) 2) _ (@Tropic.Mag.weak q13 q31 q34 q32 q10 _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q5 _
                      (Tropic.spot_intro q13 q31 10 q5 27 rfl rfl) q377 (Tropic.Step.cmp_z q13 p q10 q16 q1) q43)) :); have q379 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q31 q34 _ q108 _ (@Tropic.Mag.plus q13 q31 q34 _
                      (@Tropic.Mag.times q13 q31 q34 _ q373 2) _ q95)) _ q378 :); have q380 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q1 q18 _ q379
                      (@Tropic.checked q13 q31 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q380) :) :); have q383 := (Tropic.X.D.small q13 false q10 true q5 q115 q116 q382 :);
                      have q390 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q13 q31 9 q4 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) q372 q91 q43 :); have q407 := (fun (q385 : Tropic.Cmp q13 q32 q10 q22) =>
                      have q388 := (fun (q386 : Tropic.Good q13 false false q21) => Tropic.Step.cmp_link _ _ _ _ q385 (Tropic.Step.cmp_z q13 p q10 q16 q1) (Tropic.Step.prod_right _ q4 _ q22 rfl q386) :);
                      have q391 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q31 q34 _ (@Tropic.Mag.ofMul q13 q31 q4 _ (Tropic.spot_intro q13 q31 9 q4 27 rfl rfl) q21 _ (Tropic.spot_intro q13 q31 11 q21 27 rfl rfl) q22 _
                      (Tropic.spot_intro q13 q31 12 q22 27 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q22) (@Tropic.Step.cmp_link q13 q32 q10 q22 q385 (Tropic.Step.cmp_z q13 p q10 q16 q1)))) _ q390 :); have q396 := (fun
                      (q389 : Tropic.Cmp q13 q32 q21 x) => have q392 := (Tropic.Mag.plus _ _ _ _ q391 _ (@Tropic.Mag.plus q13 q31 q34 _ (@Tropic.Mag.weak q13 q31 q34 q32 q10 _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q22 _
                      (Tropic.spot_intro q13 q31 12 q22 27 rfl rfl) q385 (Tropic.Step.cmp_z q13 p q10 q16 q1) q43) _ (@Tropic.Mag.weak q13 q31 q34 q32 q21 _ (Tropic.spot_intro q13 q31 11 q21 27 rfl rfl) x _
                      (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) q389 q388 q43)) :); have q393 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q31 q34 _ (@Tropic.Mag.plus q13 q31 q34 _
                      (@Tropic.Mag.times q13 q31 q34 _ q373 2) _ q95) _ q102) _ q392 :); have q394 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q1 q18 _ q393 (@Tropic.checked q13 q31 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q394) :) :);
                      have q397 := (Tropic.X.D.small q13 true q21 false x q86 (Tropic.X.NF.atom q13 x) q396 :); have q399 := (Tropic.X.D.plus _ _ _ _ _ _ q397 (@Tropic.X.D.negate q13 _ q21 _ _
                      (@Tropic.X.D.good q13 _ q21 _ q24 _ q130 q364) q133) q398 :); have q400 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q13 _ q21 _ q25 _ q176 (@Tropic.Step.of_zero q13 q25 _
                      (@Tropic.Op.minComp q13 _ q3 q388))) q178 :); have q401 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q21 false _ q171 q172 q82) q400 q181 :); have q402 := (Tropic.X.D.doneNeg _ _ _ _ _
                      (Tropic.X.D.plus _ _ _ _ _ _ q399 q401 q183) q71 q184 :); have q404 := (Tropic.Step.prod_sign _ _ _ _ q403 false _ (Tropic.Op.maxX q13 x q23) q402 :); (Tropic.Step.prod_nz _ _ _ _ rfl q363 q388
                      (Tropic.Step.sign_zero _ _ q405 q404) :) :); have q412 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q72 q407) q411 :); have q416 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.scale _ _ _ _ _ _ _ _ q383 q384) q412 q415 :); have q425 := (Tropic.Step.prod_left _ _ _ _ q341 (Tropic.Op.maxComp q13 x q23 q363) :); have q430 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                      (Tropic.X.D.good _ false q10 false _ _ q424 q425) q429 :); have q431 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q26) (Tropic.Op.maxComp q13 x q23 q363) :); have q436 := (Tropic.X.D.negate _ _ _ _ _
                      (Tropic.X.D.good _ false q10 true _ _ q252 q431) q435 :); have q459 := (fun (q376 : ¬Tropic.Cmp q13 q32 q10 q28) => have q417 := (Tropic.X.D.small _ false _ true _ _
                      (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q159 q176 q241) q376 :); have q454 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q417 q421) (Tropic.X.D.plus _ _ _ _ _ _ q430 q436 q444) q453 :);
                      have q458 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q416 q454 q457) q289 :); (Tropic.Step.cmp_z q13 p q10 q16 q1 q458 :) :); have q460 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q459)
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) :); have q461 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q31 17 q27 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 15 q25 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q31 18 q28 27 rfl rfl) rfl q460 :); have q462 := (Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.ofUnit _ _ q34 _ q461) :); have q467 := (fun (q464 : Tropic.Good q13 false false q25) =>
                      have q465 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q28) q464 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q459) (Tropic.Step.cmp_z q13 p q10 q16 q1) q465 :) :); have q470 := (fun
                      (q468 : Tropic.Cmp q13 q32 x q24) => Tropic.Step.cmp_link _ _ _ _ q468 (Tropic.Step.cmp_link _ q32 _ _ q372 q91) (Tropic.Op.maxComp q13 x q23 q363) :); have q471 := (Tropic.X.D.negate _ _ _ _ _
                      (Tropic.X.D.small _ true _ true _ _ q130 q470) q133 :); have q472 := (Tropic.X.D.plus _ _ _ _ _ _ q471 (Tropic.X.D.plus _ _ _ _ _ _ q138 q141 q140) q145 :); have q473 := (Tropic.X.D.doneNeg _ _ _ _ _ q472
                      (Tropic.X.NF.atom q13 x) q126 :); have q478 := (fun (q475 : ¬Tropic.Good q13 false false q21) => have q476 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q28) (Tropic.Op.minComp _ _ _ q475) :);
                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q459) (Tropic.Step.cmp_z q13 p q10 q16 q1) q476 :) :); have q479 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q478) :);
                      have q480 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q71 q479) q310 :); have q482 := (Tropic.X.D.good _ _ q25 _ _ q86 (Tropic.X.NF.atom q13 x) q473 :); have q484 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.negate _ _ _ _ _ q482 q128) (@Tropic.X.D.good q13 _ q25 _ q24 _ q130 (Tropic.Op.maxY q13 x q23)) q483 :); have q487 := (Tropic.Step.prod_sign _ _ q25 q29 rfl _ false q473 (Tropic.Op.minY q13 (|x|) q3) :);
                      have q489 := (fun (q463 : ¬Tropic.Cmp q13 q32 q25 q3) => have q474 := (Tropic.X.D.small q13 true q25 true q3 q171 q172 q463 :); have q481 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.negate _ _ _ _ _ q474 q177) q480 q314 :); have q485 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q484 q481 q322) q176 q324 :);
                      have q486 := (Tropic.Step.prod_sign _ _ _ q29 rfl _ _ q473 q485 :); (Tropic.Step.prod_nz q13 x q25 q29 (@Eq.refl (NSA.Obj.El q2) q29) (Tropic.Step.cmp_link _ q32 _ _ q372 q91) q467
                      (Tropic.Step.sign_zero _ _ q486 q487) :) :); have q490 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 15 q25 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 13 q3 27 rfl rfl)
                      (Classical.byContradiction q489) q467 q43 :); have q491 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 18 q28 27 rfl rfl) (Classical.byContradiction q459)
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) q43 :); have q496 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q13 _ q27 _ q24 _ q130 q364) q133 :); have q505 := (fun (q492 : ¬Tropic.Cmp q13 q32 q27 x) =>
                      have q494 := (Tropic.X.D.small q13 true q27 false x q86 (Tropic.X.NF.atom q13 x) q492 :); have q500 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q494 q495) q496 q499 :);
                      have q501 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.X.D.doneNeg _ _ _ _ _ q500 q159 q493) q82 :); (Tropic.Step.prod_nz _ _ _ _ rfl q363 q90 (Tropic.Step.sign_zero _ _ q503 q501) :) :);
                      have q506 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 17 q27 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) (Classical.byContradiction q505) q363 q43 :);
                      have q507 := (Tropic.Mag.plus _ _ _ _ q490 _ (Tropic.Mag.plus _ _ _ _ q491 _ q506) :); have q508 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q462) _ q507 :); have q509 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q375 _ q508) (@Tropic.checked q13 q31 _ 27 rfl (@Eq.refl Bool true)) :);
                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q509) :) :); have q512 := (Tropic.X.D.lack q13 q3 true q4 q69 (Tropic.X.NF.atom q13 q4) q511 :); have q519 := (fun (q74 : ¬Tropic.Cmp q13 q32 q3 q25) =>
                      have q515 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q176 q74) q178 :); have q516 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q512 q139) q515 q514 :);
                      have q517 := (Tropic.Step.sign_zero _ _ q82 (Tropic.X.D.doneNeg _ _ _ _ _ q516 q172 q323) :); (Tropic.Step.prod_nz q13 q14 q15 q3 rfl (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Step.cmp_z _ _ _ _ q17) q517 :) :);
                      have q521 := (fun (q73 : ¬Tropic.Good q13 false false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q519) q90 (Tropic.Op.minComp _ _ _ q73) :); have q522 := (Tropic.Step.prod_right _ q4 _ q22 rfl
                      (Classical.byContradiction q521) :); have q527 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ false q10 false _ _ q72 q522) q526 :); have q542 := (Tropic.X.D.good _ false q10 false _ _
                      (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q71 q71 q541) (@Tropic.Step.prod_left q13 q21 q21 _ rfl (Classical.byContradiction q521)) :); have q583 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q519) q90 :);
                      have q590 := (fun (q588 : Tropic.Cmp q13 q32 q10 q22) => Tropic.Step.cmp_link _ _ _ _ q588 (Tropic.Step.cmp_z q13 p q10 q16 q1) q522 :); have q591 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                      (Tropic.X.D.small _ false _ true _ _ q72 q590) q411 :); have q635 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q13 _ q4 _ q21 _ q71 (@Tropic.Step.of_zero q13 q21 _ (Classical.byContradiction q521))) q310 :);
                      have q656 := (fun (q563 : Tropic.Promo q13 false q25 x) => have q582 := (fun (q564 : ¬Tropic.Cmp q13 q32 x q27) => have q570 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q159 q564) q569 :);
                      have q580 := (Tropic.X.D.plus _ _ _ _ _ _ q570 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q575 q579) q574 :); have q581 := (Tropic.X.D.donePos _ _ _ _ q580 (Tropic.X.NF.atom q13 x) :);
                      (Tropic.Step.promo_sign _ _ _ _ q563 q581 :) :); have q584 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q563) q583 :); have q585 := (Tropic.Step.cmp_link _ _ _ _
                      (Classical.byContradiction q582) q584 :); have q595 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q31 q34 _ (@Tropic.Mag.ofUnit q13 q31 q34 _ (@Tropic.Mag.ofMul q13 q31 q14 _
                      (Tropic.spot_intro q13 q31 2 q14 27 rfl rfl) q15 _ (Tropic.spot_intro q13 q31 1 q15 27 rfl rfl) q3 _ (Tropic.spot_intro q13 q31 13 q3 27 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q3) q90)) _
                      (@Tropic.Mag.plus q13 q31 q34 _ q36 _ (@Tropic.Mag.weak q13 q31 q34 p x _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) q16 _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) h q584 q35))) _
                      (Tropic.Mag.plus _ _ _ _ q95 _ q102) :); have q596 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.ofUnit q13 q31 q34 _ (@Tropic.Mag.ofMul q13 q31 q27 _ (Tropic.spot_intro q13 q31 17 q27 27 rfl rfl) q25 _
                      (Tropic.spot_intro q13 q31 15 q25 27 rfl rfl) q28 _ (Tropic.spot_intro q13 q31 18 q28 27 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q28) (@Tropic.Step.prod_nz q13 q27 q25 q28 (@Eq.refl (NSA.Obj.El q2) q28) q585 q583))) :);
                      have q598 := (Tropic.Step.sign_cover _ _ (Tropic.Step.promo_sign _ _ _ _ q563) :); have q599 := (Tropic.X.D.good q13 true q25 true x q86 (Tropic.X.NF.atom q13 x) q598 :); have q600 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.negate _ _ _ _ _ q599 q128) (@Tropic.X.D.good q13 _ q25 _ q24 _ q130 (Tropic.Op.maxY q13 x q23)) q483 :); have q606 := (fun (q597 : ¬Tropic.Cmp q13 q32 q25 q3) =>
                      have q601 := (Tropic.X.D.small q13 true q25 true q3 q171 q172 q597 :); have q602 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q601 q177) (@Tropic.X.D.negate q13 _ q25 _ _
                      (@Tropic.X.D.good q13 _ q25 _ q21 _ q71 (@Tropic.Step.of_zero q13 q21 _ (Classical.byContradiction q521))) q310) q314 :); have q603 := (Tropic.X.D.doneNeg _ _ _ _ _
                      (Tropic.X.D.plus _ _ _ _ _ _ q600 q602 q322) q176 q324 :); have q604 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q13 (|x|) q3) q603 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q519) q90 q604 :) :);
                      have q607 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 15 q25 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 13 q3 27 rfl rfl) (Classical.byContradiction q606) q583 q43 :);
                      have q611 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q13 _ q27 _ q24 _ q130 (@Tropic.Step.of_zero q13 q24 _ (@Tropic.Op.maxComp q13 x q23 q585))) q133 :); have q615 := (fun (q609 : ¬Tropic.Cmp q13 q32 q27 x) =>
                      have q610 := (Tropic.X.D.small q13 true q27 false x q86 (Tropic.X.NF.atom q13 x) q609 :); have q612 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q610 q495) q611 q499 :);
                      have q613 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.X.D.doneNeg _ _ _ _ _ q612 q159 q493) q82 :); (Tropic.Step.prod_nz _ _ _ _ rfl q585 q90 (Tropic.Step.sign_zero _ _ q503 q613) :) :);
                      have q616 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 17 q27 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) (Classical.byContradiction q615) q585 q43 :); have q621 := (fun
                      (q594 : Tropic.Cmp q13 q32 q10 q28) => have q608 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 18 q28 27 rfl rfl) q594
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) q43 :); have q617 := (Tropic.Mag.plus _ _ _ _ q607 _ (Tropic.Mag.plus _ _ _ _ q608 _ q616) :); have q618 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q596) _ q617 :);
                      have q619 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q595 _ q618)
                      (@Tropic.checked q13 q31 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q619) :) :); have q622 := (Tropic.X.D.small _ false _ true _ _
                      (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q159 q176 q241) q621 :); have q623 := (Tropic.X.D.good _ false q10 false _ _ q424 (@Tropic.Step.prod_left q13 q24 q3 _ q341 (@Tropic.Op.maxComp q13 x q23 q585)) :);
                      have q624 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q26) (Tropic.Op.maxComp q13 x q23 q585) :); have q625 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ false q10 true _ _ q252 q624) q435 :);
                      have q626 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q623 q429) q625 q444 :); have q627 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q622 q421) q626 q453 :); have q629 := (fun
                      (q587 : ¬Tropic.Cmp q13 q32 q10 q5) => have q592 := (Tropic.X.D.small q13 false q10 true q5 q115 q116 q587 :); have q593 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q592 q384) q591 q415 :);
                      have q628 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q593 q627 q457) q289 :); (Tropic.Step.cmp_z q13 p q10 q16 q1 q628 :) :); have q632 := (fun (q586 : Tropic.Good q13 false false q4) =>
                      have q630 := (Tropic.Step.prod_left q13 q4 q4 q5 (Tropic.Op.powTwo q13 q4) q586 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q629) (Tropic.Step.cmp_z q13 p q10 q16 q1) q630 :) :);
                      have q633 := (Tropic.X.D.good q13 true q4 true x q86 (Tropic.X.NF.atom q13 x) q598 :); have q639 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q633 q128)
                      (Tropic.X.D.plus _ _ _ _ _ _ q634 q635 q637) q638 :); have q640 := (Tropic.X.D.donePos _ _ _ _ q639 (Tropic.X.NF.atom q13 q4) :); have q642 := (Tropic.Step.prod_sign _ _ _ _ q641 false _
                      (Tropic.Op.maxX q13 x q23) q640 :); have q644 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q31 q34 _ (@Tropic.Mag.ofMul q13 q31 q4 _ (Tropic.spot_intro q13 q31 9 q4 27 rfl rfl) q4 _
                      (Tropic.spot_intro q13 q31 9 q4 27 rfl rfl) q5 _ (Tropic.spot_intro q13 q31 10 q5 27 rfl rfl) (Tropic.Op.powTwo q13 q4) (@Tropic.Step.cmp_link q13 q32 q10 q5 (Classical.byContradiction q629)
                      (Tropic.Step.cmp_z q13 p q10 q16 q1)))) _ (@Tropic.Mag.plus q13 q31 q34 _ (@Tropic.Mag.times q13 q31 q34 _ (@Tropic.Mag.weak q13 q31 q34 p x _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) q16 _
                      (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) h q584 q35) 2) _ q95) :); have q645 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 10 q5 27 rfl rfl)
                      (Classical.byContradiction q629) (Tropic.Step.cmp_z q13 p q10 q16 q1) q43 :); have q650 := (fun (q643 : Tropic.Promo q13 false q4 x) => have q646 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 q31 q34 _
                      (@Tropic.Mag.weak q13 q31 q34 q32 q4 _ (Tropic.spot_intro q13 q31 9 q4 27 rfl rfl) x _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) (@Tropic.Step.promo_cmp q13 q4 x _ q643) q632 q43) 2) _ q645 :);
                      have q647 := (Tropic.Mag.plus _ _ _ _ q644 _ (Tropic.Mag.plus _ _ _ _ q102 _ q646) :); have q648 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _
                      (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q1 q18 _ q647 (@Tropic.checked q13 q31 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q648) :) :);
                      have q651 := (Tropic.X.D.lack q13 q4 false x q86 (Tropic.X.NF.atom q13 x) q650 :); have q652 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q13 _ q4 _ _ (@Tropic.X.D.good q13 _ q4 _ q24 _ q130
                      (@Tropic.Step.of_zero q13 q24 _ (Tropic.Op.maxComp q13 x q23 q585))) q133) q353 q367 :); have q653 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q651 q652 q368) (Tropic.X.NF.atom q13 q4) q65 :);
                      have q654 := (Tropic.Step.prod_sign _ _ _ _ q641 false _ (Tropic.Op.maxX q13 x q23) q653 :); (Tropic.Step.prod_nz _ _ _ _ rfl q585 q632 (Tropic.Step.sign_zero _ _ q642 q654) :) :);
                      have q657 := (Tropic.X.D.lack q13 q25 false x q86 (Tropic.X.NF.atom q13 x) q656 :); have q658 := (Tropic.X.D.plus _ _ _ _ _ _ q657 (@Tropic.X.D.good q13 _ q25 _ q27 _ q159 (Tropic.Op.maxX q13 x q23)) q317 :);
                      have q664 := (fun (q562 : ¬Tropic.Cmp q13 q32 q25 q3) => have q659 := (Tropic.X.D.small q13 true q25 true q3 q171 q172 q562 :); have q660 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q659 q177)
                      (@Tropic.X.D.negate q13 _ q25 _ _ (@Tropic.X.D.good q13 _ q25 _ q21 _ q71 (@Tropic.Step.of_zero q13 q21 _ (Classical.byContradiction q521))) q310) q314 :); have q661 := (Tropic.X.D.doneNeg _ _ _ _ _
                      (Tropic.X.D.plus _ _ _ _ _ _ q658 q660 q322) q176 q324 :); have q662 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q13 (|x|) q3) q661 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q519) q90 q662 :) :);
                      have q665 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 15 q25 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 13 q3 27 rfl rfl) (Classical.byContradiction q664) q583 q43 :); have q671 := (fun
                      (q555 : Tropic.Cmp q13 q32 q10 q29) => have q558 := (fun (q556 : Tropic.Good q13 false false x) => Tropic.Step.cmp_link _ _ _ _ q555 (Tropic.Step.cmp_z q13 p q10 q16 q1)
                      (Tropic.Step.prod_left q13 x q25 q29 rfl q556) :); have q559 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) h q558 q35 :);
                      have q560 := (Tropic.Mag.plus _ _ _ _ q559 _ (@Tropic.Mag.plus q13 q31 q34 _ q95 _ (Tropic.Mag.marked _ _ _ _ _ q97 q96)) :); have q561 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q31 q34 _
                      (@Tropic.Mag.ofUnit q13 q31 q34 _ (@Tropic.Mag.ofMul q13 q31 q14 _ (Tropic.spot_intro q13 q31 2 q14 27 rfl rfl) q15 _ (Tropic.spot_intro q13 q31 1 q15 27 rfl rfl) q3 _ (Tropic.spot_intro q13 q31 13 q3 27 rfl rfl)
                      (@Eq.refl (NSA.Obj.El q2) q3) q90)) _ q36) _ q560 :); have q666 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 19 q29 27 rfl rfl) q555
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) q43 :); have q667 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q31 q34 _ (@Tropic.Mag.ofMul q13 q31 x _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) q25 _
                      (Tropic.spot_intro q13 q31 15 q25 27 rfl rfl) q29 _ (@Tropic.spot_intro q13 q31 19 q29 27 (@Eq.refl (NSA.Obj.El q2) q29) rfl) (@Eq.refl (NSA.Obj.El q2) q29) (@Tropic.Step.cmp_link q13 q32 q10 q29 q555
                      (Tropic.Step.cmp_z q13 p q10 q16 q1)))) _ (Tropic.Mag.plus _ _ _ _ q665 _ q666) :); have q668 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q31 q34 _ q101 _ (Tropic.Mag.plus _ _ _ _ q40 _ q45)) _ q667 :);
                      have q669 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q561 _ q668)
                      (@Tropic.checked q13 q31 _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q669) :) :); have q672 := (Tropic.X.D.small _ false _ false _ _ (@Tropic.X.NF.mul q13 x q25 q29 q86 _ _
                      (@Eq.refl (NSA.Obj.El q2) q29) (Tropic.X.NF.atom q13 x) q176 q249) q671 :); have q680 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q542 q554) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q672 q677) q679 :);
                      have q698 := (Tropic.X.D.good _ false q10 true _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q130 q71 q697) (@Tropic.Step.prod_right q13 q24 q21 _ q186 (Classical.byContradiction q521)) :); have q738 := (fun
                      (q729 : Tropic.Cmp q13 q32 q10 q730) => Tropic.Step.cmp_link _ _ _ _ q729 (Tropic.Step.cmp_z q13 p q10 q16 q1) (Classical.byContradiction q736) :); have q739 := (Tropic.X.D.small _ false _ true _ _
                      (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q159 q130 q728) q738 :); have q752 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q698 q711) (Tropic.X.D.negate _ _ _ _ _ q739 q742) q751 :); have q785 := (fun
                      (q753 : Tropic.Cmp q13 q32 q10 q30) => have q756 := (fun (q754 : Tropic.Good q13 false false x) => Tropic.Step.cmp_link _ _ _ _ q753 (Tropic.Step.cmp_z q13 p q10 q16 q1)
                      (Tropic.Step.prod_left q13 x q24 q30 rfl q754) :); have q757 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) h q756 q35 :);
                      have q758 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q757 2) _ (@Tropic.Mag.plus q13 q31 q34 _ q95 _ (Tropic.Mag.marked _ _ _ _ _ q97 q96)) :); have q759 := (Tropic.Mag.plus _ _ _ _ q101 _
                      (@Tropic.Mag.ofUnit q13 q31 q34 _ (@Tropic.Mag.ofMul q13 q31 x _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) q24 _ (Tropic.spot_intro q13 q31 14 q24 27 rfl rfl) q30 _ (@Tropic.spot_intro q13 q31 20 q30 27 rfl rfl) rfl
                      (@Tropic.Step.cmp_link q13 q32 q10 q30 q753 (Tropic.Step.cmp_z q13 p q10 q16 q1)))) :); have q765 := (fun (q762 : ¬Tropic.Good q13 false false q27) => have q763 := (Tropic.Step.prod_right _ x q24 q30 rfl
                      (Tropic.Op.maxComp q13 x q23 q762) :); (Tropic.Step.cmp_link _ _ _ _ q753 (Tropic.Step.cmp_z q13 p q10 q16 q1) q763 :) :); have q767 := (fun (q761 : Tropic.Cmp q13 q32 x q27) => Tropic.Step.cmp_link _ _ _ _ q761 q756
                      (Classical.byContradiction q765) :); have q768 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q159 q767) q569 :); have q769 := (Tropic.X.D.plus _ _ _ _ _ _ q768
                      (Tropic.X.D.scale _ _ _ _ _ _ _ _ q575 q579) q574 :); have q770 := (Tropic.X.D.donePos _ _ _ _ q769 (Tropic.X.NF.atom q13 x) :); have q771 := (Tropic.Step.prod_sign _ _ q24 q30 rfl _ false q770
                      (Tropic.Op.maxY q13 x q23) :); have q776 := (fun (q760 : ¬Tropic.Cmp q13 q32 q24 x) => have q772 := (Tropic.X.D.small q13 true q24 true x q86 (Tropic.X.NF.atom q13 x) q760 :); have q773 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.scale _ _ _ _ _ _ _ _ q772 q333) (@Tropic.X.D.negate q13 _ q24 _ _ (@Tropic.X.D.good q13 _ q24 _ q27 _ q159 (@Tropic.Step.of_zero q13 q27 _ (Classical.byContradiction q765))) q160) q337 :);
                      have q774 := (Tropic.Step.prod_sign _ _ _ q30 rfl _ _ q770 (Tropic.X.D.doneNeg _ _ _ _ _ q773 q130 q339) :); (Tropic.Step.cmp_link _ _ _ _ q753 (Tropic.Step.cmp_z q13 p q10 q16 q1)
                      (Tropic.Step.sign_zero _ _ q771 q774) :) :); have q779 := (fun (q777 : Tropic.Good q13 false false q24) => Tropic.Step.cmp_link _ _ _ _ q753 (Tropic.Step.cmp_z q13 p q10 q16 q1)
                      (Tropic.Step.prod_right _ x _ q30 rfl q777) :); have q780 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 14 q24 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl)
                      (Classical.byContradiction q776) q779 q43 :); have q781 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 20 q30 27 rfl rfl) q753
                      (Tropic.Step.cmp_z q13 p q10 q16 q1) q43 :); have q782 := (Tropic.Mag.plus _ _ _ _ q759 _ (Tropic.Mag.plus _ _ _ _ q780 _ q781) :); have q783 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q758 _ q782) (@Tropic.checked q13 q31 _ 27 rfl (@Eq.refl Bool true)) :);
                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q783) :) :); have q795 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q789 q785) q794 :); have q820 := (fun
                      (q51 : ¬Tropic.Cmp q13 q32 q10 q20) => have q798 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q796 q51) q797 :); have q810 := (Tropic.X.D.plus _ _ _ _ _ _ q752
                      (Tropic.X.D.plus _ _ _ _ _ _ q795 q798 q801) q809 :); have q818 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q527 q680 q689) q810 q817 :); (Tropic.Step.cmp_z q13 p q10 q16 q1
                      (Tropic.X.D.donePos _ _ _ _ q818 q289) :) :); have q822 := (fun (q50 : Tropic.Good q13 false false x) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q820) (Tropic.Step.cmp_z q13 p q10 q16 q1)
                      (Tropic.Step.prod_left q13 x x q20 rfl q50) :); have q823 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) h q822 q35 :);
                      have q824 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q823 2) _ (@Tropic.Mag.plus q13 q31 q34 _ q95 _ (Tropic.Mag.marked _ _ _ _ _ q97 q96)) :); have q825 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 8 q20 27 rfl rfl) (Classical.byContradiction q820) (Tropic.Step.cmp_z q13 p q10 q16 q1) q43 :); have q826 := (Tropic.Mag.plus _ _ _ _
                      (@Tropic.Mag.ofUnit q13 q31 q34 _ (@Tropic.Mag.ofMul q13 q31 x _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) x _ (Tropic.spot_intro q13 q31 5 x 27 rfl rfl) q20 _ (@Tropic.spot_intro q13 q31 8 q20 27 rfl rfl) rfl
                      (@Tropic.Step.cmp_link q13 q32 q10 q20 (Classical.byContradiction q820) (Tropic.Step.cmp_z q13 p q10 q16 q1)))) _ q825 :); have q827 := (Tropic.Mag.plus _ _ _ _ q824 _ (Tropic.Mag.plus _ _ _ _ q101 _ q826) :);
                      have q828 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 0 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q31 4 q10 27 rfl rfl) q1 q18 _ q827 (@Tropic.checked q13 q31 _ 27 rfl (@Eq.refl Bool true)) :);
                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q828) :)
                    exact Classical.byContradiction q830)
                 | (set_option backward.isDefEq.respectTransparency false in
                    let q2 := fixed ℝ
                    let q3 : (Hy ℝ) := hintCast (val c)
                    let q4 := |q3|
                    let q5 := q4 * x
                    have q6 := @Nat.le_of_ble_eq_true (Nat.succ 503600000) 507000000 rfl
                    have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q8 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                    let q9 := Q 503600000
                    let q10 := Q 507000000
                    let q11 := Tropic.Step.one q8
                    have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) (Q_gap q6)
                    have q13 := Tropic.Step.cmp_link q8 p q10 q11 m (Tropic.Step.cmp_z _ _ _ _ q12)
                    let q14 : (Hy ℝ) := hintCast |val c|
                    let q15 : (Hy ℝ) := hintCast (hnatCast cap + 1)
                    let q16 := Tropic.Op.sub q8 q14 q15
                    let q17 : (Tropic.Basis q8) := { base := 17, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q10) (Tropic.fork q8 2 (fun h => q5) fun h => q4)) (Tropic.fork q8 5 (Tropic.fork q8 4
                      (fun h => x) fun h => Tropic.Step.cost q8 q9) (Tropic.fork q8 6 (fun h => q9) fun h => q16)) }
                    let q18 := Tropic.Step.two q8
                    have q19 := @Iff.mp _ (¬Tropic.Cmp q8 q18 q10 q11) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                    let q20 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q18 q9) p
                    have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q20)
                    have q22 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 1 q10 17 rfl rfl) _ _ (Tropic.spot_intro q8 q17 0 q11 17 rfl rfl) m (Tropic.Step.cmp_z _ _ _ _ q12) q21
                    have q23 := Tropic.checked q8 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) 17 rfl rfl
                    have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q17 0 q11 17 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 q10 17 rfl rfl) q19 q13 _ q22 q23
                    have q25 := Tropic.Mag.joinOut _ _ _ _ q24 (@Tropic.Mag.forceOut q8 q17 q20 q9 q11 _ (Tropic.spot_intro q8 q17 0 q11 17 rfl rfl) q10 _ (Tropic.spot_intro q8 q17 1 q10 17 rfl rfl) q12 q13 _ q22 q23)
                    have q31 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q20 _ p (Tropic.Mag.rootMark q8 q20))
                    have q32 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q17 5 _ 17 rfl rfl) q31
                    let q34 := Tropic.Step.zero q8
                    have q36 := fun (q33 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 q34 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q9 true q33)
                    have q37 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q20 _ p (Tropic.Mag.rootMark q8 q20))
                    have q38 := Tropic.spot_intro q8 q17 5 (Tropic.Step.cost q8 q9) 17 rfl rfl
                    have q39 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q8 q17 6 q9 17 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q8 q9) q36 q37
                    have q42 := Tropic.Mag.strong _ _ q20 _ _ _ (Tropic.spot_intro q8 q17 0 q11 17 rfl rfl) _ _ (Tropic.spot_intro q8 q17 6 q9 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q13
                    have q53 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q54 := Tropic.Op.aliasEq q8 (hintCast 1) q11 Cash.NSARules.int_one
                    have q55 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                    have q56 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                    let q57 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                    have q58 := Tropic.X.NF.scale q8 q11 (hintCast 1) q57 q57 0 1 0 0 rfl q54 (Tropic.X.NF.one q8) q56
                    let q59 : (Hy ℝ) := hintCast (hnatCast cap)
                    let q60 := q59 + hintCast 1
                    let q61 : (Hy ℝ) := hnatCast (QN 503600000)
                    have q62 := Tropic.Op.aliasEq q8 q59 q61 (Cash.NSARules.int_nat cap)
                    let q63 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q61 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                    have q64 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q63
                    have q65 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 (@Eq.refl Bool true)
                    let q66 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q63
                    have q67 := Tropic.X.NF.scale q8 q61 q59 q66 q66 0 1 0 0 (@Eq.refl Bool true) q62 (Tropic.X.NF.atom q8 q61) q65
                    have q68 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q66 q57
                    let q69 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q57 q66
                    have q70 := Tropic.X.NF.add q8 q59 (hintCast 1) q60 q66 q57 q69 (@Eq.refl (NSA.Obj.El q2) q60) q67 q58 q68
                    have q71 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q57 q66
                    have q72 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q56 q65 q71
                    have q73 := Tropic.X.NF.scale q8 q60 q15 q69 q69 0 1 0 0 rfl (@Tropic.Op.aliasEq q8 q15 _ (@Cash.NSARules.int_add _ _)) q70 q72
                    have q74 := Tropic.Op.aliasEq q8 q14 q4 (Cash.NSARules.int_abs (val c))
                    let q75 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                    have q76 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q75
                    have q77 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
                    let q78 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q75
                    have q79 := Tropic.X.NF.scale q8 q4 q14 q78 q78 0 1 0 0 rfl q74 (Tropic.X.NF.atom q8 q4) q77
                    have q80 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q78
                    have q81 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q82 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q83 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                    let q84 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                    let q85 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q63
                    have q86 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q84 q85 q57 q66 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z
                      (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q81 q82 q83
                    have q87 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q86 q80
                    have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q14 q15) q79 q73 q87
                    let q99 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                    have q100 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q101 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q100 q80
                    have q102 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q4 q3) (Tropic.X.NF.atom q8 q4) (Tropic.X.NF.atom q8 q3) q101
                    let q103 := Tropic.Op.neg q8 q3
                    have q104 := Tropic.X.D.good _ true q16 false _ _ q102 (Tropic.Op.maxX q8 q3 q103)
                    have q105 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q99
                    have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q105 rfl
                    have q107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q76 rfl
                    let q108 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q99
                    let q109 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q75
                    have q110 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q108 q109
                    have q111 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q106 q107 q110
                    have q112 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q84 q108
                    have q113 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q84 q108) q109
                    have q114 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q112 q113
                    have q116 := Tropic.X.NF.sub _ q34 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 q3) rfl (Tropic.X.NF.atom q8 q3) q100
                    have q117 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q118 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q117 q80
                    have q119 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q4 q103) (Tropic.X.NF.atom q8 q4) q116 q118
                    have q120 := Tropic.X.D.good _ true q16 false _ _ q119 (Tropic.Op.maxY q8 q3 q103)
                    have q121 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q105 rfl
                    let q122 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q99
                    have q123 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q122 q109
                    have q124 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q121 q107 q123
                    let q125 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                    have q126 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q127 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q66
                    have q128 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q126 q127
                    have q129 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q61 q9) (Tropic.X.NF.atom q8 q61) (Tropic.X.NF.atom q8 q9) q128
                    have q130 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q61 q9) (@QN_cast _))
                    have q131 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q132 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q66 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q125) q85 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8)
                      (⟨1, 0, 0⟩) q125) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q131 q126 q83
                    have q133 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q129 q130) q132
                    have q134 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q136 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q85
                    have q137 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q85 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q125) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8)
                      (⟨0, 1, 0⟩) q125) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q85 q126 q136
                    have q139 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q122 q85
                    have q140 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q122 q85) q109
                    have q141 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q139 q140
                    have q143 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q75 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                    have q144 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q99 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                    have q145 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q84
                    have q146 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q144 q145
                    have q147 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q84 q85
                    have q148 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q122 q85 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q84 q108) q84 (@Cash.Proof.node (NSA.Obj.El q2)
                      (Tropic.X.NF.setup q8) q84 q85) q146 q147
                    have q149 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q84 q85) q78
                    have q150 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q148 q143 q149
                    have q152 := Tropic.X.Map.weak q8 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (|val c|) (hnatCast cap + 1)
                    have q153 := @Iff.mp _ (Tropic.Good q8 true true q16) q152 (val_le c)
                    have q161 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q162 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q86 q161 q83
                    have q164 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q66
                    have q165 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q81 q164
                    let q166 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q75
                    have q167 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q66 q166
                    have q168 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q165 q167
                    have q170 := Tropic.X.D.good _ false q4 true _ _ q129 (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q61 q9) (@QN_cast _))
                    have q172 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q166
                    have q173 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q66 q166 q85 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q166 q131 q172
                    have q175 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q183 := fun (q1 : ¬Grow p q5 1) => have q28 := (fun (q26 : Tropic.Good q8 false false x) => Tropic.Step.cmp_z q8 p q5 q11 q1 (Tropic.Step.prod_right q8 q4 x q5 rfl q26) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q8 q17 4 x 17 rfl rfl) _ _ (Tropic.spot_intro q8 q17 0 q11 17 rfl rfl) h q28 q21 :); have q30 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q17 q20 _ (@Tropic.Mag.ofMul q8 q17 q4 _
                      (@Tropic.spot_intro q8 q17 3 q4 17 rfl rfl) x _ (@Tropic.spot_intro q8 q17 4 x 17 rfl rfl) q5 _ (Tropic.spot_intro q8 q17 2 q5 17 rfl rfl) rfl (@Tropic.Step.cmp_z q8 p q5 q11 q1))) _ q29 :);
                      have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q17 q20 _ (@Tropic.Mag.ofMul q8 q17 q4 _ (Tropic.spot_intro q8 q17 3 q4 17 rfl rfl) x _ (Tropic.spot_intro q8 q17 4 x 17 rfl rfl) q5 _
                      (Tropic.spot_intro q8 q17 2 q5 17 rfl rfl) rfl (@Tropic.Step.cmp_z q8 p q5 q11 q1))) _ (Tropic.Mag.plus _ _ _ _ q29 _ q42) :); have q46 := (fun (q44 : Tropic.Good q8 false false q4) => Tropic.Step.cmp_z q8 p q5 q11 q1
                      (Tropic.Step.prod_left q8 q4 x q5 rfl q44) :); have q51 := (fun (q41 : Tropic.Cmp q8 q18 q4 q11) => have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 3 q4 17 rfl rfl) _ _
                      (Tropic.spot_intro q8 q17 0 q11 17 rfl rfl) q41 q46 q37 :); have q48 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q39 _ q47) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q8 q17 0 q11 17 rfl rfl) _ _ (Tropic.spot_intro q8 q17 2 q5 17 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q43 _ q48) (@Tropic.checked q8 q17 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _
                      (Tropic.Mag.joinOut _ _ _ _ q25 q49) :) :); have q52 := (Tropic.X.D.small _ false _ true q11 _ (Tropic.X.NF.one q8) q51 :); have q90 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q17 q20 _
                      (@Tropic.Mag.ofMul q8 q17 q4 _ (Tropic.spot_intro q8 q17 3 q4 17 rfl rfl) x _ (Tropic.spot_intro q8 q17 4 x 17 rfl rfl) q5 _ (Tropic.spot_intro q8 q17 2 q5 17 rfl rfl) rfl (@Tropic.Step.cmp_z q8 p q5 q11 q1))) _
                      (@Tropic.Mag.plus q8 q17 q20 _ q29 _ q32) :); have q160 := (fun (q89 : Tropic.Cmp q8 q18 q4 q16) => have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 3 q4 17 rfl rfl) _ _
                      (Tropic.spot_intro q8 q17 7 q16 17 rfl rfl) q89 q46 q37 :); have q97 := (fun (q93 : Tropic.Cmp q8 q18 q16 q11) => have q94 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q17 q20 _ q32 _ q39) _
                      (@Tropic.Mag.plus q8 q17 q20 _ q91 _ (@Tropic.Mag.weak q8 q17 q20 q18 q16 _ (Tropic.spot_intro q8 q17 7 q16 17 rfl rfl) q11 _ (Tropic.spot_intro q8 q17 0 q11 17 rfl rfl) q93
                      (@Tropic.Step.cmp_link q8 q18 q4 q16 q89 q46) q37)) :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q17 0 q11 17 rfl rfl) _ _ (Tropic.spot_intro q8 q17 2 q5 17 rfl rfl) q1 q13 _
                      (Tropic.Mag.plus _ _ _ _ q43 _ q94) (@Tropic.checked q8 q17 _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q95) :) :); have q98 := (Tropic.X.D.small _ true _ true q11 _
                      (Tropic.X.NF.one q8) q97 :); have q115 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q98 q53) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q104 q111) q114 :); have q155 := (fun (q92 : ¬Tropic.Cmp q8 q18 q16 q9) =>
                      have q135 := (Tropic.X.D.small q8 true q16 true q9 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q125) (Tropic.X.NF.atom q8 q9) q92 :); have q138 := (Tropic.X.D.plus _ _ _ _ _ _
                      (Tropic.X.D.negate _ _ _ _ _ q135 q134) q133 q137 :); have q142 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q120 q124) q138 q141 :); have q151 := (Tropic.X.D.donePos _ _ _ _
                      (Tropic.X.D.plus _ _ _ _ _ _ q115 q142 q150) q88 :); (Tropic.Step.cmp_link _ _ _ _ q89 q46 (Tropic.Step.sign_zero _ _ q151 q153) :) :); have q156 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q8 q17 7 q16 17 rfl rfl) _ _ (Tropic.spot_intro q8 q17 6 q9 17 rfl rfl) (Classical.byContradiction q155) (Tropic.Step.cmp_link _ _ _ _ q89 q46) q37 :); have q157 := (Tropic.Mag.plus _ _ _ _ q39 _
                      (Tropic.Mag.plus _ _ _ _ q91 _ q156) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q17 0 q11 17 rfl rfl) _ _ (Tropic.spot_intro q8 q17 2 q5 17 rfl rfl) q1 q13 _
                      (Tropic.Mag.plus _ _ _ _ q90 _ q157) (@Tropic.checked q8 q17 _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q158) :) :); have q163 := (Tropic.X.D.negate _ _ _ _ _
                      (Tropic.X.D.small _ false _ true _ _ q88 q160) q162 :); have q169 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q52 q53) q163 q168 :); have q178 := (fun (q40 : ¬Tropic.Cmp q8 q18 q4 q9) =>
                      have q171 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q8 _ q4 _ _ (@Tropic.X.D.small q8 _ q4 _ q9 _ (Tropic.X.NF.atom q8 q9) q40) q134) (Tropic.X.D.negate _ _ _ _ _ q170 q132) q137 :);
                      have q174 := (Tropic.X.D.plus q8 false q4 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q66 q166) q85 q166 q169 q171 q173 :); have q176 := (Tropic.X.D.doneNeg _ _ _ _ _ q174 (Tropic.X.NF.atom q8 q4) q175 :);
                      (Tropic.Step.cmp_z q8 p q5 q11 q1 (Tropic.Step.prod_left q8 q4 x q5 rfl q176) :) :); have q179 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 3 q4 17 rfl rfl) _ _ (Tropic.spot_intro q8 q17 6 q9 17 rfl rfl)
                      (Classical.byContradiction q178) q46 q37 :); have q180 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q39 _ q179) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q8 q17 0 q11 17 rfl rfl) _ _ (Tropic.spot_intro q8 q17 2 q5 17 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q30 _ q180) (@Tropic.checked q8 q17 _ 17 rfl (@Eq.refl Bool true)) :);
                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q181) :)
                    exact Classical.byContradiction q183))

theorem effect_raw (c s) {x : ℝˢ} (h : |x| ≤ rawRad) :
    |effect c s x| ≤ atomRad := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   let q3 := effect c s x
   let q4 := |q3|
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
   let q11 := Q 507100000
   let q13 := Tropic.Step.zero q7
   have q15 := fun (q12 : Tropic.Good q7 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 q13 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q11 true q12)
   let q16 := Tropic.fork q7 0 (fun h => q8) fun h => q11
   let q17 := Tropic.Step.cost q7 q11
   let q18 := Q 507200000
   let q19 : (Tropic.Basis q7) := { base := 7, env := Tropic.fork q7 1 q16 (Tropic.fork q7 2 (fun h => q17) (Tropic.fork q7 3 (fun h => q18) fun h => q3)) }
   let q20 := Tropic.Step.two q7
   let q21 := Tropic.Mag.join q7 q20 q11
   have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q21)
   have q23 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q7 q19 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q17 7 rfl rfl) (Tropic.Step.cost_lb q7 q11) q15 q22
   have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ (@Tropic.Mag.rootMark q7 _))) _ q23
   have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 7 rfl rfl))) _ q24
   have q26 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q11 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q27 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
   have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q11 7 rfl rfl) q26 q10 _ q25 q27
   have q30 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 507100000 rfl
   let q31 := Q 507000000
   have q32 := @Iff.mp _ (¬Tropic.Cmp q7 q31 q11 q8) (@Iff.refl _) (Q_gap q30)
   let q33 : (Tropic.Basis q7) := { base := 7, env := Tropic.fork q7 1 q16 (Tropic.fork q7 2 (fun h => q17) (Tropic.fork q7 3 (fun h => q31) fun h => Tropic.Step.cost q7 q31)) }
   have q34 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q31 q11)
   have q35 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q7 q33 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q7 q33 2 q17 7 rfl rfl) (Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q32) q34
   have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q11 _ (@Tropic.spot_intro q7 _ 2 q17 7 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q11 (@Tropic.Mag.rootMark q7 _))) _ q35
   have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 7 rfl rfl))) _ q36
   have q38 := Tropic.checked q7 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
   have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q33 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q7 q33 1 q11 7 rfl rfl) q32 q10 _ q37 q38
   have q42 := fun (q40 : Tropic.Good q7 false false q31) => @Iff.mp (0 < q31) (¬Tropic.Good q7 true true q31) (Tropic.Op.ltNot q7 q13 q31) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q31 true q40)
   have q43 := Tropic.spot_intro q7 q33 4 (Tropic.Step.cost q7 q31) 7 rfl rfl
   have q44 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q7 q33 3 q31 7 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q7 q31) q42 q34
   have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q33 _ q31 _ (@Tropic.spot_intro q7 q33 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q7 _ q31 q11 (@Tropic.Mag.rootMark q7 _))) _ q44
   have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q33 _ _ (@Tropic.Mag.ofOne q7 q33 _ (Tropic.spot_intro q7 q33 0 q8 7 rfl rfl))) _ q45
   have q49 := fun (q29 : ¬Grow q11 K 1) => have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q33 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q7 q33 3 q31 7 rfl rfl) q29 q10 _ q46 (@Tropic.checked q7 q33 _ 7 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q47) :)
   let q52 : (Hy ℝ) := hintCast (hnatCast (QN 507100000))
   let q53 := Tropic.Op.sub q7 |x| q52
   let q54 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 1 q16 (Tropic.fork q7 2 (fun h => q17) (Tropic.fork q7 3 (fun h => x) fun h => q53)) }
   have q55 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q54 0 q8 11 rfl rfl)
   have q56 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q21)
   have q57 := Tropic.Mag.marked q7 q54 q21 q11 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q7 q54 2 q17 11 rfl rfl) q56
   have q58 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q7 q54 1 q11 11 rfl rfl) _ _ (Tropic.spot_intro q7 q54 2 q17 11 rfl rfl) (Tropic.Step.cost_lb q7 q11) q15 q22
   have q59 := Tropic.Mag.plus q7 q54 q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q57 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) q58
   have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q55) _ q59
   have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 1 q11 11 rfl rfl) q26 q10 _ q60 (@Tropic.checked q7 q54 _ 11 rfl rfl)
   have q62 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q55) _ q57
   let q67 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
   let q68 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q67
   let q71 := Tropic.Op.neg q7 x
   let q72 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
   have q73 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q74 := Tropic.X.NF.sub _ q13 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) _ _ (Tropic.Op.negRow q7 x) rfl (Tropic.X.NF.atom q7 x) q73
   have q75 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q76 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (|x|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
   let q77 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q76
   have q78 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q77
   have q79 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q75 q78
   have q80 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (|x|) q71) (Tropic.X.NF.atom q7 (|x|)) q74 q79
   have q83 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q84 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q67
   have q85 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q84 q77
   let q86 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q72
   have q87 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q86 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q84 q77)
   have q88 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q85 q87
   let q90 : (Hy ℝ) := hnatCast (QN 507100000)
   have q91 := Tropic.Op.aliasEq q7 q52 q90 (Cash.NSARules.int_nat (QN 507100000))
   let q92 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q90 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
   have q93 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q92
   have q94 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 (@Eq.refl Bool true)
   let q95 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q92
   have q96 := Tropic.X.NF.scale q7 q90 q52 q95 q95 0 1 0 0 (@Eq.refl Bool true) q91 (Tropic.X.NF.atom q7 q90) q94
   have q97 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q77
   let q99 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q92
   have q100 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q77 q99 q95 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q77 q97 q98
   have q101 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (|x|) q52) (Tropic.X.NF.atom q7 (|x|)) q96 q100
   have q106 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q73 q78
   have q107 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (|x|) x) (Tropic.X.NF.atom q7 (|x|)) (Tropic.X.NF.atom q7 x) q106
   have q108 := Tropic.X.D.good _ true q53 false _ _ q107 (Tropic.Op.maxX q7 x q71)
   have q109 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q72
   have q110 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q109 rfl
   have q111 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q76
   have q112 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q111 rfl
   let q113 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩) q76
   have q114 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 1⟩) q72) q113
   have q115 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q110 q112 q114
   have q116 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q84 q113
   have q117 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 1⟩) q72) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q84 q113)
   have q118 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q116 q117
   have q120 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q95
   have q122 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q84 q95 q68 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q95 q120 q121
   have q123 := Tropic.X.NF.sub q7 q90 q11 (Tropic.Op.sub q7 q90 q11) q95 q68 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q84 q95) (Tropic.Op.subRow q7 q90 q11) (Tropic.X.NF.atom q7 q90) (Tropic.X.NF.atom q7 q11) q122
   have q124 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q90 q11) (@QN_cast _))
   have q125 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q126 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
   have q127 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q84 q95 q68 q99 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (NSA.Obj.El q2)
     (Tropic.X.NF.setup q7)) q120 q125 q126
   have q128 := Tropic.X.D.negate q7 true q53 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q84 q95) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q68 q99) (Tropic.X.D.good _ _ q53 _ _ _ q123 q124) q127
   have q129 := Tropic.X.D.good _ true q53 false _ _ q80 (Tropic.Op.maxY q7 x q71)
   have q130 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q109 rfl
   have q131 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩) q72) q113
   have q132 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q130 q112 q131
   have q133 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q113 q99
   let q134 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q113 q99
   have q135 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q68 q134
   have q136 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q133 q135
   have q137 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩) q72) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q68 q134)
   have q138 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q136 q137
   have q139 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q129 q132) q128 q138
   have q140 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q72 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q141 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q76 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q142 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q77 q99
   have q143 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q113 q99 q113 q77 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q77 q99) q141 q142
   have q144 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q77 q99)
   have q145 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q120 q143 q144
   have q146 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q140 q145 q144
   have q157 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q158 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q157 q97 q126
   let q159 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q76
   have q161 := Tropic.X.D.good _ false x true _ _ q123 (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q90 q11) (@QN_cast _))
   have q162 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q159
   have q163 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q125 q162
   have q164 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q68 q159
   have q165 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q68 q99 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q159 q95) q159 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q68 q159) q163 q164
   have q167 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q120 q157 q126
   have q168 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q86
   have q169 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q86 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q84 q77) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q68 q159) (@Cash.Proof.z (NSA.Obj.El q2)
     (Tropic.X.NF.setup q7)) q86 q167 q168
   have q173 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q73 q157 q126
   have q174 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q86 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q68 q159)
   have q175 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q164 q174
   have q177 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q90 q11)) (Tropic.Op.eqSub q7 q90 q11) (QN_cast 507100000)
   have q178 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q100 q85
   have q180 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q181 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q83 q180 q126
   have q182 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q86 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q68 q159) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q84 q77) (@Cash.Proof.z (NSA.Obj.El q2)
     (Tropic.X.NF.setup q7)) q86 q181 q168
   have q184 := fun (q50 : ¬Grow q11 x 1) => have q66 := (fun (q51 : Tropic.Cmp q7 q20 x q11) => have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.plus q7 q54 q21 _ q58 _ (@Tropic.Mag.weak q7 q54 q21 q20 x _
     (Tropic.spot_intro q7 q54 3 x 11 rfl rfl) q11 _ (Tropic.spot_intro q7 q54 1 q11 11 rfl rfl) q51 (@Tropic.Step.cmp_z q7 q11 x q8 q50) q22)) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q54 0 q8 11 rfl rfl) _ _
     (Tropic.spot_intro q7 q54 3 x 11 rfl rfl) q50 q10 _ q63 (@Tropic.checked q7 q54 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q61 q64) :) :); have q69 := (Tropic.X.D.small q7 false x false q11 q68
     (Tropic.X.NF.atom q7 q11) q66 :); have q82 := (Tropic.X.D.small q7 false x true q11 q68 (Tropic.X.NF.atom q7 q11) q66 :); have q156 := (fun (q102 : Tropic.Cmp q7 q20 x q53) => have q103 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q54 3 x 11 rfl rfl) _ _ (Tropic.spot_intro q7 q54 4 q53 11 rfl rfl) q102 (Tropic.Step.cmp_z q7 q11 x q8 q50) q22 :); have q150 := (fun (q104 : ¬Tropic.Cmp q7 q20 q53 q11) =>
     have q105 := (Tropic.X.D.small q7 true q53 true q11 q68 (Tropic.X.NF.atom q7 q11) q104 :); have q119 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate q7 true q53 q68 q84 q105 q83) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q108 q115) q118 :);
     have q147 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q119 q139 q146) q101 :); have q148 := (Tropic.Step.sign_zero _ _ q147 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q52) h) :); (Tropic.Step.cmp_link _ _ _ _ q102
     (Tropic.Step.cmp_z q7 q11 x q8 q50) q148 :) :); have q151 := (Tropic.Step.cmp_link _ _ _ _ q102 (Tropic.Step.cmp_z q7 q11 x q8 q50) :); have q152 := (Tropic.Mag.weak q7 q54 q21 q20 q53 (Tropic.Pack.spot (Nat.pow 11 4))
     (Tropic.spot_intro q7 q54 4 q53 11 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q7 q54 1 q11 11 rfl rfl) (Classical.byContradiction q150) q151 q22 :); have q153 := (Tropic.Mag.plus _ _ _ _ q58 _
     (Tropic.Mag.plus _ _ _ _ q103 _ q152) :); have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q54 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q54 3 x 11 rfl rfl) q50 q10 _ (Tropic.Mag.plus _ _ _ _ q62 _ q153)
     (@Tropic.checked q7 q54 _ 11 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q61 q154) :) :); have q160 := (Tropic.X.D.negate q7 false x (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q77 q99)
     (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q159 q95) (Tropic.X.D.small _ false _ true _ _ q101 q156) q158 :); have q166 := (Tropic.X.D.plus _ _ _ _ _ _ q160 (Tropic.X.D.negate _ _ _ _ _ q161 q127) q165 :);
     have q171 := (fun (q70 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 |x| x)) => have q81 := (Tropic.X.D.good _ false x false _ _ q80 (Tropic.Op.maxComp q7 x q71 q70) :); have q89 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate q7 false x q68 q84 q82 q83) q81 q88 :); have q170 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q89 q166 q169) (Tropic.X.NF.atom q7 x) :); (Tropic.Step.cmp_z q7 q11 x q8 q50 q170 :) :);
     have q172 := (Tropic.X.D.good _ false x true _ _ q107 (Classical.byContradiction q171) :); have q176 := (Tropic.X.D.plus _ _ _ _ _ _ q69 (Tropic.X.D.negate _ _ _ _ _ q172 q173) q175 :); have q179 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.small _ false _ false _ _ q101 q156) (Tropic.X.D.good _ _ x _ _ _ q123 q177) q178 :); have q183 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q176 q179 q182) (Tropic.X.NF.atom q7 x) :);
     (Tropic.Step.cmp_z q7 q11 x q8 q50 q183 :)
   have q185 := effect_mod c s (Classical.byContradiction q49) (Classical.byContradiction q184)
   have q189 := @Nat.le_of_ble_eq_true (Nat.succ 507100000) 507200000 rfl
   have q190 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q18 q8) (@Iff.refl _) (Q_gap q189)
   have q194 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))))) 7 rfl rfl
   have q197 := fun (q188 : Tropic.Promo q7 true q18 q3) => have q191 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.promo_cmp _ _ _ _ q188) (Tropic.Step.cmp_z _ _ _ _ q190) :); have q192 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q19 4 q3 7 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 7 rfl rfl) q185 q191 q56 :); have q193 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q7 q19 3 q18 7 rfl rfl) _ _
     (Tropic.spot_intro q7 q19 4 q3 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q188) (Tropic.Step.cmp_z _ _ _ _ q190) q22 :); have q195 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 7 rfl rfl) _ _
     (Tropic.spot_intro q7 q19 3 q18 7 rfl rfl) q190 q10 _ (Tropic.Mag.plus _ _ _ _ q192 _ q193) q194 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q195) :)
   let q198 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
   let q199 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q198
   have q200 := Tropic.X.D.lack q7 q18 true q3 q199 (Tropic.X.NF.atom q7 q3) q197
   have q201 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q198 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q202 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q198 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q203 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
   let q204 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q203
   have q205 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q204
   have q206 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q202 q205
   have q207 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q4 q3) (Tropic.X.NF.atom q7 q4) (Tropic.X.NF.atom q7 q3) q206
   have q208 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q209 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q208 q202 q126
   have q211 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q203)
   have q212 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q202 q211
   let q214 : (Hy ℝ) := hintCast (hnatCast (QN 507200000))
   let q215 : (Hy ℝ) := hnatCast (QN 507200000)
   have q216 := Tropic.Op.aliasEq q7 q214 q215 (Cash.NSARules.int_nat (QN 507200000))
   let q217 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q215 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
   have q218 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q217
   have q219 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q218 (@Eq.refl Bool true)
   let q220 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q217
   have q221 := Tropic.X.NF.scale q7 q215 q214 q220 q220 0 1 0 0 (@Eq.refl Bool true) q216 (Tropic.X.NF.atom q7 q215) q219
   have q222 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q223 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q204
   have q224 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q217) q204 q220 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q204 q222 q223
   have q225 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q4 q214) (Tropic.X.NF.atom q7 q4) q221 q224
   have q230 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q18 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q231 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q220
   let q232 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q18 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7)))
   have q233 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q220 q232 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q18 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El q2) (Tropic.X.NF.setup q7)))) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q220 q230 q231
   have q234 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q215 q18) (Tropic.X.NF.atom q7 q215) (Tropic.X.NF.atom q7 q18) q233
   have q235 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q215 q18) (@QN_cast _))
   have q236 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q204 q232
   have q237 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q220 q232 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q217) q204) q204
     (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q204 q232) q224 q236
   have q239 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q203 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q240 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q232
   have q241 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q204 q232 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q203) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q232 q239 q240
   let q246 := Tropic.Op.neg q7 q3
   have q248 := Tropic.X.NF.sub _ q13 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) _ _ (Tropic.Op.negRow q7 q3) rfl (Tropic.X.NF.atom q7 q3) q202
   have q249 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q201 q205
   have q250 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q4 q246) (Tropic.X.NF.atom q7 q4) q248 q249
   have q251 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q208 q201 q126
   have q254 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q201 q211
   have q265 := fun (q1 : ¬q4 ≤ hintCast atomRad) => have q228 := (fun (q226 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q4 q214)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q4 q214) (@Tropic.Step.sign_cover q7 _ q226)) :);
     have q229 := (Tropic.X.D.good _ _ q18 _ _ _ q225 (Classical.byContradiction q228) :); have q238 := (Tropic.X.D.plus _ _ _ _ _ _ q229 (Tropic.X.D.good _ _ q18 _ _ _ q234 q235) q237 :); have q244 := (fun (q187 : ¬Tropic.Cmp q7 q20 q18
     (Tropic.Op.sub q7 q4 q3)) => have q210 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q207 q187) q209 :); have q213 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q200 q201) q210 q212 :);
     have q242 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q213 q238 q241) (Tropic.X.NF.atom q7 q18) q230 :); (@Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q13 q18) (@And.left _ _
     (@Q_large _)) q242 :) :); have q245 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q244) (Tropic.Step.cmp_z _ _ _ _ q190) :); have q247 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q4 q246) true
     (Tropic.Op.maxComp q7 q3 q246 q245) :); have q252 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q250 q247) q251 :); have q258 := (fun (q186 : ¬Tropic.Promo q7 false q18 q3) =>
     have q253 := (Tropic.X.D.lack q7 q18 false q3 q199 (Tropic.X.NF.atom q7 q3) q186 :); have q255 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q253 q252 q254) q238 q241 :); have q256 := (Tropic.X.D.doneNeg _ _ _ _ _ q255
     (Tropic.X.NF.atom q7 q18) q230 :); (@Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q13 q18) (@And.left _ _ (@Q_large _)) q256 :) :); have q259 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q258) :); have q260 := (Tropic.Step.cmp_link _ q20 _ _ q259 (Tropic.Step.cmp_z _ _ _ _ q190) :); have q261 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q3 7 rfl rfl) _ _
     (Tropic.spot_intro q7 q19 0 q8 7 rfl rfl) q185 q260 q56 :); have q262 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q7 q19 3 q18 7 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q3 7 rfl rfl) q259
     (Tropic.Step.cmp_z _ _ _ _ q190) q22 :); have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q18 7 rfl rfl) q190 q10 _ (Tropic.Mag.plus _ _ _ _ q261 _ q262) q194 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q263) :)
   exact Classical.byContradiction q265)

variable {G : Scale} [Deep G]
def dial (G : Scale) [Deep G] (c : Cell) (s : Bit) : Curve G where
  run := effect c s
  mono := effect_mono c s
  mod _ h := effect_mod c s (by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _
                                 have q2 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 510000000 rfl
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := Q 507000000
                                 have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                 have q7 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) (Tropic.Step.one q4) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6)
                                 have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                   Tropic.Step.cost q4 q5) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                 have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                   Tropic.Step.cost q4 q5) }) 1 (Q 510000000) 7 rfl rfl
                                 have q10 := Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.rightMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))
                                 have q11 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h => Tropic.Step.cost q4 q5) })
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                 have q12 := Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q9 q6 q7 _ q10 q11
                                 have q15 := fun (q13 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                   (Tropic.Step.of_zero q4 q5 true q13)
                                 have q16 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                   Tropic.Step.cost q4 q5) }) 2 q5 7 rfl rfl
                                 have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                   Tropic.Step.cost q4 q5) }) 3 (Tropic.Step.cost q4 q5) 7 rfl rfl
                                 have q18 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 (Scale.v G))
                                 have q19 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q16 _ _ q17 (Tropic.Step.cost_lb q4 q5) q15 q18
                                 have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q5 _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))) _ q19
                                 have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q8)) _ q20
                                 have q24 := fun (q1 : ¬Grow (Scale.v G) K 1) => have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) q1 q7 _ q21 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q12 q22) :)
                                 exact Classical.byContradiction q24)) h
  legal := by exact fun I => Plot.app (Plot.app (legal_effect I) (legal_auto c I)) (legal_auto s I)

set_option maxRecDepth 100000 in
theorem legal_dial : Legal (dial G) := by unfold dial; (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1
                                                                 let q6 := internalSpace Dyn
                                                                 have q21 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 510000000 rfl
                                                                 have q22 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q23 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q22 }
                                                                 let q24 := Q 507000000
                                                                 have q25 := @Iff.mp _ (¬Tropic.Cmp q23 q24 (Q 510000000) (Tropic.Step.one q23)) (@Iff.refl _) (Q_gap q21)
                                                                 have q26 := Tropic.Step.cmp_link q23 (Scale.v G) (Q 510000000) (Tropic.Step.one q23) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q25)
                                                                 have q27 := Tropic.spot_intro q23 ({ base := 7, env := Tropic.fork q23 1 (Tropic.fork q23 0 (fun h => Tropic.Step.one q23) fun h => Q 510000000) (Tropic.fork q23 2 (fun h =>
                                                                   q24) fun h => Tropic.Step.cost q23 q24) }) 0 (Tropic.Step.one q23) 7 rfl rfl
                                                                 have q28 := Tropic.spot_intro q23 ({ base := 7, env := Tropic.fork q23 1 (Tropic.fork q23 0 (fun h => Tropic.Step.one q23) fun h => Q 510000000) (Tropic.fork q23 2 (fun h =>
                                                                   q24) fun h => Tropic.Step.cost q23 q24) }) 1 (Q 510000000) 7 rfl rfl
                                                                 have q29 := Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ q27 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.rightMark q23 _ q24 _ (@Tropic.Mag.rootMark q23 _))
                                                                 have q30 := Tropic.checked q23 ({ base := 7, env := Tropic.fork q23 1 (Tropic.fork q23 0 (fun h => Tropic.Step.one q23) fun h => Q 510000000) (Tropic.fork q23 2 (fun h => q24)
                                                                   fun h => Tropic.Step.cost q23 q24) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                 have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q28 q25 q26 _ q29 q30
                                                                 have q34 := fun (q32 : Tropic.Good q23 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q23 true true q24) (Tropic.Op.ltNot q23 (Tropic.Step.zero q23) q24) (@And.left _ _
                                                                   (@Q_large _)) (Tropic.Step.of_zero q23 q24 true q32)
                                                                 have q35 := Tropic.spot_intro q23 ({ base := 7, env := Tropic.fork q23 1 (Tropic.fork q23 0 (fun h => Tropic.Step.one q23) fun h => Q 510000000) (Tropic.fork q23 2 (fun h =>
                                                                   q24) fun h => Tropic.Step.cost q23 q24) }) 2 q24 7 rfl rfl
                                                                 have q36 := Tropic.spot_intro q23 ({ base := 7, env := Tropic.fork q23 1 (Tropic.fork q23 0 (fun h => Tropic.Step.one q23) fun h => Q 510000000) (Tropic.fork q23 2 (fun h =>
                                                                   q24) fun h => Tropic.Step.cost q23 q24) }) 3 (Tropic.Step.cost q23 q24) 7 rfl rfl
                                                                 have q37 := Tropic.Mag.twoMark q23 (Tropic.Mag.join q23 q24 (Scale.v G))
                                                                 have q38 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q23) _ _ q35 _ _ q36 (Tropic.Step.cost_lb q23 q24) q34 q37
                                                                 have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q23 _ _ q24 _ (@Tropic.spot_intro q23 _ 3 _ 7 rfl rfl) (@Tropic.Mag.leftMark q23 _ q24 _
                                                                   (@Tropic.Mag.rootMark q23 _))) _ q38
                                                                 have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q23 _ _ _ (@Tropic.Mag.ofOne q23 _ _ q27)) _ q39
                                                                 have q43 := fun (q20 : ¬Grow (Scale.v G) K 1) => have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q23 _ 2 q24 7 rfl rfl) q20 q26 _ q40
                                                                   (@Tropic.checked q23 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q41) :)
                                                                 have q61 := fun (q56 : NSA.Obj.El Cell) (q57 : NSA.Obj.El Bit) (q58 : NSA.Obj.El (fixed ℝ)) (q59 : Scale.Mod G q58) => effect_mod q56 q57 (Classical.byContradiction q43) q59
                                                                 exact fun (q1 : Probe) => have q63 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El Cell) (q5 : Plot q4) => have q55 := (fun
                                                                   (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El Bit) (q10 : Plot q9) => have q11 := (Plot.app
                                                                   (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q12 := (Plot.app (legal_effect q7) (Plot.app (Plot.asLegal q5 q7) q11) :); have q13 := (Plot.app
                                                                   (@Curve.legal_mk G q7) (Plot.app q12 q10) :); have q15 := (fun (q14 : NSA.Obj.El q7.obj) => effect_mono (q4 (ieval q8 q14)) (q9 q14) :);
                                                                   have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 q15 (@plot_proof q7 _ q15) :); have q46 := (fun (q17 : NSA.Obj.El q7.obj) => fun (q18 : NSA.Obj.El (fixed ℝ))
                                                                   (q19 : Scale.Mod G q18) => effect_mod (q4 (ieval q8 q17)) (q9 q17) (Classical.byContradiction q43) q19 :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ q16 q46
                                                                   (@plot_proof q7 _ q46) :); have q53 := (fun (q48 : NSA.Obj.El q7.obj) => fun (q49 : Probe) => have q50 := (@legal_auto _ _ _ (instAllLegalEl Cell) (q4
                                                                   (ieval q8 q48)) q49 :); have q51 := (@legal_auto _ _ _ (instAllLegalEl Bit) (q9 q48) q49 :); (Plot.app (Plot.app (legal_effect q49) q50) q51 :) :);
                                                                   (@Plot.app _ _ _ _ _ _ _ _ q47 q53 (@plot_proof q7 _ q53) :) :); (@plot_fun q2 (fun i => NSA.Obj.El Bit) (fun i x => Curve G) q6 (Space.hom q6 q6) (fun i =>
                                                                   instLawElInternalSpaceDyn Bit) (fun i x => Curve.instLawHomInternalSpaceDyn) (fun i s =>
                                                                   { run := effect (q4 i) s, mono := effect_mono (q4 i) s, mod := q61 (q4 i) s, legal := dial._proof_2 (q4 i) s }) q55 :) :);
                                                                   (@plot_fun q1 (fun i => NSA.Obj.El Cell) (fun i x => NSA.Obj.El Bit → Curve G) q6 (Space.hom q6 (Space.hom q6 q6)) (fun i => instLawElInternalSpaceDyn Cell) (fun i x =>
                                                                      instLawForallHom) (fun i c s => { run := effect c s, mono := effect_mono c s, mod := q61 c s, legal := dial._proof_2 c s }) q63 :))

theorem dial_rev (c s) : dial G c (rev s) = (dial G c s).flip := by
  unfold dial Curve.flip
  congr 1
  exact funext (effect_flip c s)

theorem dial_tame (c s) : (dial G c s).Tame (peak G) := by
  intro x h; exact effect_mod c s (by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1
                                       let q2 := Scale.v polish
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       let q6 := Tropic.Step.one q5
                                       have q7 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                                       let q8 := Q 507000000
                                       have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 509000000) q6) (@Iff.refl _) (Q_gap q7)
                                       have q10 := Tropic.Step.cmp_link q5 q2 (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                       have q11 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                       have q12 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q11)
                                       let q13 := q2 - Scale.R.val (Scale.res G q2)
                                       let q14 := Tropic.Step.cost q5 q2
                                       have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q16 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q6) fun h => q14)) (Tropic.fork q5 3 (fun h => q2)
                                                                          (Tropic.fork q5 4 (fun h => Q 510000000) fun h => 2))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 2 q2) (Tropic.fork q5 7 (fun h => Scale.R.val
                                         (Scale.res G q2)) fun h => Tropic.Step.cost q5 (Scale.R.val (Scale.res G q2)))) (Tropic.fork q5 9 (fun h => Q 509000000) (Tropic.fork q5 10 (fun h => q8) fun h => Tropic.Step.cost q5 q8))) }
                                       have q17 := Tropic.spot_intro q5 q16 4 (Q 510000000) 11 rfl rfl
                                       have q18 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
                                       have q19 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q18)
                                       have q20 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) 11 rfl rfl
                                       have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) _ _ q17 q12 q10 _ q19 q20
                                       have q23 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.rscale q5 q16 _ _ (@Tropic.spot_intro q5 q16 5 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) 1 2
                                         (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 6 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 5 _ 11 rfl rfl)
                                         (@Tropic.Op.subRow q5 _ q2)))
                                       have q25 := Tropic.spot_intro q5 q16 6 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
                                       have q26 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 509000000))
                                       have q29 := fun (q22 : ¬Tropic.Promo q5 true q6 q2) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) q22 :); have q27 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q25 q26) :);
                                         (Tropic.Lin.finish q5 q16 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                            (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                                            (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q27) 1 (@Tropic.checked q5 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                       have q30 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29)
                                       let q31 := Tropic.Step.two q5
                                       have q32 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q31 _ _ q30 q10)
                                         (@Tropic.Mag.leftMark q5 _ _ _ q18)
                                       have q35 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) _ _
                                         (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) q3 q10 _ q32 (@Tropic.checked q5 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q33) :)
                                       have q36 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q35)
                                       have q37 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q13) (@Iff.refl _) q36
                                       have q39 := Tropic.spot_intro q5 q16 7 (Scale.R.val (Scale.res G q2)) 11 rfl rfl
                                       have q41 := Tropic.spot_intro q5 q16 9 (Q 509000000) 11 rfl rfl
                                       have q44 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl)
                                       have q45 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q44)
                                       have q48 := fun (q46 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q46)
                                       have q53 := fun (q43 : Tropic.Cmp q5 q31 q14 q6) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) q43 q48
                                         (Tropic.Mag.twoMark q5 q8) :); have q50 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q45 _ q49) (@Tropic.checked q5 q16 _ 11 rfl rfl) :);
                                         have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q50 :);
                                         have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) _ _ q41 q9 q10 _ q51 (@Tropic.checked q5 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :)
                                       have q54 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 (Scale.R.val (Scale.res G q2)))
                                       have q55 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q53) q48 q54
                                       have q62 := fun (q60 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                         (Tropic.Step.of_zero q5 q8 true q60)
                                       have q63 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q16 10 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 11 _ 11 rfl rfl) (Tropic.Step.cost_lb q5 q8) q62 q54
                                       have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ q8 _ (@Tropic.spot_intro q5 q16 11 _ 11 rfl rfl) (@Tropic.Mag.leftMark q5 _ q8 _ (@Tropic.Mag.rootMark q5 _))) _ q63
                                       have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ q44) _ q64
                                       have q72 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q29)
                                       have q77 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q44)
                                       have q78 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl)
                                       have q81 := fun (q1 : ¬Grow (Scale.R.val (peak G)) K 1) => have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) _ _
                                         (Tropic.spot_intro q5 q16 10 q8 11 rfl rfl) q1 q10 _ q65 (@Tropic.checked q5 q16 _ 11 rfl rfl) :); have q68 := (fun (q40 : Tropic.Promo q5 true q2 (Scale.R.val (Scale.res G q2))) =>
                                         have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ _ _ (@Tropic.spot_intro q5 q16 8 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ q8 _ (@Tropic.Mag.rootMark q5 _))) _
                                         (@Tropic.Mag.weak q5 q16 _ q31 _ _ q39 _ _ (@Tropic.spot_intro q5 q16 8 _ 11 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_link q5 q31 q2 _ (@Tropic.Step.promo_cmp q5 q2 _ _ q40)
                                         (Tropic.Step.cmp_link _ q31 _ _ q30 q10)) (@Tropic.Mag.twoMark q5 _)) :); have q56 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.weak q5 q16 _ q31 q2 _
                                         (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) _ _ q39 (@Tropic.Step.promo_cmp q5 q2 _ _ q40) (Tropic.Step.cmp_link _ q31 _ _ q30 q10) q54) :); have q57 := (Tropic.Mag.forceMark _ _ _ _ _
                                         (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q42 _ q56) (@Tropic.checked q5 q16 _ 11 rfl rfl) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _
                                         (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q57 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) _ _ q41 q9 q10 _ q58 (@Tropic.checked q5 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q66) :) :); have q74 := (fun
                                         (q38 : ¬Tropic.Promo q5 true q2 q13) => have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q13 11 rfl rfl) q38 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q68) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _
                                         (@Tropic.Lin.ofZero q5 q16 _ q2 _ (@Tropic.Lin.radd q5 q16 q13 _ (@Tropic.spot_intro q5 q16 0 q13 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 7 _ 11 rfl rfl) q2 _
                                         (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q70 :); (Tropic.Lin.finish q5 q16 true q2 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl)
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q71 0 (@Tropic.checked q5 q16 _ 11 rfl rfl) q72 :) :);
                                         have q75 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74) :); have q76 := (Tropic.Step.cmp_link _ q31 _ _ q75 (Tropic.Step.cmp_link _ q31 _ _ q30 q10) :);
                                         have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q77 _ q78) _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q31 q14 _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) q2 _
                                         (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q53) q48 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q16 _ q31 q2 _ (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) q13 _
                                         (Tropic.spot_intro q5 q16 0 q13 11 rfl rfl) q75 (Tropic.Step.cmp_link _ q31 _ _ q30 q10) (@Tropic.Mag.twoMark q5 _))) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q37 q76 _ q79 (@Tropic.checked q5 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :)
                                       exact Classical.byContradiction q81)) h

theorem dial_whole (c s) : (dial G c s).Whole := by
  intro x
  have : ∃ i : ℤˢ, effect c s x = i := by
    unfold effect weigh sign
    rw [show K = (Kz : ℝˢ) from by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                    let q4 := Q 507000000
                                    let q5 : (Hy ℝ) := hintCast (hnatCast (QN 507000000))
                                    let q6 := Tropic.Op.sub q3 q4 q5
                                    have q7 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                      (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q8 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                      (Tropic.X.NF.setup q3) (hnatCast (QN 507000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                                    have q9 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q7 q8
                                    have q10 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hnatCast (QN 507000000)) q4) (Tropic.X.NF.atom q3 (hnatCast (QN 507000000))) (Tropic.X.NF.atom q3 q4) q9
                                    have q11 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q4) (@QN_cast _))
                                    have q12 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))
                                    have q13 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507000000)) (nat_lit 1) (@Cash.Proof.eps
                                      (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q14 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q13 q7 q12
                                    have q15 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q10 q11) q14
                                    have q16 := Tropic.Op.aliasEq q3 q5 (hnatCast (QN 507000000)) (Cash.NSARules.int_nat (QN 507000000))
                                    have q17 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                                      (fixed ℝ)) (Tropic.X.NF.setup q3)))
                                    have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 (@Eq.refl Bool true)
                                    have q19 := Tropic.X.NF.scale q3 (hnatCast (QN 507000000)) q5 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)
                                      (hnatCast (QN 507000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                      (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) 0 1 0 0 (@Eq.refl Bool true) q16
                                      (Tropic.X.NF.atom q3 (hnatCast (QN 507000000))) q18
                                    have q20 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507000000)) (nat_lit 1) (@Cash.Proof.eps
                                      (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q21 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                      (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                                    have q22 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q20 q21
                                    have q23 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q4 q5) (Tropic.X.NF.atom q3 q4) q19 q22
                                    have q24 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q4) (@QN_cast _))
                                    have q25 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q10 q24) q23 q14
                                    have q26 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q15 q23) q25
                                    have q27 := @Iff.mpr _ (Tropic.Good q3 false false q6) (Tropic.Op.eqSub q3 q4 q5) q26
                                    exact Classical.byContradiction (fun (q1 : ¬K = hintCast Kz) => q1 q27)), show clip = (clipZ : ℝˢ) from by 
                                                                                 (set_option backward.isDefEq.respectTransparency false in
                                                                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                  let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                  let q4 := Q 504000000
                                                                                  let q5 : (Hy ℝ) := hintCast (hnatCast (QN 504000000))
                                                                                  let q6 := Tropic.Op.sub q3 q4 q5
                                                                                  have q7 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1)
                                                                                    (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q8 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩)
                                                                                    (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 504000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                                    (Tropic.X.NF.setup q3))))
                                                                                  have q9 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q7 q8
                                                                                  have q10 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hnatCast (QN 504000000)) q4) (Tropic.X.NF.atom q3 (hnatCast (QN 504000000)))
                                                                                    (Tropic.X.NF.atom q3 q4) q9
                                                                                  have q11 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q4) (@QN_cast _))
                                                                                  have q12 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))
                                                                                  have q13 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast
                                                                                    (QN 504000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q14 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q13 q7 q12
                                                                                  have q15 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q10 q11) q14
                                                                                  have q16 := Tropic.Op.aliasEq q3 q5 (hnatCast (QN 504000000)) (Cash.NSARules.int_nat (QN 504000000))
                                                                                  have q17 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast
                                                                                    (QN 504000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                                                                                  have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 (@Eq.refl Bool true)
                                                                                  have q19 := Tropic.X.NF.scale q3 (hnatCast (QN 504000000)) q5 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                                    (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 504000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                                                                                    (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast
                                                                                    (QN 504000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) 0 1 0 0 (@Eq.refl Bool true) q16 (Tropic.X.NF.atom q3
                                                                                    (hnatCast (QN 504000000))) q18
                                                                                  have q20 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast
                                                                                    (QN 504000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q21 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩)
                                                                                    (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                                                                                  have q22 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q20 q21
                                                                                  have q23 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q4 q5) (Tropic.X.NF.atom q3 q4) q19 q22
                                                                                  have q24 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q4) (@QN_cast _))
                                                                                  have q25 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q10 q24) q23 q14
                                                                                  have q26 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q15 q23) q25
                                                                                  have q27 := @Iff.mpr _ (Tropic.Good q3 false false q6) (Tropic.Op.eqSub q3 q4 q5) q26
                                                                                  exact Classical.byContradiction (fun (q1 : ¬clip = hintCast clipZ) => q1 q27))]
    split_ifs <;> (first
                   | (suffices q0 : ∀ (x8 : ℤ), ∀ (capture : ℕ), ∀ (x10 : ℕ), @Exists ℤ (fun (i : ℤ) => @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@HPow.hPow ℝ ℕ ℝ _ (@min ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Int.cast x8)) (Int.cast (Nat.cast capture) * Int.cast (Nat.cast x10))) 2)) (Nat.cast (nat_lit 2) * (Int.cast (Nat.cast capture) * Int.cast (Nat.cast x10)) * Int.cast x8)) (Int.cast i)) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q12 := fixed ℝ
                         let q13 : (Hy ℝ) := hintCast x
                         let q14 : (NSA.Obj.El q12) := hintCast clipZ * hintCast Kz
                         let q15 := min |q13| q14
                         let q16 := q15 ^ 2
                         let q17 := 1 * q16
                         have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q19 := 2 * q14
                         let q20 := q19 * q13
                         have q22 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q15
                         have q23 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q13
                         have q31 := fun (q24 : ShelfModel.Stage) => have q29 := (fun (q25 : ShelfModel.Sample → ℝ) (q26 : Rep q24 q13 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q13 _ q25
                           (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q12 _ q27 (@Transfer.tr_std q24 Type ℝ) :); (Transfer.doneBase q24 _ q28 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℝ) q29 :)
                         have q37 := @instMulHy._proof_1 ℝ Real.instMul (hintCast clipZ) (hintCast Kz)
                         have q38 := @hnatCast._proof_1 ℤ instNatCastInt (QN 504000000)
                         have q43 := @hnatCast._proof_1 ℤ instNatCastInt (QN 507000000)
                         have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q69 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 504000000) q4) => have q67 := (fun
                           (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (QN 507000000) q6) => have q62 := (fun (q8 : NSA.Obj.El (fixed ℤ)) (q9 : Reidx q1) (q10 : ShelfModel.Sample → ℤ) (q11 : Rep q9.stage q8 q10) =>
                           have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℝ 1) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                           (fixed ℤ) _ x _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast x) _ q32 :);
                           have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q13 _ (fun i => Int.cast (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                           (Transfer.doneClose _ _ q31) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (|q13|) _ (fun i => |Int.cast (q2 (q9.run i))|) (@Transfer.Prog.models_empty q9.stage)
                           (Transfer.rep_rewrite _ _ _ q23 _ _ q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 504000000) _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :);
                           have q40 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ clipZ _ (fun i => Nat.cast (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q39) :);
                           have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast clipZ) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (hintCast clipZ) _ (fun i => Int.cast (Nat.cast (q4
                           (q9.run i)))) (@Transfer.Prog.models_empty q9.stage) q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 507000000) _ (fun i => q6 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                           (Rep.reidx q7 q9) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ Kz _ (fun i => Nat.cast (q6 (q9.run i))) (@Transfer.Prog.models_empty q9.stage)
                           (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q44) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast Kz) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _
                           (hintCast Kz) _ (fun i => Int.cast (Nat.cast (q6 (q9.run i)))) q42 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q14 _ (fun i => Int.cast (Nat.cast (q4 (q9.run i))) * Int.cast (Nat.cast (q6
                           (q9.run i)))) q36 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q47) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℝ Real.instMin (|q13|) q14) _ q48 :); have q50 := (Transfer.Prog.models_push _
                           (fun ρ => ℝ) q12 _ q15 _ (fun i => min |Int.cast (q2 (q9.run i))| (Int.cast (Nat.cast (q4 (q9.run i))) * Int.cast (Nat.cast (q6 (q9.run i))))) (@Transfer.Prog.models_empty q9.stage) q49 :);
                           have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q16 _ ((fun i => min |Int.cast (q2 (q9.run i))| (Int.cast (Nat.cast (q4 (q9.run i))) * Int.cast (Nat.cast (q6
                           (q9.run i)))) ^ 2 : (ShelfModel.Sample → ℝ)) :) q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q50) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 1 q16) _ q51 :);
                           have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q17 _ ((fun i => 1 * min |Int.cast (q2 (q9.run i))| (Int.cast (Nat.cast (q4 (q9.run i))) * Int.cast (Nat.cast (q6
                           (q9.run i)))) ^ 2 : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q9.stage) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q14) _
                           (@Transfer.Prog.models_push _ _ _ q12 _ q14 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std _ ℝ _))
                           (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q47)) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q19 _ (fun i => Nat.cast 2 * (Int.cast (Nat.cast (q4 (q9.run i))) * Int.cast (Nat.cast (q6
                           (q9.run i))))) (@Transfer.Prog.models_empty q9.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q13 _ (fun i => Int.cast (q2 (q9.run i))) q55 q33 :);
                           have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q19 q13) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q20 _ (fun i => Nat.cast 2 * (Int.cast (Nat.cast (q4
                           (q9.run i))) * Int.cast (Nat.cast (q6 (q9.run i)))) * Int.cast (q2 (q9.run i))) q53 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q17 q20) _ q58 :);
                           have q60 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q8 _ q10 (@Transfer.Prog.models_empty q9.stage) q11 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@hintCast._proof_1 ℝ Real.instIntCast q8) _ q60 :); (Transfer.tr_eq _ _ _ (hintCast q8) _ _ q59 q61 :) :); have q63 := (@Transfer.tr_ex q1 (fixed ℤ) (fun i => ℤ) (fun i => q17 + q20 = hintCast i) (fun
                           (i : ShelfModel.Sample) => fun (x33 : ℤ) => @Eq ℝ (1 * min |Int.cast (q2 i)| (Int.cast (Nat.cast (q4 i)) * Int.cast (Nat.cast (q6 i))) ^ 2 + Nat.cast 2 * (Int.cast (Nat.cast (q4 i)) * Int.cast (Nat.cast
                           (q6 i))) * Int.cast (q2 i)) (Int.cast x33) :) (@Transfer.tr_std q1 Type ℤ) q62 :); have q65 := (fun (q64 : ShelfModel.Sample) => q0 (q2 q64) (q4 q64) (q6 q64) :); (Transfer.doneBase q1 _
                           (Transfer.finish _ _ q63 q65) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q69 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q71 :)
                         exact Transfer.doneClose _ _ q73); clear x; intro x capture capture)
                   | (suffices q0 : ∀ (x8 : ℤ), ∀ (capture : ℕ), ∀ (x10 : ℕ), @Exists ℤ (fun (i : ℤ) => @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (-1) (@HPow.hPow ℝ ℕ ℝ _ (@min ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Int.cast x8)) (Int.cast (Nat.cast capture) * Int.cast (Nat.cast x10))) 2)) (Nat.cast (nat_lit 2) * (Int.cast (Nat.cast capture) * Int.cast (Nat.cast x10)) * Int.cast x8)) (Int.cast i)) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q12 := fixed ℝ
                         let q13 : (Hy ℝ) := hintCast x
                         let q14 : (NSA.Obj.El q12) := hintCast clipZ * hintCast Kz
                         let q15 := min |q13| q14
                         let q16 := q15 ^ 2
                         let q17 := -1 * q16
                         have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q19 := 2 * q14
                         let q20 := q19 * q13
                         have q24 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q15
                         have q25 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q13
                         have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q26 q13 q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q13 _ q27
                           (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q12 _ q29 (@Transfer.tr_std q26 Type ℝ) :); (Transfer.doneBase q26 _ q30 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℝ) q31 :)
                         have q39 := @instMulHy._proof_1 ℝ Real.instMul (hintCast clipZ) (hintCast Kz)
                         have q40 := @hnatCast._proof_1 ℤ instNatCastInt (QN 504000000)
                         have q45 := @hnatCast._proof_1 ℤ instNatCastInt (QN 507000000)
                         have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q71 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 504000000) q4) => have q69 := (fun
                           (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (QN 507000000) q6) => have q64 := (fun (q8 : NSA.Obj.El (fixed ℤ)) (q9 : Reidx q1) (q10 : ShelfModel.Sample → ℤ) (q11 : Rep q9.stage q8 q10) =>
                           have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℝ 1) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@instNegHy._proof_1 ℝ Real.instNeg 1) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (-1) _ (fun i => -1) (@Transfer.Prog.models_empty q9.stage) q22 :);
                           have q34 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@hintCast._proof_1 ℝ Real.instIntCast x) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q13 _ (fun i => Int.cast (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q35 :);
                           have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (|q13|) _ (fun i => |Int.cast (q2 (q9.run i))|)
                           (@Transfer.Prog.models_empty q9.stage) (Transfer.rep_rewrite _ _ _ q25 _ _ q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 504000000) _ (fun i => q4 (q9.run i))
                           (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ clipZ _ (fun i => Nat.cast (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage)
                           (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q41) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast clipZ) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _
                           (hintCast clipZ) _ (fun i => Int.cast (Nat.cast (q4 (q9.run i)))) (@Transfer.Prog.models_empty q9.stage) q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 507000000) _ (fun i => q6
                           (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q7 q9) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ Kz _ (fun i => Nat.cast (q6 (q9.run i)))
                           (@Transfer.Prog.models_empty q9.stage) (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q46) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast Kz) _ q47 :);
                           have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (hintCast Kz) _ (fun i => Int.cast (Nat.cast (q6 (q9.run i)))) q44 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q14 _ (fun i =>
                           Int.cast (Nat.cast (q4 (q9.run i))) * Int.cast (Nat.cast (q6 (q9.run i)))) q38 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q49) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℝ Real.instMin
                           (|q13|) q14) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q15 _ (fun i => min |Int.cast (q2 (q9.run i))| (Int.cast (Nat.cast (q4 (q9.run i))) * Int.cast (Nat.cast (q6 (q9.run i)))))
                           (@Transfer.Prog.models_empty q9.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q16 _ ((fun i => min |Int.cast (q2 (q9.run i))| (Int.cast (Nat.cast (q4 (q9.run i))) * Int.cast (Nat.cast
                           (q6 (q9.run i)))) ^ 2 : (ShelfModel.Sample → ℝ)) :) q23 (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q52) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (-1) q16) _ q53 :);
                           have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q17 _ ((fun i => -1 * min |Int.cast (q2 (q9.run i))| (Int.cast (Nat.cast (q4 (q9.run i))) * Int.cast (Nat.cast (q6
                           (q9.run i)))) ^ 2 : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q9.stage) q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q14) _
                           (@Transfer.Prog.models_push _ _ _ q12 _ q14 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std _ ℝ _))
                           (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q49)) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q19 _ (fun i => Nat.cast 2 * (Int.cast (Nat.cast (q4 (q9.run i))) * Int.cast (Nat.cast (q6
                           (q9.run i))))) (@Transfer.Prog.models_empty q9.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q13 _ (fun i => Int.cast (q2 (q9.run i))) q57 q35 :);
                           have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q19 q13) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q20 _ (fun i => Nat.cast 2 * (Int.cast (Nat.cast (q4
                           (q9.run i))) * Int.cast (Nat.cast (q6 (q9.run i)))) * Int.cast (q2 (q9.run i))) q55 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q17 q20) _ q60 :);
                           have q62 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q8 _ q10 (@Transfer.Prog.models_empty q9.stage) q11 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@hintCast._proof_1 ℝ Real.instIntCast q8) _ q62 :); (Transfer.tr_eq _ _ _ (hintCast q8) _ _ q61 q63 :) :); have q65 := (@Transfer.tr_ex q1 (fixed ℤ) (fun i => ℤ) (fun i => q17 + q20 = hintCast i) (fun
                           (i : ShelfModel.Sample) => fun (x33 : ℤ) => @Eq ℝ (-1 * min |Int.cast (q2 i)| (Int.cast (Nat.cast (q4 i)) * Int.cast (Nat.cast (q6 i))) ^ 2 + Nat.cast 2 * (Int.cast (Nat.cast (q4 i)) * Int.cast (Nat.cast
                           (q6 i))) * Int.cast (q2 i)) (Int.cast x33) :) (@Transfer.tr_std q1 Type ℤ) q64 :); have q67 := (fun (q66 : ShelfModel.Sample) => q0 (q2 q66) (q4 q66) (q6 q66) :); (Transfer.doneBase q1 _
                           (Transfer.finish _ _ q65 q67) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q73 :)
                         exact Transfer.doneClose _ _ q75); clear x; intro x capture capture)
                   | (suffices q0 : ∀ (capture : ℕ), ∀ (x8 : @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (capture + capture) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))), ∀ (x9 : ℤ), @Exists ℤ (fun (i : ℤ) => @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Int.cast (Nat.cast x8.val - Nat.cast capture))) (Int.cast x9)) (Int.cast i)) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q4 := cap + cap + 1
                         let q23 : (Hy ℝ) := hintCast (val c)
                         have q24 := @instMulHy._proof_1 ℝ Real.instMul (|q23|) (hintCast x)
                         have q25 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q23
                         have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q26 q23 q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q23 _ q27
                           (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q29 (@Transfer.tr_std q26 Type ℝ) :); (Transfer.doneBase q26 _ q30 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℝ) q31 :)
                         have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 503600000) q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _
                           (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                           (cap + cap) _ (fun i => q2 i + q2 i) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :);
                           have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (cap + cap) 1) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 i + q2 i + 1)
                           (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q1 ℕ 1) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@instAddHy._proof_1 ℕ instAddNat q4 1) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q4 + 1) _ (fun i => q2 i + q2 i + 1 + 1) (@Transfer.Prog.models_empty q1) q11 :);
                           have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q55 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Fin (q2 (q14.run i) + q2 (q14.run i) + 1 + 1))
                           (q16 : Rep q14.stage c q15) => have q53 := (fun (q17 : ShelfModel.Sample → ℤ) (q18 : Rep q14.stage x q17) => have q48 := (fun (q19 : NSA.Obj.El (fixed ℤ)) (q20 : Reidx q14.stage) (q21 : ShelfModel.Sample → ℤ)
                           (q22 : Rep q20.stage q19 q21) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ (fun i => q2 (q14.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
                           (Rep.reidx q3 q14) q20) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.2 + ρ.2 + 1 + 1)) Cell _ c _ (fun i => q15 (q20.run i)) q34 (@Rep.reidx _ _ _ c q15 q16 q20) :);
                           have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (val._proof_1 c) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (val c) _ (fun i => Nat.cast (q15 (q20.run i)).val - Nat.cast (q2 (q14.run
                           (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (val c)) _ q37 :); have q39 := (Transfer.Prog.models_push _
                           (fun ρ => ℝ) (fixed ℝ) _ q23 _ (fun i => Int.cast (Nat.cast (q15 (q20.run i)).val - Nat.cast (q2 (q14.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q38 :);
                           have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|q23|) _ (fun i => |Int.cast (Nat.cast (q15
                           (q20.run i)).val - Nat.cast (q2 (q14.run (q20.run i))))|) (@Transfer.Prog.models_empty q20.stage) (Transfer.rep_rewrite _ _ _ q25 _ _ q40) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _
                           (fun i => q17 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q18 q20) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast x) _ q42 :);
                           have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast x) _ (fun i => Int.cast (q17 (q20.run i))) q41 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q19 _ q21
                           (@Transfer.Prog.models_empty q20.stage) q22 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q19) _ q45 :); (Transfer.tr_eq _ _ _ (hintCast q19) _ _
                           (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q44) q46 :) :); have q49 := (@Transfer.tr_ex q14.stage (fixed ℤ) (fun i => ℤ) (fun i => |q23| * hintCast x = hintCast i) (fun (i : ShelfModel.Sample) (i_1 : ℤ) => HMul.hMul
                           (α := ℝ) |Int.cast (HSub.hSub (α := ℤ) (Nat.cast (q15 i).val) (Nat.cast (q2 (q14.run i))))| (Int.cast (q17 i)) = Int.cast i_1) (@Transfer.tr_std q14.stage Type ℤ) q48 :); have q51 := (fun
                           (q50 : ShelfModel.Sample) => q0 (q2 (q14.run q50)) (q15 q50) (q17 q50) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q49 q51) :) :); (Transfer.dischargeFixed _ _ _ _ _
                           (@Transfer.tr_std q14.stage Type ℤ) q53 :) :); (Transfer.discharge _ _ Cell _ _ q13 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q56 :)
                         exact Transfer.doneClose _ _ q58); rename_i qc0; clear c x qc0; intro capture c x)) <;> norm_cast <;> exact ⟨_,rfl⟩
  change ↑(hfloor (effect c s x)) = effect c s x
  obtain ⟨i,h⟩ := this
  rw [h]
  (suffices q0 : ∀ (i : ℤ), Eq (α := ℝ) (Int.cast (Int.floor (α := ℝ) (Int.cast i))) (Int.cast i) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @hintCast._proof_1 ℝ Real.instIntCast (hfloor (hintCast i))
      have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 i q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast i) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast i) _ (fun i => Int.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 (hintCast i)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor (hintCast i)) _ (fun
        (i : ShelfModel.Sample) => Int.floor (α := ℝ) (Int.cast (q2 i))) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.tr_eq _ _ (hintCast (hfloor (hintCast i))) (hintCast i) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q9) q6 :); have q12 := (Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) => q0 (q2 q11)) :); (Transfer.doneBase q1 _ q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q13 :)
      exact Transfer.doneClose _ _ q15); clear i h; intro i); simp

def side (c : Cell) (s : Bit) : Bit :=
  if c ≠ variance ∧ val c < 0 then rev s else s

theorem legal_side : Legal side := by unfold side; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_ite (Plot.app (Plot.app (legal_and J_1) (Plot.app (legal_not J_1) (Plot.app (Plot.app (Plot.app
                                        (legal_internal_eq J_1) (legal_auto Cell J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto variance J_1)))) (Transfer.Prog.plot_readProp
                                        ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1)
                                        (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (ρ.2 + ρ.2 + 1 + 1)) (fun ρ => ℤ) (fun ρ => ↑↑ρ.2 - ↑ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + ρ.2 + 1 + 1))
                                        (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 503600000)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))
                                        (legal_auto 0 J_1)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Bool) (fun ρ => Bool) (fun ρ => !ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Bool)
                                        (legal_auto Transfer.Prog.empty J_1) ‹Plot x_1›)) ‹Plot x_1›

theorem side_rev (c s) : side c (rev s) = rev (side c s) := by
  unfold side; split <;> rfl

@[simp] theorem side_variance (s) : side variance s = s := by simp [side]

end OAI.NumberTheory.RankCircuits.XTR.Player
