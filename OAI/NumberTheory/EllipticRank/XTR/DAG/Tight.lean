-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Vertical
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Join
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope
public import OAI.NumberTheory.RankCircuits.HX.Leak

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

/-- Nonnegative version. -/
def toll (x : V.Sector) := max (v.slack x) 0

theorem legal_toll : Legal v.toll := by unfold toll; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_max J) (Plot.app (v.legal_slack J) ‹Plot x›)) (legal_auto 0 J)
theorem toll_nonneg (x) : 0 ≤ v.toll x := le_max_right ..

set_option maxHeartbeats 4000000 in
theorem toll_comp (x y) :
    v.toll (x ⊓ y) + v.toll (x ⊔ y) ≤ₐ[H.res G.v] v.toll x + v.toll y := by
  unfold toll; (set_option backward.isDefEq.respectTransparency false in
                let q2 := v.toBand
                let q3 := max (q2.slack (x ⊓ y)) 0
                let q4 := max (q2.slack (x ⊔ y)) 0
                let q5 := q3 + q4
                let q6 := max (q2.slack x) 0 + max (q2.slack y) 0
                have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                let q10 := Tropic.Step.one q9
                let q11 := Scale.R.val (Scale.res H (Scale.v G))
                let q12 := Scale.v G - q11
                have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                let q14 := Scale.R.val (q2.slack (x ⊓ y))
                let q15 := @Scale.R.val H 0
                let q16 := max q14 q15
                let q17 := Tropic.Op.sub q9 q16 q14
                let q18 := Scale.R.val (q2.slack (x ⊔ y))
                let q19 := max q18 q15
                let q20 := Tropic.Op.sub q9 q19 q18
                let q21 := Scale.R.val q3 + Scale.R.val q4
                let q22 := max (Scale.R.val (q2.slack x)) q15
                let q23 := max (Scale.R.val (q2.slack y)) q15
                let q24 := Scale.R.val q5 - Scale.R.val q6
                let q25 := q5 - q6
                let q26 := max (Scale.R.val q25) q15
                let q27 := Tropic.Step.zero q9
                let q28 := Tropic.Op.sub q9 q26 q27
                let q29 := Tropic.Op.sub q9 q19 q27
                let q30 := min q18 q15
                let q31 := Tropic.Step.cost q9 q11
                let q32 := min q14 q15
                let q33 : (Tropic.Basis q9) := { base := 45, env := Tropic.fork q9 18 (Tropic.fork q9 8 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q10) (Tropic.fork q9 2 (fun h => q11) fun h => Scale.v G))
                                                   (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => 2) fun h => Tropic.Op.sub q9 2 (Scale.v G)) (Tropic.fork q9 6 (fun h => q17) (Tropic.fork q9 7 (fun h => q14) fun h => q16))))
                                                   (Tropic.fork q9 13 (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => q20) fun h => q18) (Tropic.fork q9 11 (fun h => q19) (Tropic.fork q9 12 (fun h => q21) fun h => Tropic.Op.sub q9 q22
                                                   (Scale.R.val (q2.slack x))))) (Tropic.fork q9 15 (Tropic.fork q9 14 (fun h => Scale.R.val (q2.slack x)) fun h => q22) (Tropic.fork q9 16 (fun h => Tropic.Op.sub q9 q23 (Scale.R.val
                                                   (q2.slack y))) (Tropic.fork q9 17 (fun h => Scale.R.val (q2.slack y)) fun h => q23))))) (Tropic.fork q9 27 (Tropic.fork q9 22 (Tropic.fork q9 20 (Tropic.fork q9 19 (fun h => Scale.R.val
                  (max (q2.slack x) 0) + Scale.R.val (max (q2.slack y) 0)) fun h => q24) (Tropic.fork q9 21 (fun h => Tropic.Op.sub q9 q26 q24) fun h => q26)) (Tropic.fork q9 24 (Tropic.fork q9 23 (fun h => q28) fun h => q27)
                  (Tropic.fork q9 25 (fun h => q14 + q18) (Tropic.fork q9 26 (fun h => Scale.R.val (q2.slack x) + Scale.R.val (q2.slack y)) fun h => Tropic.Op.sub q9 (q14 + q18) (Scale.R.val (q2.slack x) + Scale.R.val (q2.slack y))))))
                  (Tropic.fork q9 32 (Tropic.fork q9 29 (Tropic.fork q9 28 (fun h => q29) fun h => Tropic.Op.sub q9 q18 q30) (Tropic.fork q9 30 (fun h => q30) (Tropic.fork q9 31 (fun h => q31) fun h => Tropic.Step.cost q9 (Scale.v G))))
                  (Tropic.fork q9 34 (Tropic.fork q9 33 (fun h => Tropic.Op.sub q9 q16 q27) fun h => Tropic.Op.sub q9 q22 q27) (Tropic.fork q9 35 (fun h => Tropic.Op.sub q9 q23 q27) (Tropic.fork q9 36 (fun h => Tropic.Op.sub q9 q14 q32)
                  fun h => q32))))) }
                have q34 := Tropic.spot_intro q9 q33 3 (Scale.v G) 45 rfl rfl
                have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) _ _ q34 (Tropic.Op.subRow q9 (Scale.v G) q11)
                have q36 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q33 4 2 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) _ _ (Tropic.Op.castRow q9 2)
                have q37 := Tropic.spot_intro q9 q33 5 (Tropic.Op.sub q9 2 (Scale.v G)) 45 rfl rfl
                have q38 := Tropic.Lin.radd _ _ _ _ q37 _ _ q34 _ _ (Tropic.spot_intro q9 q33 4 2 45 rfl rfl) (Tropic.Op.subRow q9 2 (Scale.v G))
                have q39 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38)
                let q43 := Tropic.Step.two q9
                have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 33 _ 45 rfl rfl) q27 _ (@Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q16 _ (@Tropic.spot_intro q9 q33 8 q16 45 rfl rfl)
                  (@Tropic.Op.subRow q9 q16 q27)) _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 36 _ 45 rfl rfl) q32 _ (Tropic.spot_intro q9 q33 37 q32 45 rfl rfl) q14 _
                  (@Tropic.spot_intro q9 q33 7 q14 45 rfl rfl) (@Tropic.Op.subRow q9 q14 q32)))
                have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q17 _ (Tropic.spot_intro q9 q33 6 q17 45 rfl rfl) q14 _ (@Tropic.spot_intro q9 q33 7 q14 45 rfl rfl) q16 _
                  (@Tropic.spot_intro q9 q33 8 q16 45 rfl rfl) (@Tropic.Op.subRow q9 q16 q14))) _ q45
                have q47 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q27)
                have q48 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q47
                have q49 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) q48
                have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q33 8 q16 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 11 q19 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q21 45 rfl rfl) rfl
                have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 13 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 14 _ 45 rfl rfl) q22 _
                  (@Tropic.spot_intro q9 q33 15 q22 45 rfl rfl) (@Tropic.Op.subRow q9 q22 _))) _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 16 _ 45 rfl rfl) _ _
                  (@Tropic.spot_intro q9 q33 17 _ 45 rfl rfl) q23 _ (@Tropic.spot_intro q9 q33 18 q23 45 rfl rfl) (@Tropic.Op.subRow q9 q23 _)))
                have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.radd q9 q33 q17 _ (Tropic.spot_intro q9 q33 6 q17 45 rfl rfl) q14 _ (@Tropic.spot_intro q9 q33 7 q14 45 rfl rfl) q16 _
                  (@Tropic.spot_intro q9 q33 8 q16 45 rfl rfl) (@Tropic.Op.subRow q9 q16 q14)) _ (@Tropic.Lin.radd q9 q33 q29 _ (@Tropic.spot_intro q9 q33 28 q29 45 rfl rfl) q27 _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q19 _
                  (@Tropic.spot_intro q9 q33 11 q19 45 rfl rfl) (@Tropic.Op.subRow q9 q19 q27))) _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)
                have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q22 _ (@Tropic.spot_intro q9 q33 15 q22 45 rfl rfl) q23 _ (@Tropic.spot_intro q9 q33 18 q23 45 rfl rfl) _ _
                  (@Tropic.spot_intro q9 q33 19 _ 45 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q24 _ (Tropic.spot_intro q9 q33 20 q24 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 19 _ 45 rfl rfl) q21 _
                  (Tropic.spot_intro q9 q33 12 q21 45 rfl rfl) (@Tropic.Op.subRow q9 q21 _)))
                have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q14 _ (@Tropic.spot_intro q9 q33 7 q14 45 rfl rfl) q18 _ (@Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) _ _
                  (@Tropic.spot_intro q9 q33 25 _ 45 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 14 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 17 _ 45 rfl rfl) _ _
                  (@Tropic.spot_intro q9 q33 26 _ 45 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 27 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 26 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 25 _ 45 rfl rfl)
                  (@Tropic.Op.subRow q9 _ _)))
                have q56 := Tropic.Lin.rzPlus _ _ _ q53 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55)
                have q57 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q47
                have q58 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q56) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) q57
                have q65 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 29 _ 45 rfl rfl) q30 _ (Tropic.spot_intro q9 q33 30 q30 45 rfl rfl) q18 _
                  (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) (@Tropic.Op.subRow q9 q18 q30)))
                have q67 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q9 q33 29 _ 45 rfl rfl) (Tropic.Op.minX q9 q18 q27)
                have q70 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q33 28 q29 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 11 q19 45 rfl rfl) (Tropic.Op.subRow q9 q19 q27)
                have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q20 _ (Tropic.spot_intro q9 q33 9 q20 45 rfl rfl) q18 _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q19 _
                  (Tropic.spot_intro q9 q33 11 q19 45 rfl rfl) (@Tropic.Op.subRow q9 q19 q18))) _ q70
                have q72 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q47
                have q73 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q71) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) q72
                have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q33 6 q17 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 7 q14 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 8 q16 45 rfl rfl) (Tropic.Op.subRow q9 q16 q14)
                have q77 := Tropic.Lin.rzPlus _ _ _ q76 _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.radd q9 q33 q20 _ (Tropic.spot_intro q9 q33 9 q20 45 rfl rfl) q18 _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q19 _
                  (Tropic.spot_intro q9 q33 11 q19 45 rfl rfl) (@Tropic.Op.subRow q9 q19 q18)) _ q51)
                have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 16 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 17 _ 45 rfl rfl) q23 _
                  (@Tropic.spot_intro q9 q33 18 q23 45 rfl rfl) (@Tropic.Op.subRow q9 q23 _))) _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q22 _ (@Tropic.spot_intro q9 q33 15 q22 45 rfl rfl) q23 _
                  (@Tropic.spot_intro q9 q33 18 q23 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 19 _ 45 rfl rfl) rfl))
                have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 13 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 14 _ 45 rfl rfl) q22 _
                  (@Tropic.spot_intro q9 q33 15 q22 45 rfl rfl) (@Tropic.Op.subRow q9 q22 _))) _ q78
                have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 21 _ 45 rfl rfl) q24 _ (Tropic.spot_intro q9 q33 20 q24 45 rfl rfl) q26 _ (@Tropic.spot_intro q9 q33 22 q26 45 rfl rfl)
                  (@Tropic.Op.subRow q9 q26 q24)) _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q28 _ (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) q27 _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q26 _
                  (@Tropic.spot_intro q9 q33 22 q26 45 rfl rfl) (@Tropic.Op.subRow q9 q26 q27)))
                have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q24 _ (Tropic.spot_intro q9 q33 20 q24 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 19 _ 45 rfl rfl) q21 _
                  (Tropic.spot_intro q9 q33 12 q21 45 rfl rfl) (@Tropic.Op.subRow q9 q21 _))) _ q80
                have q82 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q77 _ q79) _ (Tropic.Lin.rzPlus _ _ _ q81 _ q55)
                have q83 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q27)
                have q84 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q83
                have q85 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q82) (Tropic.Pack.spot (Nat.pow 45 24)) q84
                have q89 := Tropic.Lin.ofGood _ _ true q28 false _ _ (@Tropic.spot_intro q9 q33 13 _ 45 rfl rfl) (Tropic.Op.maxX q9 (Scale.R.val (q2.slack x)) q27)
                have q90 := Tropic.Lin.ofGood _ _ true q28 false _ _ (@Tropic.spot_intro q9 q33 16 _ 45 rfl rfl) (Tropic.Op.maxX q9 (Scale.R.val (q2.slack y)) q27)
                have q91 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 13)) q89 (Tropic.Pack.spot (Nat.pow 45 16)) q90
                have q94 := Tropic.Lin.ofZero _ _ false q26 _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q28 _ (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) q27 _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q26 _
                  (Tropic.spot_intro q9 q33 22 q26 45 rfl rfl) (@Tropic.Op.subRow q9 q26 q27)))
                have q95 := Tropic.Lin.ofGood _ _ false q26 false _ _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) rfl
                have q101 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v H) q10 q12) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) (@fine G H κ C κ₂ E D V O v))
                have q109 := Tropic.spot_intro q9 q33 27 (Tropic.Op.sub q9 (q14 + q18) (Scale.R.val (q2.slack x) + Scale.R.val (q2.slack y))) 45 rfl rfl
                have q110 := @Iff.mp (Scale.R.val (q2.slack (x ⊓ y) + q2.slack (x ⊔ y)) ≤ Scale.R.val (q2.slack x + q2.slack y)) (Tropic.Good q9 true true (Tropic.Op.sub q9 (q14 + q18) (Scale.R.val (q2.slack x) + Scale.R.val (q2.slack y))))
                  (@Tropic.Op.leSub q9 _ _) (@Iff.mp _ _ (@RTrop.le H _ _) (@Band.sl_inf_sup H κ₂ E G V q2 x y))
                have q136 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl)
                have q137 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q136)
                have q140 := fun (q138 : Tropic.Good q9 false false q31) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q138)
                have q149 := Tropic.spot_intro q9 q33 32 (Tropic.Step.cost q9 (Scale.v G)) 45 rfl rfl
                have q150 := Tropic.Mag.marked _ _ _ _ _ q149 (Tropic.Mag.rootMark q9 (Scale.v G))
                have q152 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 2 (Scale.v G))) (Tropic.Op.leSub q9 2 (Scale.v G)) (Scale.two_le G)
                have q156 := fun (q151 : ¬Tropic.Promo q9 true q10 (Scale.v G)) => have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q34 q151) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q37 q152) :); have q154 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q33 _ q10 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38)) _ q153 :);
                  (Tropic.Lin.finish q9 q33 true q10 true (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 45 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 45 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))))) q154 1 (@Tropic.checked q9 q33 _ 45 rfl rfl)
                     (Tropic.Step.pos_one q9) :)
                have q157 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q156)
                have q158 := Tropic.Step.cmp_link _ q43 _ _ q157 (Tropic.Step.cmp_z _ _ _ _ q101)
                have q159 := Tropic.Mag.weak _ _ _ q43 _ _ q34 _ _ q149 (Tropic.Step.cost_lb q9 (Scale.v G)) q158 (Tropic.Mag.twoMark q9 (Scale.v G))
                have q174 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q136)
                have q175 := Tropic.Mag.scaleLB _ _ (Scale.v H) _ _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl)
                have q191 := Tropic.Lin.ofGood _ _ true q24 false _ _ (@Tropic.spot_intro q9 q33 13 _ 45 rfl rfl) (Tropic.Op.maxX q9 (Scale.R.val (q2.slack x)) q27)
                have q193 := Tropic.Lin.ofGood _ _ true q24 false _ _ (@Tropic.spot_intro q9 q33 16 _ 45 rfl rfl) (Tropic.Op.maxX q9 (Scale.R.val (q2.slack y)) q27)
                have q194 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 16)) q193 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q109 q110)
                have q202 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q9 q33 36 _ 45 rfl rfl) (Tropic.Op.minX q9 q14 q27)
                have q235 := Tropic.checked q9 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 29)) (Tropic.Pack.spot (Nat.pow 45 30))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 45 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 30)) (Tropic.Pack.spot (Nat.pow 45 29)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 10)) 1))) 45 rfl rfl
                have q277 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 33 _ 45 rfl rfl) q27 _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q16 _
                  (Tropic.spot_intro q9 q33 8 q16 45 rfl rfl) (@Tropic.Op.subRow q9 q16 q27)) _ (@Tropic.Lin.radd q9 q33 q20 _ (Tropic.spot_intro q9 q33 9 q20 45 rfl rfl) q18 _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q19 _
                  (Tropic.spot_intro q9 q33 11 q19 45 rfl rfl) (@Tropic.Op.subRow q9 q19 q18))) _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)
                have q278 := Tropic.Lin.rzPlus _ _ _ q277 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55)
                have q279 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q278) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) q57
                have q283 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q47
                have q289 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 33 _ 45 rfl rfl) q27 _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q16 _
                  (Tropic.spot_intro q9 q33 8 q16 45 rfl rfl) (@Tropic.Op.subRow q9 q16 q27)) _ q51)
                have q290 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q47
                have q291 := Tropic.Lin.plus _ _ _ _ _ q289 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) q290
                have q296 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 34 _ 45 rfl rfl) q27 _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q22 _
                  (Tropic.spot_intro q9 q33 15 q22 45 rfl rfl) (@Tropic.Op.subRow q9 q22 q27)))
                have q297 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q83
                have q298 := Tropic.Lin.ofGood _ _ true q22 false _ _ (@Tropic.spot_intro q9 q33 34 _ 45 rfl rfl) (Tropic.Op.maxY q9 (Scale.R.val (q2.slack x)) q27)
                have q299 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 24)) q297 (Tropic.Pack.spot (Nat.pow 45 34)) q298
                have q301 := fun (q295 : ¬Tropic.Good q9 true false q22) => Tropic.Lin.finish q9 q33 true q22 false (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.spot_intro q9 q33 15 q22 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 34)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 24))
                  (Tropic.Pack.spot (Nat.pow 45 34)))) (Tropic.Lin.plus _ _ _ _ _ q296 _ q299) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q295
                have q302 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q9 q33 15 q22 45 rfl rfl) (Classical.byContradiction q301)
                have q304 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 35 _ 45 rfl rfl) q27 _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q23 _
                  (Tropic.spot_intro q9 q33 18 q23 45 rfl rfl) (@Tropic.Op.subRow q9 q23 q27)))
                have q305 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q83
                have q306 := Tropic.Lin.ofGood _ _ true q23 false _ _ (@Tropic.spot_intro q9 q33 35 _ 45 rfl rfl) (Tropic.Op.maxY q9 (Scale.R.val (q2.slack y)) q27)
                have q307 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 24)) q305 (Tropic.Pack.spot (Nat.pow 45 35)) q306
                have q309 := fun (q303 : ¬Tropic.Good q9 true false q23) => Tropic.Lin.finish q9 q33 true q23 false (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.spot_intro q9 q33 18 q23 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 24))
                  (Tropic.Pack.spot (Nat.pow 45 35)))) (Tropic.Lin.plus _ _ _ _ _ q304 _ q307) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q303
                have q310 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q9 q33 18 q23 45 rfl rfl) (Classical.byContradiction q309)
                have q311 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 15)) q302 (Tropic.Pack.spot (Nat.pow 45 18)) q310
                have q330 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 36 _ 45 rfl rfl) q32 _ (Tropic.spot_intro q9 q33 37 q32 45 rfl rfl) q14 _
                  (Tropic.spot_intro q9 q33 7 q14 45 rfl rfl) (@Tropic.Op.subRow q9 q14 q32)))
                have q332 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q9 q33 36 _ 45 rfl rfl) (Tropic.Op.minX q9 q14 q27)
                have q336 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.rzNeg q9 q33 _ q76) _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 33 _ 45 rfl rfl) q27 _
                  (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q16 _ (Tropic.spot_intro q9 q33 8 q16 45 rfl rfl) (@Tropic.Op.subRow q9 q16 q27)))
                have q337 := Tropic.Lin.plus _ _ _ _ _ q336 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) q48
                have q343 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.rzNeg q9 q33 _ q76) _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 33 _ 45 rfl rfl) q27 _
                  (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q16 _ (Tropic.spot_intro q9 q33 8 q16 45 rfl rfl) (@Tropic.Op.subRow q9 q16 q27)))
                have q344 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q33 24 q27 45 rfl rfl) q47
                have q345 := Tropic.Lin.plus _ _ _ _ _ q343 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) q344
                have q346 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q9 q33 6 q17 45 rfl rfl) (Tropic.Op.maxX q9 q14 q27)
                have q387 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) q5 q6) => have q99 := (fun (q98 : ¬Grow (Scale.res H (Scale.v G)) 1 (max q25 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q98) :); have q100 := (@Iff.mp _
                  (Tropic.Cmp q9 q11 q10 q26) (@RTrop.grow H _ _ _) (Classical.byContradiction q99) :); have q102 := (Tropic.Step.cmp_link _ _ _ _ q100 (Tropic.Step.cmp_z _ _ _ _ q101) :); have q104 := (fun
                  (q93 : ¬Tropic.Cmp q9 q43 q26 q28) => have q96 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) q93 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 24)) q95
                  (Tropic.Pack.spot (Nat.pow 45 23)) q96 :); (Tropic.Lin.finish q9 q33 false q26 false (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.spot_intro q9 q33 22 q26 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 24)) (Tropic.Pack.spot
                  (Nat.pow 45 23)))) (Tropic.Lin.plus _ _ _ _ _ q94 _ q97) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q102 :) :); have q106 := (fun (q92 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q26 q24)) => Tropic.Step.cmp_link _ _ _ _
                  (Classical.byContradiction q104) q102 (Tropic.Op.maxComp q9 q24 q27 q92) :); have q107 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q106) :); have q108 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _
                  (@Tropic.spot_intro q9 q33 21 _ 45 rfl rfl) q107 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27)))
                  (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q109 q110) :); have q116 := (fun (q113 : Tropic.Good q9 true true q28) => have q114 := (Tropic.Step.sign_zero _ q28 (Tropic.Op.maxY q9 q24 q27) q113 :); (Tropic.Step.cmp_link _ _ _ _
                  (Classical.byContradiction q104) q102 q114 :) :); have q144 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 22 q26 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl)
                  (Classical.byContradiction q104) q102 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q181 := (fun (q179 : ¬Tropic.Promo q9 true q28 q24) => Tropic.Lin.finish q9 q33 true q28 true (Tropic.Pack.spot (Nat.pow 45 23))
                  (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 20)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 22)))))) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))))) (@Tropic.Lin.plus q9 q33 _ q28 _
                  (@Tropic.Lin.plus q9 q33 _ q28 _ (@Tropic.Lin.ofZero q9 q33 _ q28 _ q80) _ q84) _ (@Tropic.Lin.plus q9 q33 _ q28 _ (@Tropic.Lin.ofNotPromo q9 q33 q28 _ q24 _ (Tropic.spot_intro q9 q33 20 q24 45 rfl rfl) q179) _ q108)) 0
                  (@Tropic.checked q9 q33 _ 45 rfl rfl) q116 :); have q182 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q181) :); have q183 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q102 :);
                  have q184 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 20 q24 45 rfl rfl) q182 q183 (Tropic.Mag.rootMark q9 q43) :);
                  have q196 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q181) :); have q275 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) _ _
                  (Tropic.spot_intro q9 q33 20 q24 45 rfl rfl) q182 q183 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q315 := (fun (q294 : ¬Tropic.Promo q9 true q24 q21) => have q312 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                  (Tropic.spot_intro q9 q33 12 q21 45 rfl rfl) q294 :); have q313 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q33 _ q24 _ q54) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) q312 :);
                  (Tropic.Lin.finish q9 q33 true q24 true (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q9 q33 20 q24 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 45 20)) (Tropic.Pack.spot (Nat.pow 45 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15))
                  (Tropic.Pack.spot (Nat.pow 45 18)))) (Tropic.Lin.plus _ _ _ _ _ q313 _ q311) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q196 :) :); have q316 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q315) :);
                  have q376 := (fun (q40 : Tropic.Promo q9 true q10 q11) => have q160 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q40) (Tropic.Step.cmp_z _ _ _ _ q101) :); have q198 := (fun
                  (q50 : Tropic.Good q9 false false q17) => have q59 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q9 q33 6 q17 45 rfl rfl) (Tropic.Step.of_zero _ _ true q50) :); have q86 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _
                  (Tropic.spot_intro q9 q33 6 q17 45 rfl rfl) (Tropic.Step.of_zero _ _ true q50) :); have q118 := (fun (q75 : Tropic.Good q9 false false q20) => have q87 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _
                  (Tropic.spot_intro q9 q33 9 q20 45 rfl rfl) (Tropic.Step.of_zero _ _ true q75) :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) q86 (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 9))) q87 :); have q112 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q85 _ q88) _ (Tropic.Lin.plus _ _ _ _ _ q91 _ q111) :); (Tropic.Lin.finish q9 q33 true q28 true (Tropic.Pack.spot (Nat.pow 45 23))
                  (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6))
                  (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot (Nat.pow 45 10)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))))
                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus
                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Pack.swap (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.Pack.spot (Nat.pow 45 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.spot
                  (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 10)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 27)) (Tropic.Pack.spot (Nat.pow 45 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))))))) (Tropic.Pack.spot (Nat.pow 45 24)))
                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot
                  (Nat.pow 45 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27)))))) q112 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q116 :) :);
                  have q119 := (Tropic.Step.of_zero _ q29 true (Tropic.Op.maxComp q9 q18 q27 q118) :); have q120 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q9 q33 28 q29 45 rfl rfl) q119 :); have q127 := (fun
                  (q122 : Tropic.Good q9 true true q20) => have q123 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q9 q33 9 q20 45 rfl rfl) q122 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 6))) q86 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))) q123 :); have q125 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q85 _ q124) _ (Tropic.Lin.plus _ _ _ _ _ q91 _ q111) :);
                  (Tropic.Lin.finish q9 q33 true q28 true (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8))
                  (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot
                  (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 17)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 19)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.Pack.spot (Nat.pow 45 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 27)) (Tropic.Pack.spot (Nat.pow 45 26)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))))))) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 27)))))) q125 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q116 :) :); have q129 := (fun (q69 : ¬Tropic.Promo q9 false q20 q18) => have q74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                  (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q69 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 10)) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28))) q120 :);
                  (Tropic.Lin.finish q9 q33 true q20 true (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.spot_intro q9 q33 9 q20 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 28))
                  (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 45 28))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q121) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q127 :) :); have q130 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q129) :);
                  have q132 := (fun (q64 : ¬Tropic.Cmp q9 q43 q18 q30) => have q66 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q9 q33 30 q30 45 rfl rfl) q64 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                  (Nat.pow 45 30)) q66 (Tropic.Pack.spot (Nat.pow 45 29)) q67 :); (Tropic.Lin.finish q9 q33 true q18 false (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 29)) (Tropic.Pack.spot (Nat.pow 45 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 30))
                  (Tropic.Pack.spot (Nat.pow 45 29)))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q68) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q130 :) :); have q133 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q129) :);
                  have q134 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q132) (Tropic.Step.cmp_link _ q43 _ _ q133 q118) :); have q178 := (fun (q61 : Tropic.Cmp q9 q43 q28 q18) => have q147 := (fun
                  (q135 : Tropic.Cmp q9 q43 q31 q10) => have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) q135 q140 (Tropic.Mag.twoMark q9 (Scale.v G)) :);
                  have q142 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q137 _ q141) (@Tropic.checked q9 q33 _ 45 rfl rfl) :); have q143 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 22 q26 45 rfl rfl) q100 (Tropic.Step.cmp_z _ _ _ _ q101) q142 :); have q145 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q143 _ q144) _
                  (@Tropic.Mag.plus q9 q33 _ _ (@Tropic.Mag.weak q9 q33 _ q43 q18 _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q30 _ (Tropic.spot_intro q9 q33 30 q30 45 rfl rfl) (Classical.byContradiction q132)
                  (Tropic.Step.cmp_link _ q43 _ _ q133 q118) (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q33 _ q43 q28 _ (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) q18 _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q61
                  (@Tropic.Step.cmp_link q9 q43 q26 q28 (Classical.byContradiction q104) q102) (Tropic.Mag.twoMark q9 (Scale.v G)))) :); have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 30 q30 45 rfl rfl) _ _
                  (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Band.sl_nn H κ₂ E G V q2 _)) q134 _ q145 (@Tropic.checked q9 q33 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q146 :) :);
                  have q148 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) (Tropic.Step.cost_ub _ _ q147) q140 (Tropic.Mag.twoMark q9 (Scale.v G)) :);
                  have q167 := (fun (q63 : Tropic.Cmp q9 q43 q11 (Scale.v G)) => have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) _ _ q34 q63 q160 (Tropic.Mag.twoMark q9 (Scale.v G)) :);
                  have q162 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q148 _ q150) _ (Tropic.Mag.plus _ _ _ _ q159 _ q161) :); have q163 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) _ q162
                  (@Tropic.checked q9 q33 _ 45 rfl rfl) :); have q164 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 22 q26 45 rfl rfl) q100
                  (Tropic.Step.cmp_z _ _ _ _ q101) q163 :); have q165 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q164 _ q144) _ (@Tropic.Mag.plus q9 q33 _ _ (@Tropic.Mag.weak q9 q33 _ q43 q18 _
                  (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q30 _ (Tropic.spot_intro q9 q33 30 q30 45 rfl rfl) (Classical.byContradiction q132) (Tropic.Step.cmp_link _ q43 _ _ q133 q118) (Tropic.Mag.twoMark q9 (Scale.v G))) _
                  (@Tropic.Mag.weak q9 q33 _ q43 q28 _ (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) q18 _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q61 (@Tropic.Step.cmp_link q9 q43 q26 q28 (Classical.byContradiction q104) q102)
                  (Tropic.Mag.twoMark q9 (Scale.v G)))) :); have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 30 q30 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                  (@Band.sl_nn H κ₂ E G V q2 _)) q134 _ q165 (@Tropic.checked q9 q33 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q166 :) :); have q172 := (fun (q62 : ¬Tropic.Promo q9 false q11 q12) =>
                  have q168 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) q62 :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))
                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q34 q167) (Tropic.Pack.spot (Nat.pow 45 0)) q168 :); have q170 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q33 _ q11 _ (@Tropic.Lin.rzNeg q9 q33 _ q35)) _ q169 :);
                  (Tropic.Lin.finish q9 q33 true q11 true (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.spot (Nat.pow 45 0)))) q170 0
                  (@Tropic.checked q9 q33 _ 45 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q40) :) :); have q173 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q172) :); have q176 := (Tropic.Mag.plus _ _ _ _
                  (Tropic.Mag.plus _ _ _ _ q174 _ q175) _ (@Tropic.Mag.plus q9 q33 _ _ (@Tropic.Mag.weak q9 q33 _ q43 q31 _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) q11 _ (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl)
                  (Tropic.Step.cost_ub _ _ q147) q140 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q33 _ q43 q11 _ (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) q12 _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) q173 q160
                  (@Tropic.Mag.twoMark q9 _))) :); have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
                  (@Scale.res_approx H _) (@fine G H κ C κ₂ E D V O v))) (Tropic.Step.cmp_link _ q43 _ _ q173 q160) _ q176 (@Tropic.checked q9 q33 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q177 :) :); have q187 := (fun
                  (q60 : Tropic.Cmp q9 q43 q24 q18) => have q185 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 20 q24 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q60 (Tropic.Step.cmp_link _ q43 _ _ q182 q183)
                  (Tropic.Mag.rootMark q9 q43) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) q178 (Tropic.Step.cmp_link _ q43 _ _ q133 q118) _
                  (Tropic.Mag.plus _ _ _ _ q184 _ q185) (@Tropic.checked q9 q33 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q186 :) :); have q188 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q187 :);
                  have q189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) q59 (Tropic.Pack.spot (Nat.pow 45 10)) q188 :); have q190 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _
                  (Tropic.spot_intro q9 q33 28 q29 45 rfl rfl) q119 :); have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28))) q190 (Tropic.Pack.spot (Nat.pow 45 13)) q191 :);
                  have q195 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q58 _ q189) _ (Tropic.Lin.plus _ _ _ _ _ q192 _ q194) :); (Tropic.Lin.finish q9 q33 true q24 true (Tropic.Pack.spot (Nat.pow 45 20))
                  (Tropic.spot_intro q9 q33 20 q24 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6))
                  (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 28)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 45 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))
                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.Pack.spot (Nat.pow 45 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot
                  (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 27)) (Tropic.Pack.spot (Nat.pow 45 26))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 25)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) (Tropic.Pack.spot (Nat.pow 45 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28))) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27)))))) q195 0
                  (@Tropic.checked q9 q33 _ 45 rfl rfl) q196 :) :); have q199 := (Tropic.Step.of_zero _ (Tropic.Op.sub q9 q16 q27) true (Tropic.Op.maxComp q9 q14 q27 q198) :); have q200 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _
                  (@Tropic.spot_intro q9 q33 33 _ 45 rfl rfl) q199 :); have q269 := (fun (q205 : Tropic.Good q9 true true q17) => have q206 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q9 q33 6 q17 45 rfl rfl) q205 :);
                  have q215 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q9 q33 6 q17 45 rfl rfl) q205 :); have q220 := (fun (q214 : Tropic.Good q9 false false q20) => have q216 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _
                  (Tropic.spot_intro q9 q33 9 q20 45 rfl rfl) (Tropic.Step.of_zero _ _ true q214) :); have q217 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) q215 (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 9))) q216 :); have q218 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q85 _ q217) _ (Tropic.Lin.plus _ _ _ _ _ q91 _ q111) :); (Tropic.Lin.finish q9 q33 true q28 true (Tropic.Pack.spot
                  (Nat.pow 45 23)) (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9))
                  (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 45 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18)))))
                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.Pack.spot (Nat.pow 45 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 45 23)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7))
                  (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 17)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 27)) (Tropic.Pack.spot (Nat.pow 45 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))))))
                  (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27)))))) q218 0
                  (@Tropic.checked q9 q33 _ 45 rfl rfl) q116 :) :); have q221 := (Tropic.Step.of_zero _ q29 true (Tropic.Op.maxComp q9 q18 q27 q220) :); have q222 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _
                  (Tropic.spot_intro q9 q33 28 q29 45 rfl rfl) q221 :); have q229 := (fun (q224 : Tropic.Good q9 true true q20) => have q225 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q9 q33 9 q20 45 rfl rfl) q224 :);
                  have q226 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) q215 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))) q225 :); have q227 := (Tropic.Lin.plus _ _ _ _ _
                  (Tropic.Lin.plus _ _ _ _ _ q85 _ q226) _ (Tropic.Lin.plus _ _ _ _ _ q91 _ q111) :); (Tropic.Lin.finish q9 q33 true q28 true (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))))
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15))
                  (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 20))
                  (Tropic.Pack.spot (Nat.pow 45 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 20)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 22))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))))
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 26)))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 45 27)) (Tropic.Pack.spot (Nat.pow 45 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))))))) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 16))) (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27)))))) q227 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q116 :) :); have q231 := (fun (q212 : ¬Tropic.Promo q9 false q20 q18) =>
                  have q213 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q212 :); have q223 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 10)) q213 (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 28))) q222 :); (Tropic.Lin.finish q9 q33 true q20 true (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.spot_intro q9 q33 9 q20 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 45 28)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q223) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q229 :) :); have q232 := (Tropic.Step.promo_sign _ _ _ _
                  (Classical.byContradiction q231) :); have q237 := (fun (q211 : ¬Tropic.Cmp q9 q43 q18 q30) => have q233 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q9 q33 30 q30 45 rfl rfl) q211 :);
                  have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 30)) q233 (Tropic.Pack.spot (Nat.pow 45 29)) q67 :); (Tropic.Lin.finish q9 q33 true q18 false (Tropic.Pack.spot (Nat.pow 45 10))
                  (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 29)) (Tropic.Pack.spot (Nat.pow 45 30))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 45 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 30)) (Tropic.Pack.spot (Nat.pow 45 29)))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q234) 0 q235 q232 :) :);
                  have q238 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q231) :); have q239 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q237) (Tropic.Step.cmp_link _ q43 _ _ q238 q220) :); have q260 := (fun
                  (q208 : Tropic.Cmp q9 q43 q28 q18) => have q244 := (fun (q240 : Tropic.Cmp q9 q43 q31 q10) => have q241 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) _ _
                  (Tropic.spot_intro q9 q33 22 q26 45 rfl rfl) q100 (Tropic.Step.cmp_z _ _ _ _ q101) (@Tropic.Mag.forceMark q9 q33 _ q11 _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) _ (@Tropic.Mag.plus q9 q33 _ _ q137 _
                  (@Tropic.Mag.weak q9 q33 _ q43 q31 _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) q10 _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) q240 q140 (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q33 _ 45 rfl rfl)) :);
                  have q242 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q241 _ q144) _ (@Tropic.Mag.plus q9 q33 _ _ (@Tropic.Mag.weak q9 q33 _ q43 q18 _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q30 _
                  (Tropic.spot_intro q9 q33 30 q30 45 rfl rfl) (Classical.byContradiction q237) (Tropic.Step.cmp_link _ q43 _ _ q238 q220) (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q33 _ q43 q28 _
                  (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) q18 _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q208 q183 (Tropic.Mag.twoMark q9 (Scale.v G)))) :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q9 q33 30 q30 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Band.sl_nn H κ₂ E G V q2 _)) q239 _ q242 (@Tropic.checked q9 q33 _ 45 rfl rfl) :);
                  (Tropic.Mag.finish _ _ q243 :) :); have q245 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) (Tropic.Step.cost_ub _ _ q244) q140
                  (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q251 := (fun (q210 : Tropic.Cmp q9 q43 q11 (Scale.v G)) => have q246 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q245 _ q150) _ (@Tropic.Mag.plus q9 q33 _ _ q159 _
                  (@Tropic.Mag.weak q9 q33 _ q43 q11 _ (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) _ _ q34 q210 q160 (Tropic.Mag.twoMark q9 (Scale.v G)))) :); have q247 := (Tropic.Mag.forceMark _ _ _ _ _
                  (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) _ q246 (@Tropic.checked q9 q33 _ 45 rfl rfl) :); have q248 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) _ _
                  (Tropic.spot_intro q9 q33 22 q26 45 rfl rfl) q100 (Tropic.Step.cmp_z _ _ _ _ q101) q247 :); have q249 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q248 _ q144) _ (@Tropic.Mag.plus q9 q33 _ _
                  (@Tropic.Mag.weak q9 q33 _ q43 q18 _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q30 _ (Tropic.spot_intro q9 q33 30 q30 45 rfl rfl) (Classical.byContradiction q237) (Tropic.Step.cmp_link _ q43 _ _ q238 q220)
                  (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q33 _ q43 q28 _ (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) q18 _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q208 q183 (Tropic.Mag.twoMark q9
                  (Scale.v G)))) :); have q250 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 30 q30 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                  (@Band.sl_nn H κ₂ E G V q2 _)) q239 _ q249 (@Tropic.checked q9 q33 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q250 :) :); have q256 := (fun (q209 : ¬Tropic.Promo q9 false q11 q12) =>
                  have q252 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) q209 :); have q253 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))
                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q34 q251) (Tropic.Pack.spot (Nat.pow 45 0)) q252 :); have q254 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q33 _ q11 _ (@Tropic.Lin.rzNeg q9 q33 _ q35)) _ q253 :);
                  (Tropic.Lin.finish q9 q33 true q11 true (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.spot (Nat.pow 45 0)))) q254 0
                  (@Tropic.checked q9 q33 _ 45 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q40) :) :); have q257 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q256) :); have q258 := (Tropic.Mag.plus _ _ _ _
                  (Tropic.Mag.plus _ _ _ _ q174 _ q175) _ (@Tropic.Mag.plus q9 q33 _ _ (@Tropic.Mag.weak q9 q33 _ q43 q31 _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) q11 _ (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl)
                  (Tropic.Step.cost_ub _ _ q244) q140 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q33 _ q43 q11 _ (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) q12 _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) q257 q160
                  (@Tropic.Mag.twoMark q9 _))) :); have q259 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) q101
                  (Tropic.Step.cmp_link _ q43 _ _ q257 q160) _ q258 (@Tropic.checked q9 q33 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q259 :) :); have q262 := (fun (q207 : Tropic.Cmp q9 q43 q24 q18) =>
                  have q261 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 23 q28 45 rfl rfl) q260 (Tropic.Step.cmp_link _ q43 _ _ q238 q220) _
                  (@Tropic.Mag.plus q9 q33 q43 _ q184 _ (@Tropic.Mag.weak q9 q33 q43 q43 q24 _ (Tropic.spot_intro q9 q33 20 q24 45 rfl rfl) q18 _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q207 (Tropic.Step.cmp_link _ q43 _ _ q182 q183)
                  (Tropic.Mag.rootMark q9 q43))) (@Tropic.checked q9 q33 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q261 :) :); have q263 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q9 q33 10 q18 45 rfl rfl) q262 :);
                  have q264 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) q206 (Tropic.Pack.spot (Nat.pow 45 10)) q263 :); have q265 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _
                  (Tropic.spot_intro q9 q33 28 q29 45 rfl rfl) q221 :); have q266 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28))) q265 (Tropic.Pack.spot (Nat.pow 45 13)) q191 :);
                  have q267 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q58 _ q264) _ (Tropic.Lin.plus _ _ _ _ _ q266 _ q194) :); (Tropic.Lin.finish q9 q33 true q24 true (Tropic.Pack.spot (Nat.pow 45 20))
                  (Tropic.spot_intro q9 q33 20 q24 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6))
                  (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 28)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 45 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))
                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.Pack.spot (Nat.pow 45 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot
                  (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 27)) (Tropic.Pack.spot (Nat.pow 45 26))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 25)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) (Tropic.Pack.spot (Nat.pow 45 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28))) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27)))))) q267 0
                  (@Tropic.checked q9 q33 _ 45 rfl rfl) q196 :) :); have q271 := (fun (q44 : ¬Tropic.Cmp q9 q43 q17 q32) => have q201 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q9 q33 37 q32 45 rfl rfl) q44 :);
                  have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 37)) q201 (Tropic.Pack.spot (Nat.pow 45 36)) q202 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 33))) q200 _ q203 :); (Tropic.Lin.finish q9 q33 true q17 true (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.spot_intro q9 q33 6 q17 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 33)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 45 36)) (Tropic.Pack.spot (Nat.pow 45 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 33))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 36))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q204) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q269 :) :);
                  have q272 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q271) q198 :); have q318 := (fun (q288 : ¬Tropic.Promo q9 true q21 q19) => have q292 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                  (Tropic.spot_intro q9 q33 11 q19 45 rfl rfl) q288 :); have q293 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 33))) (@Tropic.Lin.ofGood q9 q33 _ q21 _ _ _
                  (@Tropic.spot_intro q9 q33 33 _ 45 rfl rfl) q199) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))) q292 :); (Tropic.Lin.finish q9 q33 true q21 true (Tropic.Pack.spot (Nat.pow 45 12))
                  (Tropic.spot_intro q9 q33 12 q21 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 33)) (Tropic.Pack.spot (Nat.pow 45 24)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))))
                  (Tropic.Lin.plus _ _ _ _ _ q291 _ q293) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q316 :) :); have q319 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q318) :); have q321 := (fun
                  (q282 : ¬Tropic.Good q9 false false q20) => have q284 := (Tropic.Step.of_zero _ q29 true (Tropic.Op.maxComp q9 q18 q27 q282) :); have q285 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _
                  (Tropic.spot_intro q9 q33 28 q29 45 rfl rfl) q284 :); have q286 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) q283 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28))) q285 :);
                  have q287 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q33 _ q19 _ q70) _ q286 :); (Tropic.Lin.finish q9 q33 true q19 true (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.spot_intro q9 q33 11 q19 45 rfl rfl)
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 28)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))) (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28))))) q287 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q319 :) :); have q322 := (Tropic.Step.of_zero _ _ true
                  (Classical.byContradiction q321) :); have q323 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q9 q33 9 q20 45 rfl rfl) q322 :); have q324 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 9))) q323 (Tropic.Pack.spot (Nat.pow 45 13)) q191 :); have q327 := (fun (q276 : ¬Tropic.Cmp q9 q43 q24 q14) => have q280 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                  (Tropic.spot_intro q9 q33 7 q14 45 rfl rfl) q276 :); have q281 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 7)) q280 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 33))) (@Tropic.Lin.ofGood q9 q33 _ q24 _ _ _
                  (@Tropic.spot_intro q9 q33 33 _ 45 rfl rfl) q199) :); have q325 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q279 _ q281) _ (Tropic.Lin.plus _ _ _ _ _ q324 _ q194) :); (Tropic.Lin.finish q9 q33 true q24 true
                  (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.spot_intro q9 q33 20 q24 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 33)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9))
                  (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 11)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))))))))
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19)))))
                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.Pack.spot (Nat.pow 45 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 27)) (Tropic.Pack.spot
                  (Nat.pow 45 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 45 27)))))) q325 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q196 :) :); have q328 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 20 q24 45 rfl rfl) _ _
                  (Tropic.spot_intro q9 q33 7 q14 45 rfl rfl) (Classical.byContradiction q327) (Tropic.Step.cmp_link _ q43 _ _ q182 q183) (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q341 := (fun (q335 : ¬Tropic.Cmp q9 q43 q17 q14) =>
                  have q338 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q9 q33 7 q14 45 rfl rfl) q335 :); have q339 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 7)) q338 (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 33))) q200 :); (Tropic.Lin.finish q9 q33 true q17 true (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.spot_intro q9 q33 6 q17 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 45 33)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 33))))) (Tropic.Lin.plus _ _ _ _ _ q337 _ q339) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q269 :) :); have q347 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                  (Nat.pow 45 6)) q346 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 33))) (@Tropic.Lin.ofGood q9 q33 _ q14 _ _ _ (@Tropic.spot_intro q9 q33 33 _ 45 rfl rfl) q199) :); have q349 := (fun
                  (q342 : ¬Tropic.Good q9 true true q14) => Tropic.Lin.finish q9 q33 true q14 true (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.spot_intro q9 q33 7 q14 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 45 33)) (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24)))) (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 45 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 33))))) (Tropic.Lin.plus _ _ _ _ _ q345 _ q347) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q342 :); have q352 := (fun (q334 : Tropic.Good q9 true false q14) =>
                  have q350 := (Tropic.Step.sign_zero _ _ q334 (Classical.byContradiction q349) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q341) q198 q350 :) :); have q354 := (fun (q329 : ¬Tropic.Cmp q9 q43 q14 q32) =>
                  have q331 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q9 q33 37 q32 45 rfl rfl) q329 :); have q333 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 37)) q331 (Tropic.Pack.spot
                  (Nat.pow 45 36)) q332 :); (Tropic.Lin.finish q9 q33 true q14 false (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.spot_intro q9 q33 7 q14 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 45 36)) (Tropic.Pack.spot (Nat.pow 45 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 36))))
                  (Tropic.Lin.plus _ _ _ _ _ q330 _ q333) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q352 :) :); have q355 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q341) q198 :); have q356 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q9 q33 7 q14 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 37 q32 45 rfl rfl) (Classical.byContradiction q354) q355 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q357 := (Tropic.Mag.plus _ _ _ _ q275 _
                  (Tropic.Mag.plus _ _ _ _ q328 _ q356) :); have q360 := (fun (q273 : Tropic.Cmp q9 q43 q31 q10) => have q274 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) _ _
                  (Tropic.spot_intro q9 q33 22 q26 45 rfl rfl) q100 (Tropic.Step.cmp_z _ _ _ _ q101) (@Tropic.Mag.forceMark q9 q33 _ q11 _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) _ (@Tropic.Mag.plus q9 q33 _ _ q137 _
                  (@Tropic.Mag.weak q9 q33 _ q43 q31 _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) q10 _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) q273 q140 (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q33 _ 45 rfl rfl)) :);
                  have q358 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q274 _ q144) _ q357 :); have q359 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 37 q32 45 rfl rfl) _ _
                  (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Band.sl_nn H κ₂ E G V q2 _)) q272 _ q358 (@Tropic.checked q9 q33 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q359 :) :);
                  have q361 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) (Tropic.Step.cost_ub _ _ q360) q140 (Tropic.Mag.twoMark q9 (Scale.v G)) :);
                  have q367 := (fun (q42 : Tropic.Cmp q9 q43 q11 (Scale.v G)) => have q362 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q361 _ q150) _ (@Tropic.Mag.plus q9 q33 _ _ q159 _ (@Tropic.Mag.weak q9 q33 _ q43 q11 _
                  (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) _ _ q34 q42 q160 (Tropic.Mag.twoMark q9 (Scale.v G)))) :); have q363 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) _ q362
                  (@Tropic.checked q9 q33 _ 45 rfl rfl) :); have q364 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 22 q26 45 rfl rfl) q100
                  (Tropic.Step.cmp_z _ _ _ _ q101) q363 :); have q365 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q364 _ q144) _ q357 :); have q366 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q9 q33 37 q32 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Band.sl_nn H κ₂ E G V q2 _)) q272 _ q365 (@Tropic.checked q9 q33 _ 45 rfl rfl) :);
                  (Tropic.Mag.finish _ _ q366 :) :); have q372 := (fun (q41 : ¬Tropic.Promo q9 false q11 q12) => have q368 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) q41 :);
                  have q369 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q34 q367) (Tropic.Pack.spot (Nat.pow 45 0)) q368 :);
                  have q370 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q33 _ q11 _ (@Tropic.Lin.rzNeg q9 q33 _ q35)) _ q369 :); (Tropic.Lin.finish q9 q33 true q11 true (Tropic.Pack.spot (Nat.pow 45 2))
                  (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.spot (Nat.pow 45 0)))) q370 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q40) :) :);
                  have q373 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q372) :); have q374 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q174 _ q175) _ (@Tropic.Mag.plus q9 q33 _ _
                  (@Tropic.Mag.weak q9 q33 _ q43 q31 _ (Tropic.spot_intro q9 q33 31 q31 45 rfl rfl) q11 _ (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) (Tropic.Step.cost_ub _ _ q360) q140 (@Tropic.Mag.twoMark q9 _)) _
                  (@Tropic.Mag.weak q9 q33 _ q43 q11 _ (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) q12 _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) q373 q160 (@Tropic.Mag.twoMark q9 _))) :); have q375 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) (@fine G H κ C κ₂ E D V O v)))
                  (Tropic.Step.cmp_link _ q43 _ _ q373 q160) _ q374 (@Tropic.checked q9 q33 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q375 :) :); have q377 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                  (Tropic.spot_intro q9 q33 2 q11 45 rfl rfl) q376 :); have q378 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))) q377 :); have q382 := (fun
                  (q7 : ¬Tropic.Promo q9 true q10 q12) => have q379 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) q7 :); have q380 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 45 0))) q379 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q37 q152) :); (Tropic.Lin.finish q9 q33 true q10 true (Tropic.Pack.spot (Nat.pow 45 1))
                  (@Tropic.spot_intro q9 _ 1 q10 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 1)) 2))) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))))) (Tropic.Lin.plus _ _ _ _ _ q378 _ q380) 1 (@Tropic.checked q9 q33 _ 45 rfl rfl) (Tropic.Step.pos_one q9) :) :);
                  have q383 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q382) :); have q384 := (Tropic.Step.cmp_link _ q43 _ _ q383 (Tropic.Step.cmp_z _ _ _ _ q101) :); have q385 := (Tropic.Mag.weak _ _ _ q43 _ _
                  (Tropic.spot_intro q9 q33 1 q10 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) q383 (Tropic.Step.cmp_z _ _ _ _ q101) (Tropic.Mag.twoMark q9 (Scale.v H)) :); have q386 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (@Tropic.spot_intro _ _ 0 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) (@fine G H κ C κ₂ E D V O v))) q384 _ q385
                  (@Tropic.checked q9 q33 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q386 :)
                exact Classical.byContradiction q387)

variable {x y : V.Sector}

set_option maxHeartbeats 4000000 in
theorem tight_iff :
    v.Tight x ↔ v.south ≤ x ∧ x ≤ v.north ∧ (v.toll x ≤ₐ[H.res G.v] 0) := by
  unfold Band.Tight toll
  apply and_congr_right; intro; apply and_congr_right; intro
  constructor <;> intro h <;> (first
                               | (set_option backward.isDefEq.respectTransparency false in
                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                  let q5 := Tropic.Step.two q4
                                  let q6 := Scale.R.val (Scale.res H (Scale.v G))
                                  let q7 := Tropic.Step.one q4
                                  let q8 := Tropic.Step.cost q4 q6
                                  let q9 := Scale.R.val (v.slack x)
                                  let q10 := max (v.slack x) 0 - 0
                                  let q11 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q10) (@Scale.R.val H 0)
                                  let q12 := Tropic.Step.zero q4
                                  let q13 := Tropic.Op.sub q4 q11 q12
                                  let q14 := @max (NSA.Obj.El (fixed ℝ)) _ q9 (@Scale.R.val H 0)
                                  let q15 := Tropic.Op.sub q4 q14 q12
                                  have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q17 := Tropic.Op.sub q4 2 (Scale.v G)
                                  let q18 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.v G - q6) fun h => q7) (Tropic.fork q4 2 (fun h => q8) fun h =>
                                                                     q6)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 6 (fun h => q9) fun h => q11))) (Tropic.fork q4 11
                                    (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q13) fun h => Tropic.Op.sub q4 q14 q9) (Tropic.fork q4 10 (fun h => q14) fun h => q15)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => q12) fun h =>
                                    Tropic.Op.sub q4 q11 q15) (Tropic.fork q4 14 (fun h => 2) fun h => q17))) }
                                  have q19 := Tropic.spot_intro q4 q18 0 (Scale.v G - q6) 19 rfl rfl
                                  have q20 := Tropic.spot_intro q4 q18 4 (Scale.v G) 19 rfl rfl
                                  have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q4 q18 3 q6 19 rfl rfl) _ _ q20 (Tropic.Op.subRow q4 (Scale.v G) q6)
                                  have q22 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q21)
                                  have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 9 _ 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q18 6 q9 19 rfl rfl) q14 _
                                    (@Tropic.spot_intro q4 q18 10 q14 19 rfl rfl) (@Tropic.Op.subRow q4 q14 q9)) _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 q15 _ (@Tropic.spot_intro q4 q18 11 q15 19 rfl rfl) q12 _
                                    (@Tropic.spot_intro q4 q18 12 q12 19 rfl rfl) q14 _ (@Tropic.spot_intro q4 q18 10 q14 19 rfl rfl) (@Tropic.Op.subRow q4 q14 q12)))
                                  have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 13 _ 19 rfl rfl) q15 _ (@Tropic.spot_intro q4 q18 11 q15 19 rfl rfl) q11 _
                                    (@Tropic.spot_intro q4 q18 7 q11 19 rfl rfl) (@Tropic.Op.subRow q4 q11 q15)) _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 q13 _ (Tropic.spot_intro q4 q18 8 q13 19 rfl rfl) q12 _
                                    (@Tropic.spot_intro q4 q18 12 q12 19 rfl rfl) q11 _ (@Tropic.spot_intro q4 q18 7 q11 19 rfl rfl) (@Tropic.Op.subRow q4 q11 q12)))
                                  have q27 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
                                  have q28 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q12)
                                  have q29 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q18 12 q12 19 rfl rfl) q28
                                  have q30 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 12)) q29 2
                                  have q37 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 q13 _ (Tropic.spot_intro q4 q18 8 q13 19 rfl rfl) q12 _ (Tropic.spot_intro q4 q18 12 q12 19 rfl rfl) q11 _
                                    (Tropic.spot_intro q4 q18 7 q11 19 rfl rfl) (@Tropic.Op.subRow q4 q11 q12)))
                                  have q38 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q4 q18 12 q12 19 rfl rfl) rfl
                                  have q44 := @Iff.mp _ (@Not (@Tropic.Cmp q4 (Scale.v G) q7 (@min (NSA.Obj.El (fixed ℝ)) _ q9 (@Scale.R.val H 0)))) (@Iff.refl _) (@Band.sl_nn H κ₂ E G V v.toBand x)
                                  have q53 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q18 _ q13 _ q26) (Tropic.Pack.spot (Nat.pow 19 12)) q29
                                  have q72 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q18 1 q7 19 rfl rfl)
                                  have q73 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q72)
                                  have q76 := fun (q74 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q74)
                                  have q84 := Tropic.spot_intro q4 q18 5 (Tropic.Step.cost q4 (Scale.v G)) 19 rfl rfl
                                  have q85 := Tropic.Mag.marked _ _ _ _ _ q84 (Tropic.Mag.rootMark q4 (Scale.v G))
                                  have q87 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q4 q18 _ (@Tropic.Lin.rscale q4 q18 _ _ (@Tropic.spot_intro q4 q18 14 _ 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q18 1 q7 19 rfl rfl) 1 2
                                    (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q18 q17 _ (@Tropic.spot_intro q4 q18 15 q17 19 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q4 q18 14 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                  have q88 := @Iff.mp _ (Tropic.Good q4 true true q17) (Tropic.Op.leSub q4 2 (Scale.v G)) (Scale.two_le G)
                                  have q89 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q18 15 q17 19 rfl rfl) q88
                                  have q92 := fun (q86 : ¬Tropic.Promo q4 true q7 (Scale.v G)) => have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q86)
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) q89 :); (Tropic.Lin.finish q4 q18 true q7 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q18 1 q7 19 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                     (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot
                                                                                                     (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q90) 1
                                                                                                     (@Tropic.checked q4 q18 _ 19 rfl rfl) (Tropic.Step.pos_one q4) :)
                                  have q93 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92)
                                  have q94 := Tropic.Step.cmp_link _ q5 _ _ q93 (Tropic.Step.cmp_z _ _ _ _ q44)
                                  have q95 := Tropic.Mag.weak _ _ _ q5 _ _ q20 _ _ q84 (Tropic.Step.cost_lb q4 (Scale.v G)) q94 (Tropic.Mag.twoMark q4 (Scale.v G))
                                  have q108 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q72)
                                  have q109 := Tropic.Mag.scaleLB _ _ (Scale.v H) _ _ (Tropic.spot_intro q4 q18 2 q8 19 rfl rfl)
                                  have q112 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) (max (v.slack x) 0) 0) => have q42 := (fun (q41 : ¬Grow (Scale.res H (Scale.v G)) 1 (max q10 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :);
                                    have q43 := (@Iff.mp _ (Tropic.Cmp q4 q6 q7 q11) (@RTrop.grow H _ _ _) (Classical.byContradiction q42) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ q43 (Tropic.Step.cmp_z _ _ _ _ q44) :);
                                    have q47 := (fun (q36 : ¬Tropic.Cmp q4 q5 q11 q13) => have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q18 8 q13 19 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.spot (Nat.pow 19 12)) q38 (Tropic.Pack.spot (Nat.pow 19 8)) q39 :); (Tropic.Lin.finish q4 q18 false q11 false (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q4 q18 7 q11 19 rfl rfl)
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q4 q18 _ 19 rfl rfl) q45 :) :); have q49 := (fun
                                    (q35 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q11 q15)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 (Tropic.Op.maxComp q4 q15 q12 q35) :);
                                    have q50 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q4 q18 13 _ 19 rfl rfl) q50 :); have q57 := (fun
                                    (q54 : Tropic.Good q4 true true q13) => have q55 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q4 q15 q12) q54 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 q55 :) :);
                                    have q59 := (fun (q33 : ¬Tropic.Cmp q4 q5 q13 q15) => have q34 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 11 q15 19 rfl rfl) q33 :); have q52 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q51 :); (Tropic.Lin.finish q4 q18 true q13 true (Tropic.Pack.spot (Nat.pow 19 8))
                                    (Tropic.spot_intro q4 q18 8 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 11)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))))
                                    (Tropic.Lin.plus _ _ _ _ _ q53 _ q52) 0 (@Tropic.checked q4 q18 _ 19 rfl rfl) q57 :) :); have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 :); have q62 := (fun
                                    (q32 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q14 q9)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q60 (Tropic.Op.maxComp q4 q9 q12 q32) :);
                                    have q63 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q62) :); have q64 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q4 q18 9 _ 19 rfl rfl) q63 :);
                                    have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q51 :); have q69 := (fun
                                    (q24 : ¬Tropic.Promo q4 true q13 q9) => have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 6 q9 19 rfl rfl) q24 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 19 6))) q31 _ q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q27 _ q30) _ q66 :); (Tropic.Lin.finish q4 q18 true q13 true (Tropic.Pack.spot
                                    (Nat.pow 19 8)) (Tropic.spot_intro q4 q18 8 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                                    (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot
                                    (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 11)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 19 7))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))))) q67 0 (@Tropic.checked q4 q18 _ 19 rfl rfl) q57 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _
                                    (Classical.byContradiction q69) :); have q82 := (fun (q71 : Tropic.Cmp q4 q5 q8 q7) => have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q8 19 rfl rfl) _ _
                                    (Tropic.spot_intro q4 q18 1 q7 19 rfl rfl) q71 q76 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q78 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q8 19 rfl rfl) _
                                    (Tropic.Mag.plus _ _ _ _ q73 _ q77) (@Tropic.checked q4 q18 _ 19 rfl rfl) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q7 19 rfl rfl) _ _
                                    (Tropic.spot_intro q4 q18 7 q11 19 rfl rfl) q43 (Tropic.Step.cmp_z _ _ _ _ q44) q78 :); have q80 := (Tropic.Mag.plus _ _ _ _ q79 _ (@Tropic.Mag.plus q4 q18 _ _ (@Tropic.Mag.weak q4 q18 _ q5 q11 _
                                    (Tropic.spot_intro q4 q18 7 q11 19 rfl rfl) q13 _ (Tropic.spot_intro q4 q18 8 q13 19 rfl rfl) (Classical.byContradiction q47) q45 (Tropic.Mag.twoMark q4 (Scale.v G))) _ (@Tropic.Mag.weak q4 q18 _ q5 q13 _
                                    (Tropic.spot_intro q4 q18 8 q13 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q18 6 q9 19 rfl rfl) q70 q60 (Tropic.Mag.twoMark q4 (Scale.v G)))) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q4 q18 6 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q7 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ q5 _ _ q70 q60) _ q80
                                    (@Tropic.checked q4 q18 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :) :); have q83 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q18 2 q8 19 rfl rfl) _ _
                                    (Tropic.spot_intro q4 q18 3 q6 19 rfl rfl) (Tropic.Step.cost_ub _ _ q82) q76 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q96 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.cost_ub _ _ q82) q76 :);
                                    have q103 := (fun (q23 : Tropic.Cmp q4 q5 q6 (Scale.v G)) => have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q6 19 rfl rfl) _ _ q20 q23 q96 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                    have q98 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q83 _ q85) _ (Tropic.Mag.plus _ _ _ _ q95 _ q97) :); have q99 := (Tropic.Mag.forceMark _ _ _ _ _
                                    (Tropic.spot_intro q4 q18 2 q8 19 rfl rfl) _ q98 (@Tropic.checked q4 q18 _ 19 rfl rfl) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q7 19 rfl rfl) _ _
                                    (Tropic.spot_intro q4 q18 7 q11 19 rfl rfl) q43 (Tropic.Step.cmp_z _ _ _ _ q44) q99 :); have q101 := (Tropic.Mag.plus _ _ _ _ q100 _ (@Tropic.Mag.plus q4 q18 _ _ (@Tropic.Mag.weak q4 q18 _ q5 q11 _
                                    (Tropic.spot_intro q4 q18 7 q11 19 rfl rfl) q13 _ (Tropic.spot_intro q4 q18 8 q13 19 rfl rfl) (Classical.byContradiction q47) q45 (Tropic.Mag.twoMark q4 (Scale.v G))) _ (@Tropic.Mag.weak q4 q18 _ q5 q13 _
                                    (Tropic.spot_intro q4 q18 8 q13 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q18 6 q9 19 rfl rfl) q70 q60 (Tropic.Mag.twoMark q4 (Scale.v G)))) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q4 q18 6 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q7 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ q5 _ _ q70 q60) _ q101
                                    (@Tropic.checked q4 q18 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :) :); have q106 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (Scale.v G - q6)) => have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q20 q103) (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q19 q2) :);
                                    (Tropic.Lin.finish q4 q18 false q6 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro q4 _ 3 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))
                                    (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q104) 0 (@Tropic.checked q4 q18 _ 19 rfl rfl) q96 :) :); have q107 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q106) q96 :); have q110 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q108 _ q109) _ (@Tropic.Mag.plus q4 q18 _ _ (@Tropic.Mag.weak q4 q18 _ q5 q8 _
                                    (Tropic.spot_intro q4 q18 2 q8 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q18 3 q6 19 rfl rfl) (Tropic.Step.cost_ub _ _ q82) q76 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q18 _ q5 q6 _
                                    (Tropic.spot_intro q4 q18 3 q6 19 rfl rfl) _ _ q19 (Classical.byContradiction q106) q96 (@Tropic.Mag.twoMark q4 _))) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) (@fine G H κ C κ₂ E D V O v))) q107 _ q110
                                    (@Tropic.checked q4 q18 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :)
                                  exact Classical.byContradiction q112)
                               | (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := Scale.R.val (v.slack x)
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  let q6 := Scale.R.val (Scale.res H (Scale.v G))
                                  let q7 := Tropic.Step.one q5
                                  let q8 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (max (v.slack x) 0 - 0)) (@Scale.R.val H 0)
                                  have q10 := fun (q3 : Tropic.Cmp q5 q6 q7 q8) => Iff.mp (@Iff.refl _) h (@Iff.mpr _ _ (@RTrop.grow H _ _ _) q3)
                                  let q12 := @min (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val H 0)
                                  let q13 := Tropic.Op.sub q5 q2 q12
                                  let q14 := Tropic.Step.cost q5 (Scale.v G)
                                  let q15 := Scale.v G - q6
                                  have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q17 := Tropic.Op.sub q5 2 (Scale.v G)
                                  let q18 := @max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val H 0)
                                  let q19 := Tropic.Step.zero q5
                                  let q20 : (Tropic.Basis q5) := { base := nat_lit 21, env := Tropic.fork q5 (nat_lit 8) (Tropic.fork q5 (nat_lit 3) (Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q14) fun (h : ℕ) =>
                                                                     q7) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q8) fun (h : ℕ) => q2)) (Tropic.fork q5 (nat_lit 5) (Tropic.fork q5 (nat_lit 4) (fun (h : ℕ) => q13) fun (h : ℕ) => q15)
                                                                     (Tropic.fork q5 (nat_lit 6) (fun (h : ℕ) => Scale.v G) (Tropic.fork q5 (nat_lit 7) (fun (h : ℕ) => OfNat.ofNat (nat_lit 2)) fun (h : ℕ) => q17)))) (Tropic.fork q5
                                    (nat_lit 12) (Tropic.fork q5 (nat_lit 10) (Tropic.fork q5 (nat_lit 9) (fun (h : ℕ) => q6) fun (h : ℕ) => Tropic.Op.sub q5 q18 q2) (Tropic.fork q5 (nat_lit 11) (fun (h : ℕ) => q18) fun (h : ℕ) =>
                                    Tropic.Op.sub q5 q18 q19)) (Tropic.fork q5 (nat_lit 14) (Tropic.fork q5 (nat_lit 13) (fun (h : ℕ) => q19) fun (h : ℕ) => Tropic.Op.sub q5 q8 (Tropic.Op.sub q5 q18 q19)) (Tropic.fork q5 (nat_lit 15) (fun
                                    (h : ℕ) => q12) (Tropic.fork q5 (nat_lit 16) (fun (h : ℕ) => Tropic.Op.sub q5 q19 q12) fun (h : ℕ) => Tropic.Step.cost q5 q6)))) }
                                  have q21 := Tropic.spot_intro q5 q20 10 (Tropic.Op.sub q5 q18 q2) 21 rfl rfl
                                  have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q5 q20 3 q2 21 rfl rfl) _ _ (Tropic.spot_intro q5 q20 11 q18 21 rfl rfl) (Tropic.Op.subRow q5 q18 q2)
                                  have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q20 12 _ 21 rfl rfl) _ _ (Tropic.spot_intro q5 q20 13 q19 21 rfl rfl) _ _ (Tropic.spot_intro q5 q20 11 q18 21 rfl rfl)
                                    (Tropic.Op.subRow q5 q18 q19)
                                  have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q23
                                  have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 q13 _ (@Tropic.spot_intro q5 q20 4 q13 21 rfl rfl) q12 _ (@Tropic.spot_intro q5 q20 15 q12 21 rfl rfl) q2 _
                                    (Tropic.spot_intro q5 q20 3 q2 21 rfl rfl) (@Tropic.Op.subRow q5 q2 q12))) _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 16 _ 21 rfl rfl) q12 _
                                    (@Tropic.spot_intro q5 q20 15 q12 21 rfl rfl) q19 _ (Tropic.spot_intro q5 q20 13 q19 21 rfl rfl) (@Tropic.Op.subRow q5 q19 q12))
                                  have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 14 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 12 _ 21 rfl rfl) q8 _
                                    (@Tropic.spot_intro q5 q20 2 q8 21 rfl rfl) (@Tropic.Op.subRow q5 q8 _))) _ q25
                                  have q27 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26)
                                  have q28 := Tropic.Lin.ofGood _ _ true q13 false _ _ q21 (Tropic.Op.maxX q5 q2 q19)
                                  have q29 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.spot (Nat.pow 21 10)) q28
                                  let q32 := Tropic.Step.two q5
                                  have q36 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q12) (@Iff.refl _) (@Band.sl_nn H κ₂ E G V v.toBand x)
                                  have q49 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q5 q20 14 _ 21 rfl rfl) (@Tropic.Op.maxX q5 _ q19)
                                  have q59 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl)
                                  have q60 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q59)
                                  have q63 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q20 7 2 21 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
                                  have q64 := Tropic.Lin.rzPlus _ _ _ q63 _ (@Tropic.Lin.rzPlus q5 q20 _ (@Tropic.Lin.radd q5 q20 q17 _ (@Tropic.spot_intro q5 q20 8 q17 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 6 _ 21 rfl rfl) _ _
                                    (Tropic.spot_intro q5 q20 7 2 21 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q20 q15 _ (Tropic.spot_intro q5 q20 5 q15 21 rfl rfl) q6 _ (@Tropic.spot_intro q5 q20 9 q6 21 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 q20 6 _ 21 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
                                  have q68 := Tropic.spot_intro q5 q20 6 (Scale.v G) 21 rfl rfl
                                  have q73 := fun (q71 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q71)
                                  have q81 := Tropic.spot_intro q5 q20 17 (Tropic.Step.cost q5 q6) 21 rfl rfl
                                  have q82 := Tropic.Mag.marked _ _ _ _ _ q81 (Tropic.Mag.rootMark q5 q6)
                                  have q85 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q20 _ q63 _ (@Tropic.Lin.radd q5 q20 q17 _ (@Tropic.spot_intro q5 q20 8 q17 21 rfl rfl) _ _ q68 _ _
                                    (Tropic.spot_intro q5 q20 7 2 21 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                  have q86 := @Iff.mp _ (Tropic.Good q5 true true q17) (Tropic.Op.leSub q5 2 (Scale.v G)) (Scale.two_le G)
                                  have q87 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q20 8 q17 21 rfl rfl) q86
                                  have q90 := fun (q84 : ¬Tropic.Promo q5 true q7 (Scale.v G)) => have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q68 q84)
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q87 :); (Tropic.Lin.finish q5 q20 true q7 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                    (Tropic.Pack.spot (Nat.pow 21 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot
                                                                                                    (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q88) 1
                                                                                                    (@Tropic.checked q5 q20 _ 21 rfl rfl) (Tropic.Step.pos_one q5) :)
                                  have q91 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90)
                                  have q92 := Tropic.Step.cmp_link _ q32 _ _ q91 (Tropic.Step.cmp_z _ _ _ _ q36)
                                  have q104 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q90)
                                  have q108 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q59)
                                  have q109 := Tropic.Mag.scaleLB _ _ (Scale.v H) _ _ (Tropic.spot_intro q5 q20 0 q14 21 rfl rfl)
                                  have q143 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))) 21 rfl rfl
                                  have q145 := fun (q1 : ¬Scale.Tiny G q2) => have q35 := (fun (q34 : ¬Tropic.Cmp q5 (Scale.v G) q7 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q39 := (fun (q33 : Tropic.Cmp q5 q32 q2 q12) => have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q5 q20 15 q12 21 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Band.sl_nn H κ₂ E G V _ x)) (Tropic.Step.cmp_link _ _ _ _ q33 q37) _
                                    (@Tropic.Mag.plus q5 q20 _ _ (@Tropic.Mag.weak q5 q20 _ _ q7 _ (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) q2 _ (Tropic.spot_intro q5 q20 3 q2 21 rfl rfl) (Classical.byContradiction q35)
                                    (Tropic.Step.cmp_z _ _ _ _ q36) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q20 _ q32 q2 _ (Tropic.spot_intro q5 q20 3 q2 21 rfl rfl) q12 _ (Tropic.spot_intro q5 q20 15 q12 21 rfl rfl) q33 q37
                                    (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q20 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                    (Tropic.spot_intro q5 q20 15 q12 21 rfl rfl) q39 :); have q45 := (fun (q31 : ¬Tropic.Cmp q5 q32 q2 q13) => have q41 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                    (Tropic.spot_intro q5 q20 4 q13 21 rfl rfl) q31 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) q40 (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 21 4))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ q2 _ (@Tropic.Lin.radd q5 q20 q13 _ (@Tropic.spot_intro q5 q20 4 q13 21 rfl rfl) q12 _
                                    (@Tropic.spot_intro q5 q20 15 q12 21 rfl rfl) q2 _ (Tropic.spot_intro q5 q20 3 q2 21 rfl rfl) (@Tropic.Op.subRow q5 q2 q12))) _ q42 :); (Tropic.Lin.finish q5 q20 false q2 true (Tropic.Pack.spot
                                    (Nat.pow 21 3)) (Tropic.spot_intro q5 q20 3 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) q43 0
                                    (@Tropic.checked q5 q20 _ 21 rfl rfl) q37 :) :); have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q37 :); have q47 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q19 q12) true
                                    (Tropic.Op.minComp q5 q2 q19 q46) :); have q48 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q5 q20 16 _ 21 rfl rfl) q47 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                    (Nat.pow 21 14)) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) q48 :); have q55 := (fun (q52 : Tropic.Good q5 true true q13) => have q53 := (Tropic.Step.sign_zero _ q13
                                    (Tropic.Op.minX q5 q2 q19) q52 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q37 q53 :) :); have q57 := (fun (q11 : ¬Tropic.Promo q5 true q13 q8) =>
                                    have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q20 2 q8 21 rfl rfl) q11 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q30 _ q50 :);
                                    (Tropic.Lin.finish q5 q20 true q13 true (Tropic.Pack.spot (Nat.pow 21 4)) (@Tropic.spot_intro q5 _ 4 q13 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 21 16)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))))) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 21 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16)))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q51) 0
                                    (@Tropic.checked q5 q20 _ 21 rfl rfl) q55 :) :); have q58 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57) :); have q79 := (fun (q70 : Tropic.Cmp q5 q32 q14 q7) =>
                                    have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q14 21 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) q70 q73 (Tropic.Mag.twoMark q5 q6) :);
                                    have q75 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q14 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q60 _ q74) (@Tropic.checked q5 q20 _ 21 rfl rfl) :);
                                    have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q20 3 q2 21 rfl rfl) (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q36) q75 :);
                                    have q77 := (Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.plus q5 q20 q6 _ (@Tropic.Mag.weak q5 q20 q6 q32 q2 _ (Tropic.spot_intro q5 q20 3 q2 21 rfl rfl) q13 _ (Tropic.spot_intro q5 q20 4 q13 21 rfl rfl)
                                    (Classical.byContradiction q45) q37 (Tropic.Mag.twoMark q5 q6)) _ (@Tropic.Mag.weak q5 q20 q6 q32 q13 _ (Tropic.spot_intro q5 q20 4 q13 21 rfl rfl) q8 _ (Tropic.spot_intro q5 q20 2 q8 21 rfl rfl) q58 q46
                                    (Tropic.Mag.twoMark q5 q6))) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 2 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) q10
                                    (Tropic.Step.cmp_link _ q32 _ _ q58 q46) _ q77 (@Tropic.checked q5 q20 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :); have q80 := (Tropic.Mag.weak _ _ _ q32 _ _
                                    (Tropic.spot_intro q5 q20 0 q14 21 rfl rfl) _ _ q68 (Tropic.Step.cost_ub _ _ q79) q73 (Tropic.Mag.twoMark q5 q6) :); have q112 := (fun (q66 : ¬Tropic.Good q5 false false q6) =>
                                    have q83 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q5 q20 9 q6 21 rfl rfl) _ _ q81 (Tropic.Step.cost_lb q5 q6) q66 (Tropic.Mag.twoMark q5 q6) :); have q99 := (fun (q69 : Tropic.Cmp q5 q32
                                    (Scale.v G) q6) => have q93 := (Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ (Tropic.spot_intro q5 q20 9 q6 21 rfl rfl) q69 q92 (Tropic.Mag.twoMark q5 q6) :); have q94 := (Tropic.Mag.plus _ _ _ _
                                    (Tropic.Mag.plus _ _ _ _ q80 _ q82) _ (Tropic.Mag.plus _ _ _ _ q83 _ q93) :); have q95 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q14 21 rfl rfl) _ q94
                                    (@Tropic.checked q5 q20 _ 21 rfl rfl) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q20 3 q2 21 rfl rfl) (Classical.byContradiction q35)
                                    (Tropic.Step.cmp_z _ _ _ _ q36) q95 :); have q97 := (Tropic.Mag.plus _ _ _ _ q96 _ (@Tropic.Mag.plus q5 q20 q6 _ (@Tropic.Mag.weak q5 q20 q6 q32 q2 _ (Tropic.spot_intro q5 q20 3 q2 21 rfl rfl) q13 _
                                    (Tropic.spot_intro q5 q20 4 q13 21 rfl rfl) (Classical.byContradiction q45) q37 (Tropic.Mag.twoMark q5 q6)) _ (@Tropic.Mag.weak q5 q20 q6 q32 q13 _ (Tropic.spot_intro q5 q20 4 q13 21 rfl rfl) q8 _
                                    (Tropic.spot_intro q5 q20 2 q8 21 rfl rfl) q58 q46 (Tropic.Mag.twoMark q5 q6))) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 2 q8 21 rfl rfl) _ _
                                    (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) q10 (Tropic.Step.cmp_link _ q32 _ _ q58 q46) _ q97 (@Tropic.checked q5 q20 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :) :);
                                    have q100 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q20 9 q6 21 rfl rfl) q99 :); have q106 := (fun (q67 : ¬Tropic.Promo q5 true (Scale.v G) q15) =>
                                    have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q20 5 q15 21 rfl rfl) q67 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q100
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ _ _ (@Tropic.Lin.radd q5 q20 q15 _
                                    (Tropic.spot_intro q5 q20 5 q15 21 rfl rfl) q6 _ (Tropic.spot_intro q5 q20 9 q6 21 rfl rfl) _ _ q68 (@Tropic.Op.subRow q5 _ q6))) _ q102 :); (Tropic.Lin.finish q5 q20 true (Scale.v G) true
                                    (Tropic.Pack.spot (Nat.pow 21 6)) q68 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) q103 0 (@Tropic.checked q5 q20 _ 21 rfl rfl) q104 :) :);
                                    have q107 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q106) :); have q110 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q108 _ q109) _ (@Tropic.Mag.plus q5 q20 _ _
                                    (@Tropic.Mag.weak q5 q20 _ q32 q14 _ (Tropic.spot_intro q5 q20 0 q14 21 rfl rfl) _ _ q68 (Tropic.Step.cost_ub _ _ q79) q73 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q20 _ q32 _ _ q68 q15 _
                                    (Tropic.spot_intro q5 q20 5 q15 21 rfl rfl) q107 q92 (@Tropic.Mag.twoMark q5 _))) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 5 q15 21 rfl rfl) _ _
                                    (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) (@fine G H κ C κ₂ E D V O v))) (Tropic.Step.cmp_link _ q32 _ _ q107 q92) _ q110
                                    (@Tropic.checked q5 q20 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :) :); have q113 := (Tropic.Step.of_zero q5 q6 true (Classical.byContradiction q112) :); have q114 := (fun
                                    (q65 : Tropic.Promo q5 true q7 q6) => Tropic.Step.promo_sign _ _ _ _ q65 q113 :); have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q20 9 q6 21 rfl rfl) q114 :);
                                    have q116 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q115 :); have q120 := (fun (q62 : ¬Tropic.Promo q5 true q7 q15) =>
                                    have q117 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q20 5 q15 21 rfl rfl) q62 :); have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q87
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q117 :); (Tropic.Lin.finish q5 q20 true q7 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 2))) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Lin.plus _ _ _ _ _ q116 _ q118) 1 (@Tropic.checked q5 q20 _ 21 rfl rfl)
                                    (Tropic.Step.pos_one q5) :) :); have q121 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q120) :); have q122 := (Tropic.Step.cmp_link _ q32 _ _ q121 (Tropic.Step.cmp_z _ _ _ _ q36) :);
                                    have q127 := (fun (q125 : Tropic.Cmp q5 q32 (Scale.v G) q6) => Tropic.Step.cmp_link _ _ _ _ q125 q92 (Classical.byContradiction q112) :); have q128 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                    (Tropic.spot_intro q5 q20 9 q6 21 rfl rfl) q127 :); have q133 := (fun (q124 : ¬Tropic.Promo q5 true (Scale.v G) q15) => have q129 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                    (Tropic.spot_intro q5 q20 5 q15 21 rfl rfl) q124 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q128 (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 21 5))) q129 :); have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ _ _ (@Tropic.Lin.radd q5 q20 q15 _ (Tropic.spot_intro q5 q20 5 q15 21 rfl rfl) q6 _
                                    (Tropic.spot_intro q5 q20 9 q6 21 rfl rfl) _ _ q68 (@Tropic.Op.subRow q5 _ q6))) _ q130 :); (Tropic.Lin.finish q5 q20 true (Scale.v G) true (Tropic.Pack.spot (Nat.pow 21 6)) q68 (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) q131 0 (@Tropic.checked q5 q20 _ 21 rfl rfl) q104 :) :); have q134 := (Tropic.Step.promo_cmp _ _ _ _
                                    (Classical.byContradiction q133) :); have q135 := (Tropic.Mag.weak _ _ _ q32 _ _ q68 _ _ (Tropic.spot_intro q5 q20 5 q15 21 rfl rfl) q134 q92 (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q138 := (fun
                                    (q61 : ¬Tropic.Cmp q5 q32 q14 q7) => have q123 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q5 q20 0 q14 21 rfl rfl) _ _ q68 (Tropic.Step.cost_ub _ _ q61) q73 (Tropic.Mag.twoMark q5
                                    (Scale.v H)) :); have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q108 _ q109) _ (Tropic.Mag.plus _ _ _ _ q123 _ q135) :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q5 q20 5 q15 21 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _)
                                    (@fine G H κ C κ₂ E D V O v))) q122 _ q136 (@Tropic.checked q5 q20 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q137 :) :); have q139 := (Tropic.Mag.weak _ _ _ _ _ _
                                    (Tropic.spot_intro q5 q20 0 q14 21 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) (Classical.byContradiction q138) q73 (Tropic.Mag.twoMark q5 q6) :); have q140 := (Tropic.Mag.forceMark _ _ _ _ _
                                    (Tropic.spot_intro q5 q20 0 q14 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q60 _ q139) (@Tropic.checked q5 q20 _ 21 rfl rfl) :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _
                                    (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q20 3 q2 21 rfl rfl) (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q36) q140 :);
                                    have q142 := (Tropic.Mag.plus _ _ _ _ q141 _ (@Tropic.Mag.plus q5 q20 q6 _ (@Tropic.Mag.weak q5 q20 q6 q32 q2 _ (Tropic.spot_intro q5 q20 3 q2 21 rfl rfl) q13 _ (Tropic.spot_intro q5 q20 4 q13 21 rfl rfl)
                                    (Classical.byContradiction q45) q37 (Tropic.Mag.twoMark q5 q6)) _ (@Tropic.Mag.weak q5 q20 q6 q32 q13 _ (Tropic.spot_intro q5 q20 4 q13 21 rfl rfl) q8 _ (Tropic.spot_intro q5 q20 2 q8 21 rfl rfl) q58 q46
                                    (Tropic.Mag.twoMark q5 q6))) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 2 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q7 21 rfl rfl) q10
                                    (Tropic.Step.cmp_link _ q32 _ _ q58 q46) _ q142 q143 :); (Tropic.Mag.finish _ _ q144 :)
                                  exact Classical.byContradiction q145))

theorem tight_south : v.Tight v.south := ⟨le_rfl,v.ord,v.sl_south⟩
theorem tight_north : v.Tight v.north := ⟨v.ord,le_rfl,v.sl_north⟩

theorem toll_tight (h : v.Tight x) : v.toll x ≤ₐ[H.res G.v] 0 :=
  (v.tight_iff.mp h).2.2

theorem tight_inf (h : v.Tight x) (k : v.Tight y) : v.Tight (x ⊓ y) :=
  v.tight_iff.mpr ⟨le_inf h.1 k.1, inf_le_left.trans h.2.1, by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := toll v (x ⊓ y)
     have q4 := @Scale.instIsStrictOrderedRingR H
     let q5 : Tropic.Kit := { K := Scale.R H, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
     let q6 := q2 - 0
     let q7 := max q6 0
     let q8 := Tropic.Step.zero q5
     let q9 := Tropic.Op.sub q5 q7 q8
     let q10 := toll v y
     let q11 := q10 - 0
     let q12 := max q11 0
     let q13 := Tropic.Step.one q5
     let q14 := toll v x
     let q15 := q14 - 0
     let q16 : (Tropic.Basis q5) := { base := 43, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q13) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => q9) fun h => q6)))
                                        (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q8) fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q7 q6) (Tropic.fork q5 8 (fun h => toll v (x ⊔ y)) fun h => q2 + toll v (x ⊔ y)))))
                                        (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q14) fun h => q10) (Tropic.fork q5 12 (fun h => q14 + q10) (Tropic.fork q5 13 (fun h => q2 + toll v (x ⊔ y) - (q14 + q10)) fun h =>
       Tropic.Op.sub q5 (max (q2 + toll v (x ⊔ y) - (q14 + q10)) 0) (q2 + toll v (x ⊔ y) - (q14 + q10))))) (Tropic.fork q5 17 (Tropic.fork q5 15 (fun h => max (q2 + toll v (x ⊔ y) - (q14 + q10)) 0) (Tropic.fork q5 16 (fun h => q15) fun h =>
       Tropic.Op.sub q5 (max q15 0) q15)) (Tropic.fork q5 18 (fun h => max q15 0) (Tropic.fork q5 19 (fun h => q11) fun h => Tropic.Op.sub q5 q12 q11)))) }
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q8 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 6 q2 43 rfl rfl) (Tropic.Op.subRow q5 q2 q8)
     have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q16 7 _ 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q6 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
     have q20 := Tropic.spot_intro q5 q16 12 (q14 + q10) 43 rfl rfl
     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 10 q14 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 11 q10 43 rfl rfl) _ _ q20 rfl
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q2 _ (Tropic.spot_intro q5 q16 6 q2 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 8 _ 43 rfl rfl) _ _
       (@Tropic.spot_intro q5 q16 9 _ 43 rfl rfl) rfl)) _ q21
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q9 _ (@Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) q8 _ (Tropic.spot_intro q5 q16 5 q8 43 rfl rfl) q7 _ (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl)
       (@Tropic.Op.subRow q5 q7 q8))) _ q22
     have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 16 q15 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q8 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 10 q14 43 rfl rfl) (Tropic.Op.subRow q5 q14 q8)
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 14 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 13 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 15 _ 43 rfl rfl)
       (@Tropic.Op.subRow q5 _ _))) _ q24
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 13 _ 43 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q5 q16 9 _ 43 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ q25
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 19 q11 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q8 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 11 q10 43 rfl rfl) (Tropic.Op.subRow q5 q10 q8)
     have q28 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 20 _ 43 rfl rfl) q11 _ (Tropic.spot_intro q5 q16 19 q11 43 rfl rfl) q12 _
       (@Tropic.spot_intro q5 q16 0 q12 43 rfl rfl) (@Tropic.Op.subRow q5 q12 q11)))
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 17 _ 43 rfl rfl) q15 _ (Tropic.spot_intro q5 q16 16 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 18 _ 43 rfl rfl)
       (@Tropic.Op.subRow q5 _ q15))) _ q28
     have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q23) _ (Tropic.Lin.rzPlus _ _ _ q26 _ q29)
     let q33 := Tropic.Step.two q5
     have q34 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q9 _ (@Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) q8 _ (Tropic.spot_intro q5 q16 5 q8 43 rfl rfl) q7 _
       (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) (@Tropic.Op.subRow q5 q7 q8)))
     have q35 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q16 5 q8 43 rfl rfl) rfl
     have q40 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.res H (Scale.v G)) q13 q12) (@Iff.refl _) (toll_tight _ k)
     have q49 := Tropic.spot_intro q5 q16 8 (toll v (x ⊔ y)) 43 rfl rfl
     have q50 := Tropic.Lin.ofGood _ _ true q9 false _ _ q49 (@toll_nonneg G H D κ C κ₂ E V O v (x ⊔ y))
     have q63 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q16 14 _ 43 rfl rfl) (@Tropic.Op.maxX q5 _ q8)
     have q66 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q16 20 _ 43 rfl rfl) (Tropic.Op.maxX q5 q11 q8)
     have q68 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q16 17 _ 43 rfl rfl) (Tropic.Op.maxX q5 q15 q8)
     have q80 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))))) 43 rfl rfl
     have q82 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) q2 0) => have q39 := (fun (q38 : ¬Tropic.Cmp q5 (Scale.res H (Scale.v G)) q13 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q39) (Tropic.Step.cmp_z _ _ _ _ q40) :); have q43 := (fun (q32 : ¬Tropic.Cmp q5 q33 q7 q9) => have q36 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) q32 :);
       have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 5)) q35 (Tropic.Pack.spot (Nat.pow 43 3)) q36 :); (Tropic.Lin.finish q5 q16 false q7 false (Tropic.Pack.spot (Nat.pow 43 2))
       (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q37) 0 (@Tropic.checked q5 q16 _ 43 rfl rfl) q41 :) :); have q45 := (fun
       (q31 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q41 (Tropic.Op.maxComp q5 q6 q8 q31) :); have q46 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q45) :); have q47 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q5 q16 7 _ 43 rfl rfl) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q30) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 7))) q47 :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) (Classical.byContradiction q39)
       (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.rootMark q5 (Scale.res H (Scale.v G))) :); have q55 := (fun (q51 : Tropic.Promo q5 true q9 (max (q2 + toll v (x ⊔ y) - (q14 + q10)) 0)) => have q53 := (Tropic.Mag.plus _ _ _ _ q52 _
       (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q33 q7 _ (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) (Classical.byContradiction q43) q41 (@Tropic.Mag.twoMark q5 _)) _
       (@Tropic.Mag.weak q5 q16 _ q33 q9 _ (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 15 _ 43 rfl rfl) (@Tropic.Step.promo_cmp q5 q9 _ _ q51) (@Tropic.Step.cmp_link q5 q33 q7 q9
       (Classical.byContradiction q43) q41) (@Tropic.Mag.twoMark q5 _))) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 15 _ 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q13 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@toll_comp G H D κ C κ₂ E V O v x y)) (@Tropic.Step.cmp_link q5 q33 q9 _ (@Tropic.Step.promo_cmp q5 q9 _ _ q51) (@Tropic.Step.cmp_link q5 q33 q7 q9 (Classical.byContradiction q43) q41)) _ q53
       (@Tropic.checked q5 q16 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 15 _ 43 rfl rfl) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 43 8)) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) q56 :); have q61 := (fun (q58 : Tropic.Promo q5 true q9 (max q15 0)) => have q59 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q5 q16 _ _
       (@Tropic.Mag.weak q5 q16 _ q33 q7 _ (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) (Classical.byContradiction q43) q41 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q16 _ q33 q9 _
       (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 18 _ 43 rfl rfl) (@Tropic.Step.promo_cmp q5 q9 _ _ q58) (@Tropic.Step.cmp_link q5 q33 q7 q9 (Classical.byContradiction q43) q41)
       (@Tropic.Mag.twoMark q5 _))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 18 _ 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q13 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@toll_tight G H D κ C κ₂ E V O v x h)) (@Tropic.Step.cmp_link q5 q33 q9 _ (@Tropic.Step.promo_cmp q5 q9 _ _ q58) (@Tropic.Step.cmp_link q5 q33 q7 q9 (Classical.byContradiction q43) q41)) _ q59
       (@Tropic.checked q5 q16 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 18 _ 43 rfl rfl) q61 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 43 14)) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) q62 :); have q74 := (fun (q71 : Tropic.Good q5 true true q9) => have q72 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 q8) q71 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q41 q72 :) :); have q76 := (fun (q3 : ¬Tropic.Promo q5 true q9 q12) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q12 43 rfl rfl) q3 :);
       have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) q65 (Tropic.Pack.spot (Nat.pow 43 20)) q66 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 17)) q68 _ q67 :);
       have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q48 _ q57) _ (Tropic.Lin.plus _ _ _ _ _ q64 _ q69) :); (Tropic.Lin.finish q5 q16 true q9 true (Tropic.Pack.spot (Nat.pow 43 3))
       (@Tropic.spot_intro q5 _ 3 q9 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot
       (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 43 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 43 17)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.spot (Nat.pow 43 20)))))) q70 0 (@Tropic.checked q5 q16 _ 43 rfl rfl) q74 :) :); have q77 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q76) :); have q78 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q41 :); have q79 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q33 q7 _
       (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) (Classical.byContradiction q43) q41 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q16 _ q33 q9 _
       (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) q12 _ (Tropic.spot_intro q5 q16 0 q12 43 rfl rfl) q77 q78 (@Tropic.Mag.twoMark q5 _))) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q12 43 rfl rfl) _ _
       (Tropic.spot_intro q5 q16 1 q13 43 rfl rfl) q40 (Tropic.Step.cmp_link _ q33 _ _ q77 q78) _ q79 q80 :); (Tropic.Mag.finish _ _ q81 :)
     exact Classical.byContradiction q82)⟩

theorem tight_sup (h : v.Tight x) (k : v.Tight y) : v.Tight (x ⊔ y) :=
  v.tight_iff.mpr ⟨h.1.trans le_sup_left, sup_le h.2.1 k.2.1, by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := toll v (x ⊔ y)
     have q4 := @Scale.instIsStrictOrderedRingR H
     let q5 : Tropic.Kit := { K := Scale.R H, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
     let q6 := q2 - 0
     let q7 := max q6 0
     let q8 := Tropic.Step.zero q5
     let q9 := Tropic.Op.sub q5 q7 q8
     let q10 := toll v y
     let q11 := q10 - 0
     let q12 := max q11 0
     let q13 := Tropic.Step.one q5
     let q14 := toll v x
     let q15 := q14 - 0
     let q16 : (Tropic.Basis q5) := { base := 43, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q13) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => q9) fun h => q6)))
                                        (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q8) fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q7 q6) (Tropic.fork q5 8 (fun h => toll v (x ⊓ y)) fun h => toll v (x ⊓ y) + q2))))
                                        (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q14) fun h => q10) (Tropic.fork q5 12 (fun h => q14 + q10) (Tropic.fork q5 13 (fun h => toll v (x ⊓ y) + q2 - (q14 + q10)) fun h =>
       Tropic.Op.sub q5 (max (toll v (x ⊓ y) + q2 - (q14 + q10)) 0) (toll v (x ⊓ y) + q2 - (q14 + q10))))) (Tropic.fork q5 17 (Tropic.fork q5 15 (fun h => max (toll v (x ⊓ y) + q2 - (q14 + q10)) 0) (Tropic.fork q5 16 (fun h => q15) fun h =>
       Tropic.Op.sub q5 (max q15 0) q15)) (Tropic.fork q5 18 (fun h => max q15 0) (Tropic.fork q5 19 (fun h => q11) fun h => Tropic.Op.sub q5 q12 q11)))) }
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q8 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 6 q2 43 rfl rfl) (Tropic.Op.subRow q5 q2 q8)
     have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q16 7 _ 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q6 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
     have q20 := Tropic.spot_intro q5 q16 12 (q14 + q10) 43 rfl rfl
     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 10 q14 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 11 q10 43 rfl rfl) _ _ q20 rfl
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 8 _ 43 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 6 q2 43 rfl rfl) _ _
       (@Tropic.spot_intro q5 q16 9 _ 43 rfl rfl) rfl)) _ q21
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q9 _ (@Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) q8 _ (Tropic.spot_intro q5 q16 5 q8 43 rfl rfl) q7 _ (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl)
       (@Tropic.Op.subRow q5 q7 q8))) _ q22
     have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 16 q15 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q8 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 10 q14 43 rfl rfl) (Tropic.Op.subRow q5 q14 q8)
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 14 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 13 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 15 _ 43 rfl rfl)
       (@Tropic.Op.subRow q5 _ _))) _ q24
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 13 _ 43 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q5 q16 9 _ 43 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ q25
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 19 q11 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q8 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 11 q10 43 rfl rfl) (Tropic.Op.subRow q5 q10 q8)
     have q28 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 20 _ 43 rfl rfl) q11 _ (Tropic.spot_intro q5 q16 19 q11 43 rfl rfl) q12 _
       (@Tropic.spot_intro q5 q16 0 q12 43 rfl rfl) (@Tropic.Op.subRow q5 q12 q11)))
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 17 _ 43 rfl rfl) q15 _ (Tropic.spot_intro q5 q16 16 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 18 _ 43 rfl rfl)
       (@Tropic.Op.subRow q5 _ q15))) _ q28
     have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q23) _ (Tropic.Lin.rzPlus _ _ _ q26 _ q29)
     let q33 := Tropic.Step.two q5
     have q34 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q9 _ (@Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) q8 _ (Tropic.spot_intro q5 q16 5 q8 43 rfl rfl) q7 _
       (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) (@Tropic.Op.subRow q5 q7 q8)))
     have q35 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q16 5 q8 43 rfl rfl) rfl
     have q40 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.res H (Scale.v G)) q13 q12) (@Iff.refl _) (toll_tight _ k)
     have q49 := Tropic.spot_intro q5 q16 8 (toll v (x ⊓ y)) 43 rfl rfl
     have q50 := Tropic.Lin.ofGood _ _ true q9 false _ _ q49 (@toll_nonneg G H D κ C κ₂ E V O v (x ⊓ y))
     have q63 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q16 14 _ 43 rfl rfl) (@Tropic.Op.maxX q5 _ q8)
     have q66 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q16 20 _ 43 rfl rfl) (Tropic.Op.maxX q5 q11 q8)
     have q68 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q16 17 _ 43 rfl rfl) (Tropic.Op.maxX q5 q15 q8)
     have q80 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))))) 43 rfl rfl
     have q82 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) q2 0) => have q39 := (fun (q38 : ¬Tropic.Cmp q5 (Scale.res H (Scale.v G)) q13 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q39) (Tropic.Step.cmp_z _ _ _ _ q40) :); have q43 := (fun (q32 : ¬Tropic.Cmp q5 q33 q7 q9) => have q36 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) q32 :);
       have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 5)) q35 (Tropic.Pack.spot (Nat.pow 43 3)) q36 :); (Tropic.Lin.finish q5 q16 false q7 false (Tropic.Pack.spot (Nat.pow 43 2))
       (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q37) 0 (@Tropic.checked q5 q16 _ 43 rfl rfl) q41 :) :); have q45 := (fun
       (q31 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q41 (Tropic.Op.maxComp q5 q6 q8 q31) :); have q46 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q45) :); have q47 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q5 q16 7 _ 43 rfl rfl) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q30) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 7))) q47 :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) (Classical.byContradiction q39)
       (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.rootMark q5 (Scale.res H (Scale.v G))) :); have q55 := (fun (q51 : Tropic.Promo q5 true q9 (max (toll v (x ⊓ y) + q2 - (q14 + q10)) 0)) => have q53 := (Tropic.Mag.plus _ _ _ _ q52 _
       (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q33 q7 _ (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) (Classical.byContradiction q43) q41 (@Tropic.Mag.twoMark q5 _)) _
       (@Tropic.Mag.weak q5 q16 _ q33 q9 _ (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 15 _ 43 rfl rfl) (@Tropic.Step.promo_cmp q5 q9 _ _ q51) (@Tropic.Step.cmp_link q5 q33 q7 q9
       (Classical.byContradiction q43) q41) (@Tropic.Mag.twoMark q5 _))) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 15 _ 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q13 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@toll_comp G H D κ C κ₂ E V O v x y)) (@Tropic.Step.cmp_link q5 q33 q9 _ (@Tropic.Step.promo_cmp q5 q9 _ _ q51) (@Tropic.Step.cmp_link q5 q33 q7 q9 (Classical.byContradiction q43) q41)) _ q53
       (@Tropic.checked q5 q16 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 15 _ 43 rfl rfl) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 43 8)) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) q56 :); have q61 := (fun (q58 : Tropic.Promo q5 true q9 (max q15 0)) => have q59 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q5 q16 _ _
       (@Tropic.Mag.weak q5 q16 _ q33 q7 _ (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) (Classical.byContradiction q43) q41 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q16 _ q33 q9 _
       (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 18 _ 43 rfl rfl) (@Tropic.Step.promo_cmp q5 q9 _ _ q58) (@Tropic.Step.cmp_link q5 q33 q7 q9 (Classical.byContradiction q43) q41)
       (@Tropic.Mag.twoMark q5 _))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 18 _ 43 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q13 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@toll_tight G H D κ C κ₂ E V O v x h)) (@Tropic.Step.cmp_link q5 q33 q9 _ (@Tropic.Step.promo_cmp q5 q9 _ _ q58) (@Tropic.Step.cmp_link q5 q33 q7 q9 (Classical.byContradiction q43) q41)) _ q59
       (@Tropic.checked q5 q16 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 18 _ 43 rfl rfl) q61 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 43 14)) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) q62 :); have q74 := (fun (q71 : Tropic.Good q5 true true q9) => have q72 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 q8) q71 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q41 q72 :) :); have q76 := (fun (q3 : ¬Tropic.Promo q5 true q9 q12) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q12 43 rfl rfl) q3 :);
       have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) q65 (Tropic.Pack.spot (Nat.pow 43 20)) q66 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 17)) q68 _ q67 :);
       have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q48 _ q57) _ (Tropic.Lin.plus _ _ _ _ _ q64 _ q69) :); (Tropic.Lin.finish q5 q16 true q9 true (Tropic.Pack.spot (Nat.pow 43 3))
       (@Tropic.spot_intro q5 _ 3 q9 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot
       (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 43 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 43 17)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.spot (Nat.pow 43 20)))))) q70 0 (@Tropic.checked q5 q16 _ 43 rfl rfl) q74 :) :); have q77 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q76) :); have q78 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q41 :); have q79 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q33 q7 _
       (Tropic.spot_intro q5 q16 2 q7 43 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) (Classical.byContradiction q43) q41 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q16 _ q33 q9 _
       (Tropic.spot_intro q5 q16 3 q9 43 rfl rfl) q12 _ (Tropic.spot_intro q5 q16 0 q12 43 rfl rfl) q77 q78 (@Tropic.Mag.twoMark q5 _))) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q12 43 rfl rfl) _ _
       (Tropic.spot_intro q5 q16 1 q13 43 rfl rfl) q40 (Tropic.Step.cmp_link _ q33 _ _ q77 q78) _ q79 q80 :); (Tropic.Mag.finish _ _ q81 :)
     exact Classical.byContradiction q82)⟩

theorem pass_mono (h : v.Tight x) (k : v.Tight y) (l : x ≤ y) :
    v.pass x ≤ v.pass y :=
  inf_eq_left.mp (by rw [←v.pass_inf h k, inf_eq_left.mpr l])

theorem lift_one (a : O.Sub) : ∃ x, v.Tight x ∧ v.pass x = a := by
  obtain ⟨x,_,t,e⟩ := v.onto (y := fun _ : fixed Unit => a) (by exact fun I => plot_fun fun J r x a_1 => legal_auto a J)
  let i : (fixed Unit) := std ()
  exact ⟨_,t i,e i⟩

@[simp] theorem pass_south : v.pass v.south = ⊥ := by
  obtain ⟨x,t,e⟩ := v.lift_one ⊥
  exact bot_unique ((v.pass_mono v.tight_south t t.1).trans_eq e)
@[simp] theorem pass_north : v.pass v.north = ⊤ := by
  obtain ⟨x,t,e⟩ := v.lift_one ⊤
  exact top_unique (e.symm.trans_le (v.pass_mono t v.tight_north t.2.1))

def send (x) (_ : v.Tight x) := v.pass x

theorem legal_send : Legal v.send := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Sector V), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Band.Tight v.toBand (x i)), Plot x_1 → Plot fun i => send v (x i) (x_1 i) from fun I => plot_fun fun J r x a => plot_fun
    fun J_1 r x_1 a => h J_1 (fun j => x (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I x hx k hk => (?_ : Plot fun i => send v (x i) (k i))
  have hi : HFinite I := Testable.finite
  have : Testable (HFin (hcard I)) := by
    rw [testable_iff_card, hcard_hFin]
    exact testable_card _
  obtain ⟨f,g,h⟩ : ∃ (f : HFin (hcard I) ⟶ᵢ I) (g : I ⟶ᵢ HFin (hcard I)),
      ∀ i, f (g i) = i := by
    generalize (I : NSA.Obj) = J at hi ⊢
    (suffices q0 : ∀ (J : Type 3), Finite J → ∃ (f : Fin (Nat.card J) → J) (g : J → Fin (Nat.card J)), ∀ (i : J), f (g i) = i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q11 := HFin (hcard J)
        let q16 := Arr q11 J
        have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 J q2) => have q4 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q53 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
          (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q7 :);
          have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :);
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => Fin (Nat.card (q2 (q5.run i)))) (@Transfer.Prog.models_empty q5.stage) q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
          Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q5.run i)) q12 (Rep.reidx q3 q5) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q49 := (fun (q15 : NSA.Obj.El q16)
          (q17 : Reidx q5.stage) (q18 : (i : ShelfModel.Sample) → Fin (Nat.card (q2 (q5.run (q17.run i)))) → q2 (q5.run (q17.run i))) (q19 : Rep q17.stage q15 q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
          (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q5.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q5) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q11 _ (fun i => Fin (Nat.card (q2 (q5.run (q17.run i))))) q20 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 J) _ q20))) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q47 := (fun (q23 : NSA.Obj.El (Arr J q11)) (q24 : Reidx q17.stage)
          (q25 : (i : ShelfModel.Sample) → q2 (q5.run (q17.run (q24.run i))) → Fin (Nat.card (q2 (q5.run (q17.run (q24.run i)))))) (q26 : Rep q24.stage q23 q25) => have q45 := (fun (q27 : NSA.Obj.El J) (q28 : Reidx q24.stage)
          (q29 : (i : ShelfModel.Sample) → q2 (q5.run (q17.run (q24.run (q28.run i))))) (q30 : Rep q28.stage q27 q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q2 (q5.run (q17.run
          (q24.run (q28.run i)))))) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 J) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q28.stage)
          (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q17) q24) q28))) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q11 _ (fun i => Fin (Nat.card (q2 (q5.run (q17.run (q24.run (q28.run i))))))) (@Transfer.Prog.models_empty q28.stage) q32 :); have q34 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q17) q24) q28 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q5.run (q17.run (q24.run (q28.run i))))) q33 q34 :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ q15 _ (fun i => q18 (q24.run (q28.run i))) q35 (@Rep.reidx _ q16 _ q15 _ (@Rep.reidx _ q16 _ q15 q18 q19 q24) q28) :); have q37 := (Transfer.Prog.models_push _
          (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J _ (fun i => q2 (q5.run (q17.run (q24.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q11 _ (fun i => Fin (Nat.card (q2 (q5.run (q17.run (q24.run (q28.run i))))))) q37 q32 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J q11) _ q23 _ (fun i => q25
          (q28.run i)) q38 (Rep.reidx q26 q28) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q27 _ q29 q39 q30 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q11 q23 q27) _ q40 :);
          have q42 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type 3) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type 3) (fun ρ => ρ.1.2 → ρ.2) q16
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q11) J) q15) (ieval q23 q27) (fun i =>
          ⟨⟨⟨PUnit.unit, Fin (Nat.card (q2 (q5.run (q17.run (q24.run (q28.run i))))))⟩, q2 (q5.run (q17.run (q24.run (q28.run i))))⟩, q18 (q24.run (q28.run i))⟩) (fun i => q25 (q28.run i) (q29 i)) q36 q41 :);
          have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q11 J q15 (ieval q23 q27)) _ q42 :); (Transfer.tr_eq _ _ (ieval q15 (ieval q23 q27)) _ _ _ q43 q30 :) :); (@Transfer.tr_all q24.stage J (fun i => q2 (q5.run (q17.run
          (q24.run i)))) (fun i => ieval q15 (ieval q23 i) = i) (fun i i_1 => q18 (q24.run i) (q25 i i_1) = i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q17) q24) q45 :) :); (@Transfer.tr_ex q17.stage (Arr J q11) (fun i => q2 (q5.run
          (q17.run i)) → Fin (Nat.card (q2 (q5.run (q17.run i))))) (fun g => ∀ (i : NSA.Obj.El J), ieval q15 (ieval g i) = i) (fun i g => ∀ (i_1 : q2 (q5.run (q17.run i))), q18 i (g i_1) = i_1) q22 q47 :) :);
          have q50 := (@Transfer.tr_ex q5.stage q16 (fun i => Fin (Nat.card (q2 (q5.run i))) → q2 (q5.run i)) (fun f => ∃ g, ∀ (i : NSA.Obj.El J), ieval f (ieval g i) = i) (fun (i : ShelfModel.Sample) (f : Fin (Nat.card (q2
          (q5.run i))) → q2 (q5.run i)) => ∃ (g : q2 (q5.run i) → Fin (Nat.card (q2 (q5.run i)))), ∀ (i_1 : q2 (q5.run i)), f (g i_1) = i_1) q14 q49 :); have q52 := (Transfer.finish _ _ q50 (fun (q51 : ShelfModel.Sample) => q0 _
          (q6 q51)) :); (Transfer.doneBase q5.stage _ q52 :) :); (Transfer.dischargeProof _ _ _ hi _ q4 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q54 :)
        exact Transfer.doneClose _ _ q56); clear J hi; intro J hi)
    let := Fintype.ofFinite J
    rw [Nat.card_eq_fintype_card]
    exact ⟨_,_,(Fintype.equivFin J).left_inv⟩
  have lx := hx.asLegal
  let y j := v.pass (x (f j))
  have ly : Legal y := v.pass_legal (x := fun j => x (f j)) (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (lx J) (Plot.app (legal_ieval_const f J) ‹Plot x_1›)) (fun _ => k _)
  apply plot_iff_legal.mpr
  simpa only [send,y,h] using (show Legal (fun i => y (g i)) by exact fun I_1 => plot_fun fun J r x a => Plot.app (ly J) (Plot.app (legal_ieval_const g J) ‹Plot x›))

-- Keep uniform Small hypotheses
set_option linter.unusedSectionVars false
open IPred
variable {I : NSA.Obj.{0}} [G.Small I] [H.Small I]
variable {z : I → V.Sector}

open Classical in
def partials (z : I → V.Sector) (p : IPred I) :=
  v.south ⊔ Sector.join (fun i => if i ∈ p then z i else ⊥)
theorem legal_partials : Legal (@partials G H D κ C κ₂ E V O v) := by
  unfold partials; exact fun I => plot_fun (α := fun i => Obj) (β := fun i x => [Scale.Small H x] → (NSA.Obj.El x → Sector V) → NSA.Obj.El (IPred x) → Sector V) fun J r x a => plot_fun (α := fun i => Scale.Small H (x i)) (β := fun i x_1 =>
    (NSA.Obj.El (x i) → Sector V) → NSA.Obj.El (IPred (x i)) → Sector V) fun J_1 r x_1 a => plot_fun (α := fun i => NSA.Obj.El (x (ieval r i)) → Sector V) (β := fun i x_2 => NSA.Obj.El (IPred (x (ieval r i))) → Sector V)
    fun J_2 r_1 x_2 a => plot_fun (α := fun i => NSA.Obj.El (IPred (x (ieval r (ieval r_1 i))))) (β := fun i x => Sector V) fun J_3 r_2 x_3 a => Plot.app (α := fun i => Sector V) (β := fun i x => Sector V) (Plot.app (α := fun i => Sector V)
    (β := fun i x => Sector V → Sector V) (Plot.app (α := fun i => HX.Obj E) (β := fun i x => Sector x → Sector x → Sector x) (Sector.legal_sup J_3) (legal_auto V J_3)) (legal_auto v.south J_3)) (x := fun i => Sector.join (I := x (ieval r
    (ieval r_1 (ieval r_2 i)))) fun i_1 => ite (i_1 ∈ x_3 i) (h := Classical.propDecidable (i_1 ∈ x_3 i)) (x_2 (ieval r_2 i) i_1) ⊥) (Plot.app (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 i)))) → Sector V) (β := fun i x =>
    Sector V) (f := fun i => Sector.join) (Plot.app (α := fun i => Scale.Small H (x (ieval r (ieval r_1 (ieval r_2 i))))) (β := fun i x_4 => (NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 i)))) → Sector V) → Sector V) (Plot.app
    (α := fun i => Obj) (β := fun i x => [Scale.Small H x] → (NSA.Obj.El x → Sector V) → Sector V) (Plot.app (α := fun i => HX.Obj E) (β := fun i x => {I : Obj.{0}} → [Scale.Small H I] → (NSA.Obj.El I → Sector x) → Sector x)
    (Sector.legal_join J_3) (legal_auto V J_3)) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 i)))) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => Obj) (T := internalSpace Dyn) (f := fun x_4 => x) (Plot.asLegal (α := fun i =>
    Obj) ‹Plot (α := fun i => Obj) (S := internalSpace Dyn) x› J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x =>
    NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (x := fun i => x_1 (ieval r_1 (ieval r_2 i))) (plot_proof
    (p := fun i => Scale.Small H (x (ieval r (ieval r_1 (ieval r_2 i))))) fun i => x_1 (ieval r_1 (ieval r_2 i)))) (x := fun i i_1 => ite (i_1 ∈ x_3 i) (h := Classical.propDecidable (i_1 ∈ x_3 i)) (x_2 (ieval r_2 i) i_1) ⊥) (plot_fun
    (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 i))))) (β := fun i x => Sector V) fun J_4 r_3 x_4 a => @plot_ite _ (fun i => Sector V) _ _ (fun i => Membership.mem (γ := NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2
    (ieval r_3 i))))))) (x_3 (ieval r_3 i)) (x_4 i)) (fun i => Classical.propDecidable (Membership.mem (γ := NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))))) (x_3 (ieval r_3 i)) (x_4 i))) _ _ (Plot.app (α := fun i =>
    Hy Prop) (β := fun i x => Prop) (f := fun x => Truth) (legal_truth J_4) (x := fun i => ieval (x_3 (ieval r_3 i)) (x_4 i)) (Plot.app (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (β := fun i x =>
    NSA.Obj.El (fixed Prop)) (f := fun i => ieval (x_3 (ieval r_3 i))) (Plot.app (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))) ⟶ᵢ fixed Prop)) (β := fun i x_5 => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2
    (ieval r_3 i))))) → NSA.Obj.El (fixed Prop)) (Plot.app (α := fun i => Obj) (β := fun i x_5 => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))) ⟶ᵢ x_5) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2
    (ieval r_3 i))))) → NSA.Obj.El x_5) (Plot.app (α := fun i => Obj) (β := fun i x => (B : Obj.{0}) → NSA.Obj.El (x ⟶ᵢ B) → NSA.Obj.El x → NSA.Obj.El B) (legal_ieval J_4) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))
    (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => Obj) (T := internalSpace Dyn) (f := fun x_5 => x) (Plot.asLegal (α := fun i => Obj) ‹Plot (α := fun i => Obj) (S := internalSpace Dyn) x› J_4) (Plot.app (α := fun i =>
    NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3)
    (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (legal_auto (fixed Prop) J_4)) (x := fun i => x_3
    (ieval r_3 i)) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x_5 => NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 x_5)))))) (T := internalSpace Dyn) (f := fun x => x_3) (Plot.asLegal (α := fun i => NSA.Obj.El (IPred (x
    (ieval r (ieval r_1 (ieval r_2 i)))))) ‹Plot (α := fun i => NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 i)))))) (S := internalSpace Dyn) x_3› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3)
    (legal_ieval_const r_3 J_4) (plot_id J_4)))) (x := fun i => x_4 i) ‹Plot (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (S := internalSpace Dyn) x_4›)) (Plot.app (α := fun i => NSA.Obj.El (x (ieval r
    (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (β := fun i x => Sector V) (S := internalSpace Dyn) (T := Space.prod E.zoneSpace E.zoneSpace) (f := fun i => x_2 (ieval r_2 (ieval r_3 i))) (Plot.app (α := fun i => NSA.Obj.El ↑J_2)
    (β := fun i x_5 => NSA.Obj.El (x (ieval r (ieval r_1 x_5))) → Sector V) (T := Space.hom (internalSpace Dyn) (Space.prod E.zoneSpace E.zoneSpace)) (f := fun x => x_2) (Plot.asLegal (α := fun i => NSA.Obj.El (x (ieval r
    (ieval r_1 i))) → Sector V) ‹Plot (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 i))) → Sector V) (S := Space.hom (internalSpace Dyn) (Space.prod E.zoneSpace E.zoneSpace)) x_2› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3)
    (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))) (x := fun i => x_4 i) ‹Plot (α := fun i => NSA.Obj.El
    (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (S := internalSpace Dyn) x_4›) (legal_auto ⊥ J_4)))

variable (lz : Legal z)
include lz

private theorem partials_le {p : IPred I} :
    v.partials z p ≤ x ↔ v.south ≤ x ∧ ∀ i ∈ p, z i ≤ x := by
  rw [partials,sup_le_iff,Sector.join_le_iff (lx := by exact fun I_1 => plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => Sector V) fun J r x a => @plot_ite _ (fun i => Sector V) _ _ (fun i => x i ∈ p) (fun i => Classical.propDecidable
                                                         (x i ∈ p)) _ _ (Plot.app (α := fun i => Hy Prop) (β := fun i x => Prop) (f := fun x => Truth) (legal_truth J) (x := fun i => ieval p (x i)) (Plot.app (α := fun i => NSA.Obj.El I)
                                                         (β := fun i x => NSA.Obj.El (fixed Prop)) (legal_ieval_const p J) (x := fun i => x i) ‹Plot (α := fun i => NSA.Obj.El I) (S := internalSpace Dyn) x›)) (Plot.app (α := fun i =>
                                                         NSA.Obj.El I) (β := fun i x => Sector V) (lz J) (x := fun i => x i) ‹Plot (α := fun i => NSA.Obj.El I) (S := internalSpace Dyn) x›) (legal_auto ⊥ J))]
  apply and_congr_right
  intro
  exact forall_congr' (fun i => by by_cases h : i ∈ p <;> simp [h])

private theorem partials_plus (i) (p : IPred I) :
    v.partials z (plus i p) = v.partials z p ⊔ z i := by
  apply eq_of_forall_ge_iff
  simp [v.partials_le lz,or_imp,forall_and]
  tauto

private theorem partials_empty :
    v.partials z emptyP = v.south := by
  apply eq_of_forall_ge_iff; simp [v.partials_le lz]

variable (tz : ∀ i, v.Tight (z i))
include tz

private theorem partials_full [Nonempty I] : v.partials z fullP = Sector.join z := by
  apply eq_of_forall_ge_iff; intro w
  simp [v.partials_le lz,Sector.join_le_iff lz]
  exact fun h => (tz _).1.trans (h (Classical.arbitrary _))

variable [Nonempty I]
set_option maxHeartbeats 4000000 in
theorem tight_join : v.Tight (Sector.join z) := by
  have k (x : V.Sector) (i) : (v.toll (x ⊔ z i)).val ≤ₐ[G.v] (v.toll x).val := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := toll v (x ⊔ z i)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.two q5
     let q7 := Tropic.Step.cost q5 (Scale.v G)
     let q9 := Tropic.Step.one q5
     let q10 := Scale.R.val (Scale.res H (Scale.v G))
     let q11 := Scale.v G - q10
     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q13 := Scale.R.val q2 - Scale.R.val (toll v x)
     let q14 := max q13 0
     let q15 := Tropic.Op.sub q5 q14 (Tropic.Step.zero q5)
     let q16 := Scale.R.val (toll v (z i))
     let q17 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (toll v (z i) - 0)) (@Scale.R.val H 0)
     let q18 := toll v (x ⊓ z i) + q2
     let q19 := Scale.R.val q18 - Scale.R.val (toll v x + toll v (z i))
     let q20 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) (Scale.R.val (toll v (x ⊓ z i)))
     let q21 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q18 - (toll v x + toll v (z i)))) (@Scale.R.val H 0)
     let q22 := @Tropic.Basis.mk q5 29 (@Tropic.fork q5 12 (@Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q9) fun h => Scale.v G)) (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4
       (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v G)))) (@Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q10) (Tropic.fork q5 7 (fun h => q15) fun h => Tropic.Step.zero q5)) (@Tropic.fork q5 10 (@Tropic.fork q5 9 (fun h => q14) (fun
       (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q16 (@Scale.R.val H 0))) (@Tropic.fork q5 11 (fun h => q16) (fun (h : ℕ) => @Tropic.Op.sub q5 q17 (@HSub.hSub (NSA.Obj.El (fixed ℝ))
       (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q16 (@Scale.R.val H 0))))))) (Tropic.fork q5 18 (Tropic.fork q5 15 (Tropic.fork q5 13 (fun h => q17) (Tropic.fork q5 14 (fun h => Tropic.Step.cost q5 q10) fun h => q13))
       (Tropic.fork q5 16 (fun h => Scale.R.val (toll v x)) (Tropic.fork q5 17 (fun h => Scale.R.val q2) fun h => Tropic.Op.sub q5 q14 q13))) (Tropic.fork q5 21 (Tropic.fork q5 19 (fun h => Scale.R.val (toll v (x ⊓ z i))) (Tropic.fork q5 20
       (fun h => Scale.R.val (toll v (x ⊓ z i)) + Scale.R.val q2) fun h => Scale.R.val (toll v x) + q16)) (Tropic.fork q5 23 (Tropic.fork q5 22 (fun h => q19) fun h => q20) (Tropic.fork q5 24 (fun h => Tropic.Op.sub q5 q21 q19) fun h =>
       q21)))))
     have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q22 4 2 29 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
     have q24 := Tropic.spot_intro q5 q22 5 (Tropic.Op.sub q5 2 (Scale.v G)) 29 rfl rfl
     have q25 := Tropic.spot_intro q5 q22 2 (Scale.v G) 29 rfl rfl
     have q26 := Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ (Tropic.spot_intro q5 q22 4 2 29 rfl rfl) (Tropic.Op.subRow q5 2 (Scale.v G))
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q22 3 q11 29 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q10 29 rfl rfl) _ _ q25 (Tropic.Op.subRow q5 (Scale.v G) q10)
     have q28 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
     have q35 := fun (q33 : Tropic.Cmp q5 q10 q9 q21) => Iff.mp (@Iff.refl _) (@toll_comp G H D κ C κ₂ E V O v x (z i)) (@Iff.mpr _ _ (@RTrop.grow H _ _ _) q33)
     have q37 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 24 _ 29 rfl rfl) q19 _ (Tropic.spot_intro q5 q22 22 q19 29 rfl rfl) q21 _
       (Tropic.spot_intro q5 q22 25 q21 29 rfl rfl) (@Tropic.Op.subRow q5 q21 q19)))
     have q39 := Tropic.Lin.ofGood _ _ true q19 false _ _ (@Tropic.spot_intro q5 q22 24 _ 29 rfl rfl) (Tropic.Op.maxX q5 q19 (Tropic.Step.zero q5))
     have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 18 _ 29 rfl rfl) q13 _ (@Tropic.spot_intro q5 q22 15 q13 29 rfl rfl) q14 _ (@Tropic.spot_intro q5 q22 9 q14 29 rfl rfl)
       (@Tropic.Op.subRow q5 q14 q13)) _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q15 _ (Tropic.spot_intro q5 q22 7 q15 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 8 _ 29 rfl rfl) q14 _
       (@Tropic.spot_intro q5 q22 9 q14 29 rfl rfl) (@Tropic.Op.subRow q5 q14 _)))
     have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q13 _ (@Tropic.spot_intro q5 q22 15 q13 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 16 _ 29 rfl rfl) _ _
       (@Tropic.spot_intro q5 q22 17 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q42
     have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 19 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 17 _ 29 rfl rfl) _ _
       (@Tropic.spot_intro q5 q22 20 _ 29 rfl rfl) rfl)) _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 16 _ 29 rfl rfl) q16 _ (@Tropic.spot_intro q5 q22 11 q16 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 21 _ 29 rfl rfl) rfl)
     have q45 := Tropic.Lin.rzPlus _ _ _ q44 _ (@Tropic.Lin.rzPlus q5 q22 _ (@Tropic.Lin.radd q5 q22 q19 _ (Tropic.spot_intro q5 q22 22 q19 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 21 _ 29 rfl rfl) _ _
       (@Tropic.spot_intro q5 q22 20 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q22 q20 _ (@Tropic.spot_intro q5 q22 23 q20 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 19 _ 29 rfl rfl) _ _
       (@Tropic.spot_intro q5 q22 8 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q46 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q45)
     have q47 := Tropic.spot_intro q5 q22 8 (Tropic.Step.zero q5) 29 rfl rfl
     have q48 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
     have q49 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q47 q48) 2
     have q52 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q15 _ (Tropic.spot_intro q5 q22 7 q15 29 rfl rfl) _ _ q47 q14 _ (Tropic.spot_intro q5 q22 9 q14 29 rfl rfl)
       (@Tropic.Op.subRow q5 q14 _)))
     have q53 := Tropic.Lin.ofGood _ _ false q14 false _ _ q47 rfl
     have q60 := fun (q58 : Tropic.Cmp q5 q10 q9 q17) => Iff.mp (@Iff.refl _) (toll_tight _ (tz i)) (@Iff.mpr _ _ (@RTrop.grow H _ _ _) q58)
     have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 10 _ 29 rfl rfl) _ _ q47 q16 _ (Tropic.spot_intro q5 q22 11 q16 29 rfl rfl) (@Tropic.Op.subRow q5 q16 _)) _ (@Tropic.Lin.rzNeg q5 q22 _
       (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 10 _ 29 rfl rfl) q17 _ (Tropic.spot_intro q5 q22 13 q17 29 rfl rfl) (@Tropic.Op.subRow q5 q17 _)))
     have q75 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
     have q76 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q74) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q47 q75)
     have q78 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q5 q22 12 _ 29 rfl rfl) (@Tropic.Op.maxX q5 _ _)
     have q86 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl)
     have q87 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q86)
     have q90 := fun (q88 : Tropic.Good q5 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q88)
     have q99 := Tropic.spot_intro q5 q22 14 (Tropic.Step.cost q5 q10) 29 rfl rfl
     have q100 := Tropic.Mag.marked _ _ _ _ _ q99 (Tropic.Mag.rootMark q5 q10)
     have q103 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v G))) (Tropic.Op.leSub q5 2 (Scale.v G)) (Scale.two_le G)
     have q107 := fun (q102 : ¬Tropic.Promo q5 true q9 (Scale.v G)) => have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q25 q102) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 q103) :); have q105 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ q9 _ (@Tropic.Lin.rzPlus q5 q22 _ q23 _ q26)) _ q104 :);
       (Tropic.Lin.finish q5 q22 true q9 true (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) q105 1 (@Tropic.checked q5 q22 _ 29 rfl rfl) (Tropic.Step.pos_one q5) :)
     have q108 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q107)
     have q109 := Tropic.Step.cmp_link _ q6 _ _ q108 (Tropic.Step.cmp_z _ _ _ _ q60)
     have q121 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q107)
     have q125 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q86)
     have q126 := Tropic.Mag.scaleLB _ _ (Scale.v H) _ _ (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl)
     have q134 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q20 _ (Tropic.spot_intro q5 q22 23 q20 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 19 _ 29 rfl rfl) _ _ q47 (@Tropic.Op.subRow q5 _ _)))
     have q135 := Tropic.spot_intro q5 q22 19 (Scale.R.val (toll v (x ⊓ z i))) 29 rfl rfl
     have q136 := @Iff.mp _ (Tropic.Good q5 true false (Scale.R.val (toll v (x ⊓ z i)))) (@RTrop.le H 0 (toll v (x ⊓ z i))) (@toll_nonneg G H D κ C κ₂ E V O v (x ⊓ z i))
     have q137 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q47 q75) (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q135 q136)
     have q139 := fun (q133 : ¬Tropic.Good q5 true true q20) => Tropic.Lin.finish q5 q22 true q20 true (Tropic.Pack.spot (Nat.pow 29 23)) (Tropic.spot_intro q5 q22 23 q20 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 23)) (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.spot
       (Nat.pow 29 19)))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q137) 0 (@Tropic.checked q5 q22 _ 29 rfl rfl) q133
     have q141 := fun (q132 : Tropic.Promo q5 true q15 q20) => Tropic.Step.promo_sign _ _ _ _ q132 (Classical.byContradiction q139)
     have q142 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 23 q20 29 rfl rfl) q141
     have q206 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q86)
     have q214 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) _ _ q25 q108 (Tropic.Step.cmp_z _ _ _ _ q60) (Tropic.Mag.rootMark q5 q6)
     have q217 := fun (q1 : ¬AlmostLE (Scale.v G) (Scale.R.val q2) (Scale.R.val (toll v x))) => have q57 := (fun (q56 : ¬Tropic.Cmp q5 (Scale.v G) q9 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q56) :); have q61 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q60) :); have q63 := (fun (q51 : ¬Tropic.Cmp q5 q6 q14 q15) => have q54 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q22 7 q15 29 rfl rfl) q51 :);
       have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q53 (Tropic.Pack.spot (Nat.pow 29 7)) q54 :); (Tropic.Lin.finish q5 q22 false q14 false (Tropic.Pack.spot (Nat.pow 29 9))
       (Tropic.spot_intro q5 q22 9 q14 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q55) 0 (@Tropic.checked q5 q22 _ 29 rfl rfl) q61 :) :); have q66 := (fun
       (q50 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q14 q13)) => have q64 := (Tropic.Op.maxComp q5 q13 (Tropic.Step.zero q5) q50 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q61 q64 :) :);
       have q67 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q66) :); have q68 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q5 q22 18 _ 29 rfl rfl) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ q49
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 18))) q68 :); have q82 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q61 :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 9 q14 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q22 7 q15 29 rfl rfl) (Classical.byContradiction q63) q61 (Tropic.Mag.twoMark q5 q10) :); have q149 := (fun (q146 : Tropic.Good q5 true true q15) => have q147 := (Tropic.Step.sign_zero _ q15
       (Tropic.Op.maxY q5 q13 (Tropic.Step.zero q5)) q146 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q61 q147 :) :); have q179 := (fun (q30 : ¬Tropic.Good q5 false false q10) =>
       have q101 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q22 6 q10 29 rfl rfl) _ _ q99 (Tropic.Step.cost_lb q5 q10) q30 (Tropic.Mag.twoMark q5 q10) :); have q129 := (fun (q70 : Tropic.Promo q5 true q15 q16) =>
       have q81 := (fun (q73 : ¬Tropic.Cmp q5 q6 q16 q17) => have q77 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 13 q17 29 rfl rfl) q73 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 13))) q77 (Tropic.Pack.spot (Nat.pow 29 12)) q78 :); (Tropic.Lin.finish q5 q22 true q16 true (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.spot_intro q5 q22 11 q16 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.spot (Nat.pow 29 12)))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q79) 0 (@Tropic.checked q5 q22 _ 29 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q70) :) :);
       have q83 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q70) q82 :); have q84 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q83 :); have q97 := (fun (q85 : Tropic.Cmp q5 q6 q7 q9) =>
       have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) q85 q90 (Tropic.Mag.twoMark q5 q10) :); have q92 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q87 _ q91) (@Tropic.checked q5 q22 _ 29 rfl rfl) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q22 9 q14 29 rfl rfl) (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q60) q92 :); have q95 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q93 _ q94) _ (@Tropic.Mag.plus q5 q22 q10 _
       (@Tropic.Mag.weak q5 q22 q10 q6 q16 _ (Tropic.spot_intro q5 q22 11 q16 29 rfl rfl) q17 _ (Tropic.spot_intro q5 q22 13 q17 29 rfl rfl) (Classical.byContradiction q81) q83 (Tropic.Mag.twoMark q5 q10)) _
       (@Tropic.Mag.weak q5 q22 q10 q6 q15 _ (Tropic.spot_intro q5 q22 7 q15 29 rfl rfl) q16 _ (Tropic.spot_intro q5 q22 11 q16 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q70) q82 (Tropic.Mag.twoMark q5 q10))) :);
       have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 13 q17 29 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) q60 q84 _ q95 (@Tropic.checked q5 q22 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :);
       have q98 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) _ _ q25 (Tropic.Step.cost_ub _ _ q97) q90 (Tropic.Mag.twoMark q5 q10) :); have q116 := (fun (q72 : Tropic.Cmp q5 q6 (Scale.v G) q10) =>
       have q110 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q22 6 q10 29 rfl rfl) q72 q109 (Tropic.Mag.twoMark q5 q10) :); have q111 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q100) _
       (Tropic.Mag.plus _ _ _ _ q101 _ q110) :); have q112 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) _ q111 (@Tropic.checked q5 q22 _ 29 rfl rfl) :); have q113 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q22 9 q14 29 rfl rfl) (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q60) q112 :); have q114 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q113 _ q94) _ (@Tropic.Mag.plus q5 q22 q10 _ (@Tropic.Mag.weak q5 q22 q10 q6 q16 _ (Tropic.spot_intro q5 q22 11 q16 29 rfl rfl) q17 _ (Tropic.spot_intro q5 q22 13 q17 29 rfl rfl)
       (Classical.byContradiction q81) q83 (Tropic.Mag.twoMark q5 q10)) _ (@Tropic.Mag.weak q5 q22 q10 q6 q15 _ (Tropic.spot_intro q5 q22 7 q15 29 rfl rfl) q16 _ (Tropic.spot_intro q5 q22 11 q16 29 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q70) q82 (Tropic.Mag.twoMark q5 q10))) :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 13 q17 29 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) q60 q84 _ q114
       (@Tropic.checked q5 q22 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q115 :) :); have q117 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 6 q10 29 rfl rfl) q116 :); have q123 := (fun (q71 : ¬Tropic.Promo q5 true
       (Scale.v G) q11) => have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 3 q11 29 rfl rfl) q71 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q117 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 3))) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ _ _ q27) _ q119 :); (Tropic.Lin.finish q5 q22 true (Scale.v G) true (Tropic.Pack.spot (Nat.pow 29 2)) q25
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) q120 0 (@Tropic.checked q5 q22 _ 29 rfl rfl) q121 :) :); have q124 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123) :);
       have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q125 _ q126) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ q6 q7 _ (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) _ _ q25 (Tropic.Step.cost_ub _ _ q97) q90
       (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q22 _ q6 _ _ q25 q11 _ (Tropic.spot_intro q5 q22 3 q11 29 rfl rfl) q124 q109 (@Tropic.Mag.twoMark q5 _))) :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q22 3 q11 29 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) (@fine G H κ C κ₂ E D V O v)))
       (Tropic.Step.cmp_link _ q6 _ _ q124 q109) _ q127 (@Tropic.checked q5 q22 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q128 :) :); have q130 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 11 q16 29 rfl rfl) q129 :);
       have q151 := (fun (q41 : ¬Tropic.Promo q5 true q15 q19) => have q131 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 22 q19 29 rfl rfl) q41 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 22))) q131 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23))) q142 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) q130 _ q143 :); have q145 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q46 _ q69) _ q144 :); (Tropic.Lin.finish q5 q22 true q15 true (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.spot_intro q5 q22 7 q15 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 19))
       (Tropic.Pack.spot (Nat.pow 29 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 23)) (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 29 8)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23)))))) q145 0 (@Tropic.checked q5 q22 _ 29 rfl rfl) q149 :) :); have q152 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q151) :); have q154 := (fun
       (q36 : ¬Tropic.Promo q5 true q19 q21) => have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 25 q21 29 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 25))) q38 (Tropic.Pack.spot (Nat.pow 29 24)) q39 :); (Tropic.Lin.finish q5 q22 true q19 true (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.spot_intro q5 q22 22 q19 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.spot (Nat.pow 29 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 25))) (Tropic.Pack.spot (Nat.pow 29 24)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q5 q22 _ 29 rfl rfl) q152 :) :); have q155 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q154) :);
       have q156 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q151) :); have q157 := (Tropic.Step.cmp_link _ q6 _ _ q155 (Tropic.Step.cmp_link _ q6 _ _ q156 q82) :); have q162 := (fun (q158 : Tropic.Cmp q5 q6 q7 q9) =>
       have q159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q22 9 q14 29 rfl rfl) (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q60)
       (@Tropic.Mag.forceMark q5 q22 q10 _ _ (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) _ (@Tropic.Mag.plus q5 q22 q10 _ q87 _ (@Tropic.Mag.weak q5 q22 q10 q6 q7 _ (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) q9 _
       (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) q158 q90 (Tropic.Mag.twoMark q5 q10))) (@Tropic.checked q5 q22 _ 29 rfl rfl)) :); have q160 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q159 _ q94) _ (@Tropic.Mag.plus q5 q22 q10 _
       (@Tropic.Mag.weak q5 q22 q10 q6 q15 _ (Tropic.spot_intro q5 q22 7 q15 29 rfl rfl) q19 _ (Tropic.spot_intro q5 q22 22 q19 29 rfl rfl) q156 q82 (Tropic.Mag.twoMark q5 q10)) _ (@Tropic.Mag.weak q5 q22 q10 q6 q19 _
       (Tropic.spot_intro q5 q22 22 q19 29 rfl rfl) q21 _ (Tropic.spot_intro q5 q22 25 q21 29 rfl rfl) q155 (Tropic.Step.cmp_link _ q6 _ _ q156 q82) (Tropic.Mag.twoMark q5 q10))) :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q22 25 q21 29 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) q35 q157 _ q160 (@Tropic.checked q5 q22 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q161 :) :); have q163 := (Tropic.Mag.weak _ _ _ q6 _ _
       (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) _ _ q25 (Tropic.Step.cost_ub _ _ q162) q90 (Tropic.Mag.twoMark q5 q10) :); have q169 := (fun (q32 : Tropic.Cmp q5 q6 (Scale.v G) q10) => have q164 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q163 _ q100) _ (@Tropic.Mag.plus q5 q22 q10 _ q101 _ (@Tropic.Mag.weak q5 q22 q10 q6 _ _ q25 q10 _ (Tropic.spot_intro q5 q22 6 q10 29 rfl rfl) q32 q109 (Tropic.Mag.twoMark q5 q10))) :);
       have q165 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) _ q164 (@Tropic.checked q5 q22 _ 29 rfl rfl) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q22 9 q14 29 rfl rfl) (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q60) q165 :); have q167 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q166 _ q94) _ (@Tropic.Mag.plus q5 q22 q10 _
       (@Tropic.Mag.weak q5 q22 q10 q6 q15 _ (Tropic.spot_intro q5 q22 7 q15 29 rfl rfl) q19 _ (Tropic.spot_intro q5 q22 22 q19 29 rfl rfl) q156 q82 (Tropic.Mag.twoMark q5 q10)) _ (@Tropic.Mag.weak q5 q22 q10 q6 q19 _
       (Tropic.spot_intro q5 q22 22 q19 29 rfl rfl) q21 _ (Tropic.spot_intro q5 q22 25 q21 29 rfl rfl) q155 (Tropic.Step.cmp_link _ q6 _ _ q156 q82) (Tropic.Mag.twoMark q5 q10))) :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q22 25 q21 29 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) q35 q157 _ q167 (@Tropic.checked q5 q22 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q168 :) :);
       have q170 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 6 q10 29 rfl rfl) q169 :); have q175 := (fun (q31 : ¬Tropic.Promo q5 true (Scale.v G) q11) => have q171 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q5 q22 3 q11 29 rfl rfl) q31 :); have q172 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q170 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q171 :);
       have q173 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ _ _ q27) _ q172 :); (Tropic.Lin.finish q5 q22 true (Scale.v G) true (Tropic.Pack.spot (Nat.pow 29 2)) q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 3))))) q173 0 (@Tropic.checked q5 q22 _ 29 rfl rfl) q121 :) :); have q176 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q175) :); have q177 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q125 _ q126) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ q6 q7 _ (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) _ _ q25 (Tropic.Step.cost_ub _ _ q162) q90 (@Tropic.Mag.twoMark q5 _)) _
       (@Tropic.Mag.weak q5 q22 _ q6 _ _ q25 q11 _ (Tropic.spot_intro q5 q22 3 q11 29 rfl rfl) q176 q109 (@Tropic.Mag.twoMark q5 _))) :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 3 q11 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) (@fine G H κ C κ₂ E D V O v))) (Tropic.Step.cmp_link _ q6 _ _ q176 q109) _ q177
       (@Tropic.checked q5 q22 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q178 :) :); have q180 := (Tropic.Step.of_zero q5 q10 true (Classical.byContradiction q179) :); have q181 := (fun (q29 : Tropic.Promo q5 true q9 q10) =>
       Tropic.Step.promo_sign _ _ _ _ q29 q180 :); have q182 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 6 q10 29 rfl rfl) q181 :); have q183 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q28)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q182 :); have q187 := (fun (q8 : ¬Tropic.Promo q5 true q9 q11) => have q184 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 3 q11 29 rfl rfl) q8 :);
       have q185 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 q103) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q184 :);
       (Tropic.Lin.finish q5 q22 true q9 true (Tropic.Pack.spot (Nat.pow 29 1)) (@Tropic.spot_intro q5 _ 1 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 29 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q185) 1
       (@Tropic.checked q5 q22 _ 29 rfl rfl) (Tropic.Step.pos_one q5) :) :); have q188 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q187) :); have q189 := (Tropic.Step.cmp_link _ q6 _ _ q188
       (Tropic.Step.cmp_z _ _ _ _ q60) :); have q194 := (fun (q192 : Tropic.Cmp q5 q6 (Scale.v G) q10) => Tropic.Step.cmp_link _ _ _ _ q192 q109 (Classical.byContradiction q179) :); have q195 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q5 q22 6 q10 29 rfl rfl) q194 :); have q200 := (fun (q191 : ¬Tropic.Promo q5 true (Scale.v G) q11) => have q196 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 3 q11 29 rfl rfl) q191 :);
       have q197 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q195 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q196 :); have q198 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q5 q22 _ _ _ q27) _ q197 :); (Tropic.Lin.finish q5 q22 true (Scale.v G) true (Tropic.Pack.spot (Nat.pow 29 2)) q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
       (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) q198 0
       (@Tropic.checked q5 q22 _ 29 rfl rfl) q121 :) :); have q201 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q200) :); have q202 := (Tropic.Mag.weak _ _ _ q6 _ _ q25 _ _
       (Tropic.spot_intro q5 q22 3 q11 29 rfl rfl) q201 q109 (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q205 := (fun (q3 : Tropic.Cmp q5 q6 q7 (Scale.v G)) => have q190 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) _ _ q25 q3 q90 (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q203 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q125 _ q126) _ (Tropic.Mag.plus _ _ _ _ q190 _ q202) :);
       have q204 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 _ 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _)
       (@fine G H κ C κ₂ E D V O v))) q189 _ q203 (@Tropic.checked q5 q22 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q204 :) :); have q210 := (fun (q207 : ¬Tropic.Cmp q5 q6 q7 q9) => have q208 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q125 _ q126) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ q6 q7 _ (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) _ _ q25 (@Tropic.Step.cost_ub q5 _ q207) q90 (Tropic.Mag.twoMark q5
       (Scale.v H))) _ q202) :); have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 3 q11 29 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
       (@Scale.res_approx H _) (@fine G H κ C κ₂ E D V O v))) q189 _ q208 (@Tropic.checked q5 q22 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q209 :) :); have q211 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) _ _
       (Tropic.spot_intro q5 q22 1 q9 29 rfl rfl) (Classical.byContradiction q210) q90 (Tropic.Mag.rootMark q5 q6) :); have q212 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) _
       (Tropic.Mag.plus _ _ _ _ q206 _ q211) (@Tropic.checked q5 q22 _ 29 rfl rfl) :); have q213 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q7 29 rfl rfl) q212 :); have q215 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ q6 _ q86) _ (Tropic.Mag.plus _ _ _ _ q213 _ q214) :); have q216 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) q205 q109 _ q215
       (@Tropic.checked q5 q22 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q216 :)
     exact Classical.byContradiction q217)
  have e := ipred_telescope_thru (hμ := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_toll v J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_partials v J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small H I›))
    (lz J)) ‹Plot x›)) v.fine (fun p => v.toll (v.partials z p))
    (fun p i _ => by rw [v.partials_plus lz]; exact k _ _)
  rw [v.partials_empty lz,v.partials_full lz tz] at e
  let i := Classical.arbitrary I
  exact v.tight_iff.mpr ⟨(tz i).1.trans (Sector.le_join _ _),
    Sector.join_le (lx := by exact fun I => lz I) (fun j => (tz j).2.1),
    by (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        let q2 := toll v (Sector.join z)
        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
        let q6 := Tropic.Step.one q5
        let q7 := Scale.R.val (Scale.res H (Scale.v G))
        have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q9 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q2 - 0)) (@Scale.R.val H 0)
        let q10 := Tropic.Op.sub q5 q9 (Tropic.Step.zero q5)
        let q11 := Tropic.Step.cost q5 q7
        let q12 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (toll v v.south - 0)) (@Scale.R.val H 0)
        let q13 := @Tropic.Basis.mk q5 29 (@Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.v G - q7) fun h => q6) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => Scale.v G) fun h => 2)))
          (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 2 (Scale.v G)) fun h => q10) (Tropic.fork q5 7 (fun h => Tropic.Step.zero q5) (Tropic.fork q5 8 (fun h => q9) fun h => q11)))) (@Tropic.fork q5 14 (@Tropic.fork q5 11
          (Tropic.fork q5 10 (fun h => max (Scale.R.val q2 - Scale.R.val (toll v v.south)) 0) fun h => Tropic.Step.cost q5 (Scale.v G)) (@Tropic.fork q5 12 (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
          (fixed ℝ)) _ (Scale.R.val q2) (@Scale.R.val H 0)) (@Tropic.fork q5 13 (fun h => Scale.R.val q2) (fun (h : ℕ) => @Tropic.Op.sub q5 q9 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
          (Scale.R.val q2) (@Scale.R.val H 0)))))) (@Tropic.fork q5 17 (Tropic.fork q5 15 (fun h => Scale.R.val q2 - Scale.R.val (toll v v.south)) (Tropic.fork q5 16 (fun h => Scale.R.val (toll v v.south)) fun h => Tropic.Op.sub q5 (max
          (Scale.R.val q2 - Scale.R.val (toll v v.south)) 0) (Scale.R.val q2 - Scale.R.val (toll v v.south)))) (@Tropic.fork q5 18 (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
          (Scale.R.val (toll v v.south)) (@Scale.R.val H 0)) (@Tropic.fork q5 19 (fun (h : ℕ) => @Tropic.Op.sub q5 q12 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (toll v v.south))
          (@Scale.R.val H 0))) (fun h => q12))))))
        have q14 := Tropic.spot_intro q5 q13 0 (Scale.v G - q7) 29 rfl rfl
        have q15 := Tropic.spot_intro q5 q13 3 (Scale.v G) 29 rfl rfl
        have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 2 q7 29 rfl rfl) _ _ q15 (Tropic.Op.subRow q5 (Scale.v G) q7)
        have q17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q13 4 2 29 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q6 29 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
        have q18 := Tropic.spot_intro q5 q13 5 (Tropic.Op.sub q5 2 (Scale.v G)) 29 rfl rfl
        have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ q15 _ _ (Tropic.spot_intro q5 q13 4 2 29 rfl rfl) (Tropic.Op.subRow q5 2 (Scale.v G))
        have q20 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
        have q24 := fun (q22 : Tropic.Cmp q5 q7 q6 q12) => Iff.mp (@Iff.refl _) (toll_tight _ (@tight_south G H D κ C κ₂ E V O v)) (@Iff.mpr _ _ (@RTrop.grow H _ _ _) q22)
        have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 14 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 12 _ 29 rfl rfl) q9 _ (@Tropic.spot_intro q5 q13 8 q9 29 rfl rfl)
          (@Tropic.Op.subRow q5 q9 _)) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q10 _ (Tropic.spot_intro q5 q13 6 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 7 _ 29 rfl rfl) q9 _ (@Tropic.spot_intro q5 q13 8 q9 29 rfl rfl)
          (@Tropic.Op.subRow q5 q9 _)))
        have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 7 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 13 _ 29 rfl rfl)
          (@Tropic.Op.subRow q5 _ _))) _ q26
        have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 15 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 16 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 13 _ 29 rfl rfl)
          (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 17 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 15 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 10 _ 29 rfl rfl)
          (@Tropic.Op.subRow q5 _ _)))
        have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 18 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 7 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 16 _ 29 rfl rfl)
          (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 19 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 18 _ 29 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 20 q12 29 rfl rfl)
          (@Tropic.Op.subRow q5 q12 _)))
        have q30 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q29)
        have q31 := Tropic.spot_intro q5 q13 7 (Tropic.Step.zero q5) 29 rfl rfl
        have q32 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
        let q35 := Tropic.Step.two q5
        have q36 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q10 _ (Tropic.spot_intro q5 q13 6 q10 29 rfl rfl) _ _ q31 q9 _ (Tropic.spot_intro q5 q13 8 q9 29 rfl rfl)
          (@Tropic.Op.subRow q5 q9 _)))
        have q55 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q13 1 q6 29 rfl rfl)
        have q56 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q55)
        have q59 := fun (q57 : Tropic.Good q5 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q57)
        have q67 := Tropic.spot_intro q5 q13 11 (Tropic.Step.cost q5 (Scale.v G)) 29 rfl rfl
        have q68 := Tropic.Mag.marked _ _ _ _ _ q67 (Tropic.Mag.rootMark q5 (Scale.v G))
        have q70 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v G))) (Tropic.Op.leSub q5 2 (Scale.v G)) (Scale.two_le G)
        have q74 := fun (q69 : ¬Tropic.Promo q5 true q6 (Scale.v G)) => have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q69) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q18 q70) :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q6 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)) _ q71 :);
          (Tropic.Lin.finish q5 q13 true q6 true (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q5 q13 1 q6 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 1)
             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) q72 1 (@Tropic.checked q5 q13 _ 29 rfl rfl) (Tropic.Step.pos_one q5) :)
        have q75 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74)
        have q76 := Tropic.Step.cmp_link _ q35 _ _ q75 (Tropic.Step.cmp_z _ _ _ _ q24)
        have q77 := Tropic.Mag.weak _ _ _ q35 _ _ q15 _ _ q67 (Tropic.Step.cost_lb q5 (Scale.v G)) q76 (Tropic.Mag.twoMark q5 (Scale.v G))
        have q91 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q55)
        have q92 := Tropic.Mag.scaleLB _ _ (Scale.v H) _ _ (Tropic.spot_intro q5 q13 9 q11 29 rfl rfl)
        have q97 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q5 q13 17 _ 29 rfl rfl) (@Tropic.Op.maxX q5 _ _)
        have q100 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q5 q13 19 _ 29 rfl rfl) (@Tropic.Op.maxX q5 _ _)
        have q124 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) q2 0) => have q40 := (fun (q39 : ¬Grow (Scale.res H (Scale.v G)) 1 (max (q2 - 0) 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q41 := (@Iff.mp _
          (Tropic.Cmp q5 q7 q6 q9) (@RTrop.grow H _ _ _) (Classical.byContradiction q40) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q24) :); have q44 := (fun (q34 : ¬Tropic.Cmp q5 q35 q9 q10) =>
          have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 6 q10 29 rfl rfl) q34 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q31 rfl)
          (Tropic.Pack.spot (Nat.pow 29 6)) q37 :); (Tropic.Lin.finish q5 q13 false q9 false (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro q5 q13 8 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 6))))
          (Tropic.Lin.plus _ _ _ _ _ q36 _ q38) 0 (@Tropic.checked q5 q13 _ 29 rfl rfl) q42 :) :); have q46 := (fun (q33 : @Not (@Tropic.Good q5 false false (@Tropic.Op.sub q5 q9 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
          (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q2) (@Scale.R.val H 0))))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q42 (@Tropic.Op.maxComp q5 _ _ q33) :); have q47 := (Tropic.Step.of_zero _ _ true
          (Classical.byContradiction q46) :); have q48 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q13 14 _ 29 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 7))
          (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q31 q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q30) _ q49 :); have q106 := (fun
          (q103 : Tropic.Good q5 true true q10) => have q104 := (Tropic.Step.sign_zero _ q10 (@Tropic.Op.maxY q5 _ _) q103 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q42 q104 :) :);
          have q110 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q42 :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q5 q13 8 q9 29 rfl rfl) q41
          (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q5 q7) :); have q114 := (fun (q21 : Tropic.Promo q5 true q6 q7) => have q78 := (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21)
          (Tropic.Step.cmp_z _ _ _ _ q24) :); have q95 := (fun (q51 : Tropic.Promo q5 true q10 (max (Scale.R.val q2 - Scale.R.val (toll v v.south)) 0)) => have q65 := (fun (q54 : Tropic.Cmp q5 q35 q11 q6) =>
          have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 9 q11 29 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q6 29 rfl rfl) q54 q59 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _
          (Tropic.spot_intro q5 q13 9 q11 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q56 _ q60) (@Tropic.checked q5 q13 _ 29 rfl rfl) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 29 rfl rfl) _ _
          (Tropic.spot_intro q5 q13 8 q9 29 rfl rfl) q41 (Tropic.Step.cmp_z _ _ _ _ q24) q61 :); have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q35 q9 _
          (Tropic.spot_intro q5 q13 8 q9 29 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 6 q10 29 rfl rfl) (Classical.byContradiction q44) q42 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q13 _ q35 q10 _
          (Tropic.spot_intro q5 q13 6 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 10 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q5 q10 _ _ q51) (@Tropic.Step.cmp_link q5 q35 q9 q10 (Classical.byContradiction q44) q42) (Tropic.Mag.twoMark q5
          (Scale.v G)))) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q13 10 _ 29 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q6 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (@Tropic.Step.cmp_link q5 q35 q10 _
          (@Tropic.Step.promo_cmp q5 q10 _ _ q51) (@Tropic.Step.cmp_link q5 q35 q9 q10 (Classical.byContradiction q44) q42)) _ q63 (@Tropic.checked q5 q13 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :);
          have q66 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q5 q13 9 q11 29 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q7 29 rfl rfl) (Tropic.Step.cost_ub _ _ q65) q59 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q85 := (fun
          (q53 : Tropic.Cmp q5 q35 q7 (Scale.v G)) => have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q7 29 rfl rfl) _ _ q15 q53 q78 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q80 := (Tropic.Mag.plus _ _ _ _
          (Tropic.Mag.plus _ _ _ _ q66 _ q68) _ (Tropic.Mag.plus _ _ _ _ q77 _ q79) :); have q81 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q13 9 q11 29 rfl rfl) _ q80 (@Tropic.checked q5 q13 _ 29 rfl rfl) :);
          have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q5 q13 8 q9 29 rfl rfl) q41 (Tropic.Step.cmp_z _ _ _ _ q24) q81 :); have q83 := (Tropic.Mag.plus _ _ _ _ q82 _
          (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q35 q9 _ (Tropic.spot_intro q5 q13 8 q9 29 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 6 q10 29 rfl rfl) (Classical.byContradiction q44) q42 (Tropic.Mag.twoMark q5
          (Scale.v G))) _ (@Tropic.Mag.weak q5 q13 _ q35 q10 _ (Tropic.spot_intro q5 q13 6 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 10 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q5 q10 _ _ q51) (@Tropic.Step.cmp_link q5 q35 q9 q10
          (Classical.byContradiction q44) q42) (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q13 10 _ 29 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q6 29 rfl rfl) (@Iff.mp _ _
          (@Iff.refl _) e) (@Tropic.Step.cmp_link q5 q35 q10 _ (@Tropic.Step.promo_cmp q5 q10 _ _ q51) (@Tropic.Step.cmp_link q5 q35 q9 q10 (Classical.byContradiction q44) q42)) _ q83 (@Tropic.checked q5 q13 _ 29 rfl rfl) :);
          (Tropic.Mag.finish _ _ q84 :) :); have q89 := (fun (q52 : ¬Tropic.Promo q5 false q7 (Scale.v G - q7)) => have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))
          (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q85) (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q52) :); have q87 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q7 _
          (@Tropic.Lin.rzNeg q5 q13 _ q16)) _ q86 :); (Tropic.Lin.finish q5 q13 true q7 true (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q5 q13 2 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.spot
          (Nat.pow 29 0)))) q87 0 (@Tropic.checked q5 q13 _ 29 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q21) :) :); have q90 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q89) :); have q93 := (Tropic.Mag.plus _ _ _ _
          (Tropic.Mag.plus _ _ _ _ q91 _ q92) _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q35 q11 _ (Tropic.spot_intro q5 q13 9 q11 29 rfl rfl) q7 _ (Tropic.spot_intro q5 q13 2 q7 29 rfl rfl) (Tropic.Step.cost_ub _ _ q65) q59
          (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q13 _ q35 q7 _ (Tropic.spot_intro q5 q13 2 q7 29 rfl rfl) _ _ q14 q90 q78 (@Tropic.Mag.twoMark q5 _))) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _
          (Tropic.spot_intro q5 q13 1 q6 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) (@fine G H κ C κ₂ E D V O v))) (Tropic.Step.cmp_link _ q35 _ _ q90 q78) _ q93
          (@Tropic.checked q5 q13 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q94 :) :); have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q13 10 _ 29 rfl rfl) q95 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 29 10))) q96 (Tropic.Pack.spot (Nat.pow 29 17)) q97 :); have q108 := (fun (q25 : ¬Tropic.Promo q5 true q10 q12) => have q99 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
          (Tropic.spot_intro q5 q13 20 q12 29 rfl rfl) q25 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))) q99 (Tropic.Pack.spot (Nat.pow 29 19)) q100 :);
          have q102 := (Tropic.Lin.plus _ _ _ _ _ q50 _ (Tropic.Lin.plus _ _ _ _ _ q98 _ q101) :); (Tropic.Lin.finish q5 q13 true q10 true (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.spot_intro q5 q13 6 q10 29 rfl rfl) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 29 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot
          (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 29 20)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 29 10))) (Tropic.Pack.spot (Nat.pow 29 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))) (Tropic.Pack.spot (Nat.pow 29 19))))) q102 0 (@Tropic.checked q5 q13 _ 29 rfl rfl) q106 :) :);
          have q109 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q108) :); have q112 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.plus q5 q13 q7 _ (@Tropic.Mag.weak q5 q13 q7 q35 q9 _
          (Tropic.spot_intro q5 q13 8 q9 29 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 6 q10 29 rfl rfl) (Classical.byContradiction q44) q42 (@Tropic.Mag.twoMark q5 q7)) _ (@Tropic.Mag.weak q5 q13 q7 q35 q10 _
          (Tropic.spot_intro q5 q13 6 q10 29 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 20 q12 29 rfl rfl) q109 q110 (@Tropic.Mag.twoMark q5 q7))) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _
          (Tropic.spot_intro q5 q13 20 q12 29 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q6 29 rfl rfl) q24 (Tropic.Step.cmp_link _ q35 _ _ q109 q110) _ q112 (@Tropic.checked q5 q13 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q113 :) :);
          have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q7 29 rfl rfl) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 29 2))) q115 :); have q119 := (fun (q3 : ¬Tropic.Promo q5 true q6 (Scale.v G - q7)) => have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q3)
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q18 q70) :); (Tropic.Lin.finish q5 q13 true q6 true (Tropic.Pack.spot (Nat.pow 29 1)) (@Tropic.spot_intro q5 _ 1 q6 29 rfl rfl)
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5))
          (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Lin.plus _ _ _ _ _ q116 _ q117) 1 (@Tropic.checked q5 q13 _ 29 rfl rfl) (Tropic.Step.pos_one q5) :) :); have q120 := (Tropic.Step.promo_cmp _ _ _ _
          (Classical.byContradiction q119) :); have q121 := (Tropic.Step.cmp_link _ q35 _ _ q120 (Tropic.Step.cmp_z _ _ _ _ q24) :); have q122 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q5 q13 1 q6 29 rfl rfl) _ _ q14 q120
          (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
          (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) (@fine G H κ C κ₂ E D V O v))) q121 _ q122 (@Tropic.checked q5 q13 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q123 :)
        exact Classical.byContradiction q124)⟩

theorem pass_join_le {w : O.Sub} (h : ∀ i, v.pass (z i) ≤ w) :
    v.pass (Sector.join z) ≤ w := by
  have t (p) : v.Tight (v.partials z p) := by
    classical
    let y i := if i ∈ p then z i else v.south
    have ly : Legal y := by unfold y; exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const p J) ‹Plot x›)) (Plot.app (lz J) ‹Plot x›) (legal_auto v.south J)
    have ty i : v.Tight (y i) := by unfold y; split; exact tz i; exact v.tight_south
    have : v.partials z p = v.south ⊔ Sector.join y := by
      apply eq_of_forall_ge_iff; intro x
      rw [v.partials_le lz,sup_le_iff,Sector.join_le_iff (lx := by exact fun I => ly I)]
      exact and_congr_right fun l => forall_congr' fun i => by
        by_cases a : i ∈ p <;> simp [y,a,l]
    rw [this]
    exact v.tight_sup v.tight_south (v.tight_join ly ty)
  have leg : Legal (fun p => (v.pass (v.partials z p)).leak w) := by
    change Legal (fun p => (v.send _ (t p)).leak w)
    exact fun I_1 =>
            plot_fun fun J r x a =>
              Plot.app
                (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto O J))
                  (Plot.app
                    (Plot.app (legal_send v J)
                      (Plot.app
                        (Plot.app
                          (Plot.app (Plot.app (legal_partials v J) (legal_auto I J))
                            (plot_proof fun i => ‹Scale.Small H I›))
                          (lz J))
                        ‹Plot x›))
                    (plot_proof fun i => t (x i))))
                (legal_auto w J)
  have e := ipred_telescope (fun p => (v.pass (v.partials z p)).leak w)
    (fun p i _ => by
      rw [v.partials_plus lz, v.pass_sup (t p) (tz i), Sub.sup_leak,
        Sub.leak_eq_zero.mpr (h i), sup_eq_right.mpr (h i), add_zero]) leg
  rw [v.partials_full lz tz,v.partials_empty lz,v.pass_south,Sub.bot_leak] at e
  exact Sub.leak_eq_zero.mp (le_antisymm e (Sub.leak_nonneg ..))

end OAI.NumberTheory.RankCircuits.XTR.Vertical
