-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Time
public import OAI.NumberTheory.RankCircuits.NSA.RAvg

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR
open HX HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

theorem mid_dist (X Y A B : V.Flag) :
    (X.mid Y).d (A.mid B) ≤ (X.d A + Y.d B)/2 := by
  rw [Flag.mid, Flag.mid, Flag.d_scale,
    show max (G.res (1/2)) 0 = 1/2 by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q3 := max (Scale.res G (1 / 2)) 0
                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                       let q7 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val G 2)
                                       let q8 := Scale.R.val (Scale.res G (1 / 2))
                                       let q9 := 1 / 2 - q8
                                       let q12 := @max (NSA.Obj.El (fixed ℝ)) _ q8 (@Scale.R.val G 0)
                                       let q13 := Tropic.Op.sub q6 q12 q8
                                       let q14 := Tropic.Step.one q6
                                       let q15 := Tropic.Step.zero q6
                                       let q16 := Tropic.Op.sub q6 q12 q7
                                       let q17 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q14) (Tropic.fork q6 2 (fun h => q7) (Tropic.fork q6 3 (fun h => q8)
                                                                          fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q12) fun h => Tropic.Op.sub q6 q12 q15) (Tropic.fork q6 7 (fun h => q15) (Tropic.fork q6 8 (fun h =>
                                         q16) fun h => Tropic.Op.inv q6 2))) }
                                       have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 4 q13 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q12 13 rfl rfl)
                                         (Tropic.Op.subRow q6 q12 q8)
                                       have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q17 6 _ 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 7 q15 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q12 13 rfl rfl)
                                         (Tropic.Op.subRow q6 q12 q15)
                                       have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                       have q21 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q15)
                                       have q22 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q6 q17 7 q15 13 rfl rfl) q21
                                       have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q22
                                       have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (Tropic.spot_intro q6 q17 8 q16 13 rfl rfl) q7 _ (@Tropic.spot_intro q6 q17 2 q7 13 rfl rfl) q12 _
                                         (Tropic.spot_intro q6 q17 5 q12 13 rfl rfl) (@Tropic.Op.subRow q6 q12 q7))) _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q9 _ (@Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) q8 _
                                         (Tropic.spot_intro q6 q17 3 q8 13 rfl rfl) q7 _ (@Tropic.spot_intro q6 q17 2 q7 13 rfl rfl) (@Tropic.Op.subRow q6 q7 q8)))
                                       have q27 := Tropic.Lin.ofZero _ _ false q16 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q26)
                                       let q30 := Tropic.Step.two q6
                                       let q36 := Scale.R.val q3
                                       have q41 := Tropic.Op.impApp _ _ (@Scale.res_approx G (1 / 2)) (@Scale.R.mod G (1 / 2))
                                       have q42 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q14 q9) (Iff.refl (¬Grow (Scale.v G) 1 q9)) q41
                                       have q45 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 13 8)))))) 13 rfl rfl
                                       have q70 := Tropic.Op.scaleMul _ _ _ q7 _ _ (Tropic.Op.divRow q6 q14 2) (Tropic.Op.oneRow q6)
                                       have q71 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                       have q72 := Tropic.Op.scalePos q6 q7 1 0 (Tropic.Op.chain _ q7 _ 1 1 _ _ q70 q71)
                                       have q78 := fun (q76 : Tropic.Good q6 false false q7) => Tropic.Op.scalePos q6 q7 1 0 (Tropic.Op.chain _ q7 _ 1 1 _ _ q70 q71) (Tropic.Step.of_zero q6 q7 true q76)
                                       have q81 := Tropic.spot_intro q6 q17 9 (Tropic.Op.inv q6 2) 13 rfl rfl
                                       have q82 := Tropic.Lin.rscale _ _ _ _ q81 _ _ (Tropic.spot_intro q6 q17 1 q14 13 rfl rfl) _ _ q71
                                       have q83 := Tropic.Lin.rzPlus _ _ _ q82 _ (@Tropic.Lin.rzTimes q6 q17 _ (@Tropic.Lin.rscale q6 q17 q7 _ (Tropic.spot_intro q6 q17 2 q7 13 rfl rfl) _ _ q81 1 1 q70) 2)
                                       have q88 := fun (q80 : ¬Tropic.Cmp q6 q30 q14 q7) => have q84 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 2 q7 13 rfl rfl) q80 :); have q85 := (Tropic.Lin.times _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q84 2 :); have q86 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q83) _ q85 :);
                                         (Tropic.Lin.finish q6 q17 true q14 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q6 q17 1 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                            (Tropic.Pack.spot (Nat.pow 13 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                            (Nat.pow 13 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 9)) 1))) 2)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) 2)) q86 0
                                            (@Tropic.checked q6 q17 _ 13 rfl rfl) (Tropic.Step.pos_one q6) :)
                                       have q89 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q7 13 rfl rfl) (Classical.byContradiction q88) (Tropic.Step.cmp_z _ _ _ _ q42)
                                         (Tropic.Mag.twoMark q6 (Scale.v G))
                                       have q90 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 13 1)))))) 13 rfl rfl
                                       have q92 := fun (q1 : ¬q3 = 1 / 2) => have q33 := (fun (q31 : Tropic.Good q6 false false q16) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 _) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 q12 q7) q31)) :);
                                         have q37 := (fun (q35 : @Eq (NSA.Obj.El (fixed ℝ)) q36 (@Scale.R.val G (1 / 2))) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 _) q35) :); have q38 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 (1 / 2)) (Iff.mpr
                                         (@Iff.refl _) q37) :); have q40 := (fun (q34 : ¬Tropic.Cmp q6 (Scale.v G) q14 q16) => @Iff.mp _ (@Not (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@HSub.hSub (NSA.Obj.El (fixed ℝ))
                                         (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q36 (@Scale.R.val G (1 / 2)))))) (@Iff.refl _) q38 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                                         (Tropic.spot_intro q6 q17 1 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 8 q16 13 rfl rfl) (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.rootMark q6 (Scale.v G)) :);
                                         have q47 := (fun (q29 : Tropic.Cmp q6 q30 q16 q9) => have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 8 q16 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) q29 q33
                                         (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q14 13 rfl rfl) q42
                                         (Tropic.Step.cmp_link _ _ _ _ q29 q33) _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :) :); have q48 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                         (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) q47 :); have q51 := (fun (q25 : Tropic.Good q6 false false q13) => have q28 := (Tropic.Lin.ofGood _ _ false q16 true _ _
                                         (Tropic.spot_intro q6 q17 4 q13 13 rfl rfl) q25 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q28 (Tropic.Pack.spot (Nat.pow 13 0)) q48 :);
                                         (Tropic.Lin.finish q6 q17 false q16 true (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.spot_intro q6 q17 8 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot
                                         (Nat.pow 13 0)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q49) 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q33 :) :); have q52 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q12 q15) true
                                         (Tropic.Op.maxComp q6 q8 q15 q51) :); have q53 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q6 q17 6 _ 13 rfl rfl) q52 :); have q60 := (fun (q55 : Tropic.Good q6 true true q13) =>
                                         have q56 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxX q6 q8 q15) q55 :); have q57 := (Tropic.Lin.ofGood _ _ false q16 true _ _ (Tropic.spot_intro q6 q17 4 q13 13 rfl rfl) q56 :);
                                         have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q57 (Tropic.Pack.spot (Nat.pow 13 0)) q48 :); (Tropic.Lin.finish q6 q17 false q16 true (Tropic.Pack.spot
                                         (Nat.pow 13 8)) (Tropic.spot_intro q6 q17 8 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot
                                         (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot
                                         (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 0))))
                                         (Tropic.Lin.plus _ _ _ _ _ q27 _ q58) 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q33 :) :); have q62 := (fun (q11 : ¬Tropic.Promo q6 false q13 q8) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                         (Tropic.spot_intro q6 q17 3 q8 13 rfl rfl) q11 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 3)) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q53 :);
                                         (Tropic.Lin.finish q6 q17 true q13 true (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro q6 _ 4 q13 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q54) 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q60 :) :);
                                         have q63 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q62) :); have q65 := (fun (q10 : Tropic.Promo q6 true q7 q8) => Tropic.Step.promo_sign _ _ _ _ q10
                                         (Tropic.Step.sign_cover _ _ q63) :); have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 3 q8 13 rfl rfl) q65 :); have q74 := (fun (q4 : ¬Tropic.Promo q6 true q7 q9) =>
                                         have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) q4 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q66
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q7 _ (@Tropic.Lin.radd q6 _ q9 _
                                         (@Tropic.spot_intro q6 _ 0 q9 13 rfl rfl) q8 _ (@Tropic.spot_intro q6 _ 3 q8 13 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 2 q7 13 rfl rfl) (@Tropic.Op.subRow q6 q7 q8))) _ q68 :);
                                         (Tropic.Lin.finish q6 q17 true q7 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q6 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 13 0))))) q69 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74) :);
                                         have q79 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q6 q17 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) q75 q78 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                         have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q14 13 rfl rfl) q42 (Tropic.Step.cmp_link _ q30 _ _ q75 q78) _
                                         (Tropic.Mag.plus _ _ _ _ q79 _ q89) q90 :); (Tropic.Mag.finish _ _ q91 :)
                                       exact Classical.byContradiction q92)]
  linarith only [X.d_add A Y B]

theorem d_via (X Y A B : V.Flag) :
    X.d Y ≤ X.d A + A.d B + Y.d B := by
  rw [Flag.d_comm Y]
  exact (X.d_triangle B Y).trans (add_le_add (X.d_triangle A B) le_rfl)

variable {n : ℕˢ} {I : NSA.Obj} [Testable I] {a b : ℕˢ → I → I}
variable {S : NSA.Obj} [Testable S] [HFinite S] [Nonempty S]

theorem consensus (mn : G.Mod n) {r : G.R} (nn : 0 ≤ r)
    (Y : ℕˢ → I → S → V.Flag) (ly : Legal Y) {X : I → V.Flag}
    (y0 : ∀ i s, Y 0 i s = X i)
    (step : ∀ t < n, ∀ i, ravg (fun s =>
      (Y (t+1) i s).d ((Y t (a t i) s).mid (Y t (b t i) s))) ≤ r) :
    ∃ σ : ℕˢ → I → S, Legal σ ∧
      (let Z := fun t i => Y t i (σ t i)
       ∀ t < n, ∀ i, (Z (t+1) i).d ((Z t (a t i)).mid (Z t (b t i))) ≤
         (1 + 4 * G.res n) * r) := by
  let g t i s := ravg (fun u => (Y t i s).d (Y t i u))
  have lg : Legal g := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto S J_2)) (plot_proof fun i =>
                            ‹Testable S›)) (plot_proof fun i => ‹HFinite S›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El S)›)) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Flag.legal_d J_3) (legal_auto V J_3)) (Plot.app
    (Plot.app (Plot.app (ly J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
    (Plot.app (Plot.app (ly J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›))
  have bound t (k : t ≤ n) i : ravg (g t i) ≤ 2 * G.res n * r := by
    have e := propagate (lf := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto S J_1)) (plot_proof fun i => ‹Testable S›)) (plot_proof
                                    fun i => ‹HFinite S›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El S)›)) (Plot.app (Plot.app (lg J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
      (plot_id J_1)))) ‹Plot x_1›)) mn (f := fun t i => ravg (g t i)) (a := 0) (r := 2*r)
      (fun i => by simp [g,y0]) ?_ t k i
    · have : G.res t ≤ G.res n := by
        have : 0 ≤ (t:ℝˢ) ∧ (t:ℝˢ) ≤ n := by (suffices q0 : ∀ (x28 : ℕ), ∀ {x29 : ℕ}, (x28 ≤ x29) → @And (@LE.le ℝ _ 0 (Nat.cast x28)) (@LE.le ℝ _ (Nat.cast x28) (Nat.cast x29)) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                                   (@Transfer.Prog.models_empty q1) q3 :); have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :);
                                                   have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q23 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) =>
                                                   have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℝ 0) :);
                                                   have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                                   have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast t) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast t) _ (fun i =>
                                                   Nat.cast (q2 (q9.run i))) q11 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                   (hnatCast t) _ (fun i => Nat.cast (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4
                                                   (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q17 :);
                                                   have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q4 (q9.run i))) q16 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                   ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q15 q20) (fun (q21 : ShelfModel.Sample) => q0 _ (q10 q21)) :); (Transfer.doneBase q9.stage _ q22 :) :);
                                                   (Transfer.dischargeProof _ _ _ k _ q8 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                                                 exact Transfer.doneClose _ _ q28); clear n consensus mn step t k e; intro t n k); simp [k]
        (set_option backward.isDefEq.respectTransparency false in
         let q2 : (Hy ℝ) := hnatCast t
         let q3 := Scale.res G q2
         let q4 := Scale.res G (hnatCast n)
         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
         let q7 := Scale.R.val q3
         let q8 := Scale.R.val q4
         let q9 := Tropic.Op.sub q6 q7 q8
         let q10 := Tropic.Step.one q6
         let q11 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => q7) fun h => Tropic.Op.sub q6 q2 (hnatCast n))) (Tropic.fork q6 5
           (Tropic.fork q6 4 (fun h => hnatCast n) fun h => q2) (Tropic.fork q6 6 (fun h => q2 - q7) (Tropic.fork q6 7 (fun h => hnatCast n - q8) fun h => q10))) }
         have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q7 17 rfl rfl) (Tropic.Op.subRow q6 q7 q8)
         have q13 := Tropic.spot_intro q6 q11 3 (Tropic.Op.sub q6 q2 (hnatCast n)) 17 rfl rfl
         have q14 := Tropic.spot_intro q6 q11 4 (hnatCast n) 17 rfl rfl
         have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ (Tropic.spot_intro q6 q11 5 q2 17 rfl rfl) (Tropic.Op.subRow q6 q2 (hnatCast n))
         have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q15
         have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 6 _ 17 rfl rfl) q7 _ (Tropic.spot_intro q6 q11 2 q7 17 rfl rfl) q2 _ (Tropic.spot_intro q6 q11 5 q2 17 rfl rfl)
           (@Tropic.Op.subRow q6 q2 q7))) _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 7 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q11 1 q8 17 rfl rfl) _ _ q14 (@Tropic.Op.subRow q6 _ q8))
         have q18 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
         have q19 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 (hnatCast n))) (Tropic.Op.leSub q6 q2 (hnatCast n)) (And.right this)
         have q20 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q13 q19)
         have q23 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q10 (hnatCast n - q8)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) mn)
         have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ (@Tropic.Lin.rzPlus q6 q11 _ q15 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 7 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q11 1 q8 17 rfl rfl) _ _ q14
           (@Tropic.Op.subRow q6 _ q8)))
         let q27 := Tropic.Step.two q6
         have q29 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q11 _ (Tropic.Lin.rzNeg _ _ _ q12) _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 7 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q11 1 q8 17 rfl rfl) _ _ q14
           (@Tropic.Op.subRow q6 _ q8)))
         have q32 := Tropic.Lin.ofGood _ _ true q9 false _ _ q14 (trop_hnatCast n)
         have q88 := fun (q1 : ¬q3 ≤ q4) => have q36 := (fun (q34 : Tropic.Good q6 false false q9) => have q35 := (@Iff.mpr _ (Tropic.Good q6 true true q9) (Tropic.Op.leSub q6 q7 q8) (Tropic.Step.of_zero _ _ true q34) :); (q1 (Iff.mpr
           (@RTrop.le G q3 q4) q35) :) :); have q42 := (fun (q39 : q7 = q8) => have q40 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q7 q8) q39) :); have q41 := (@Iff.mpr _ (Tropic.Good q6 true true q9)
           (Tropic.Op.leSub q6 q7 q8) q40 :); (q1 (Iff.mpr (@RTrop.le G q3 q4) q41) :) :); have q43 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q4) (Iff.mpr (@Iff.refl _) q42) :); have q45 := (fun (q38 : ¬Tropic.Cmp q6
           (Scale.v G) q10 q9) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q7 - q8)) (@Iff.refl _) q43 (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 8 q10 17 rfl rfl) _ _
           (Tropic.spot_intro q6 q11 0 q9 17 rfl rfl) (Classical.byContradiction q45) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q49 := (fun (q33 : Tropic.Promo q6 true q9 (hnatCast n - q8)) =>
           have q37 := (Tropic.Step.cmp_link _ q27 _ _ (@Tropic.Step.promo_cmp q6 q9 _ _ q33) q36 :); have q47 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.weak q6 q11 _ q27 q9 _ (Tropic.spot_intro q6 q11 0 q9 17 rfl rfl) _ _
           (@Tropic.spot_intro q6 q11 7 _ 17 rfl rfl) (@Tropic.Step.promo_cmp q6 q9 _ _ q33) q36 (@Tropic.Mag.twoMark q6 _)) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 7 _ 17 rfl rfl) _ _
           (Tropic.spot_intro q6 q11 8 q10 17 rfl rfl) q23 q37 _ q47 (@Tropic.checked q6 q11 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
           (@Tropic.spot_intro q6 q11 7 _ 17 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q50 :); have q54 := (fun
           (q52 : Tropic.Good q6 true true q9) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q4) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q7 q8) q52)) :); have q56 := (fun (q28 : ¬Tropic.Promo q6 true q9 q7) => have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
           (Tropic.spot_intro q6 q11 2 q7 17 rfl rfl) q28 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q30 :); (Tropic.Lin.finish q6 q11 true q9 true (Tropic.Pack.spot (Nat.pow 17 0))
           (Tropic.spot_intro q6 q11 0 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q51) 0
           (@Tropic.checked q6 q11 _ 17 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 2 q7 17 rfl rfl) _ _
           (Tropic.spot_intro q6 q11 8 q10 17 rfl rfl) (@Scale.R.mod G q3) (Tropic.Step.cmp_link _ q27 _ _ q57 q36) (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q66 := (fun (q64 : ¬Tropic.Good q6 true false q9) => q1 (@Iff.mpr _ _
           (@RTrop.le G q3 q4) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q7 q8) (@Tropic.Step.sign_cover q6 q9 q64))) :); have q67 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q6 q11 0 q9 17 rfl rfl) (Classical.byContradiction q66) :);
           have q80 := (fun (q22 : ¬Tropic.Cmp q6 (Scale.v G) q2 q10) => have q61 := (fun (q26 : Tropic.Cmp q6 q27 q2 q7) => have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 5 q2 17 rfl rfl) _ _
           (Tropic.spot_intro q6 q11 2 q7 17 rfl rfl) q26 (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 8 q10 17 rfl rfl) _ _
           (Tropic.spot_intro q6 q11 5 q2 17 rfl rfl) q22 (Tropic.Step.cmp_z _ _ _ _ q23) _ (Tropic.Mag.plus _ _ _ _ q58 _ q59) (@Tropic.checked q6 q11 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :);
           have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 2 q7 17 rfl rfl) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 17 2))) q62 :); have q72 := (fun (q70 : Tropic.Good q6 true true q2) => have q71 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast t) q70 :); (Tropic.Step.cmp_z _ _ _ _ q22 q71 :) :); have q74 := (fun
           (q24 : ¬Tropic.Promo q6 true q2 (hnatCast n - q8)) => have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q13 q19) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 17 7))) (@Tropic.Lin.ofNotPromo q6 q11 q2 _ _ _ (@Tropic.spot_intro q6 q11 7 _ 17 rfl rfl) q24) :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) q67 _ q68 :);
           (Tropic.Lin.finish q6 q11 true q2 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q6 q11 5 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
           (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 17 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q69) 0 (@Tropic.checked q6 q11 _ 17 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74) :);
           have q76 := (Tropic.Step.cmp_link _ q27 _ _ q75 (Tropic.Step.cmp_z _ _ _ _ q22) :); have q77 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (@Tropic.spot_intro q6 q11 7 _ 17 rfl rfl) _ _
           (Tropic.spot_intro q6 q11 8 q10 17 rfl rfl) q23 q76 :); have q78 := (Tropic.Mag.plus _ _ _ _ q77 _ (@Tropic.Mag.weak q6 q11 _ q27 q2 _ (Tropic.spot_intro q6 q11 5 q2 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 7 _ 17 rfl rfl) q75
           (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.twoMark q6 (Scale.v G))) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 8 q10 17 rfl rfl) _ _ (Tropic.spot_intro q6 q11 5 q2 17 rfl rfl) q22
           (Tropic.Step.cmp_z _ _ _ _ q23) _ q78 (@Tropic.checked q6 q11 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q80) :);
           have q82 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q10 (q2 - q7)) (@Iff.refl _) q81 :); have q84 := (fun (q21 : Tropic.Promo q6 false q9 (q2 - q7)) => have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (@Tropic.spot_intro q6 q11 6 _ 17 rfl rfl) _ _ (Tropic.spot_intro q6 q11 8 q10 17 rfl rfl) q82 (@Tropic.Step.cmp_link q6 q27 q9 _ (@Tropic.Step.promo_cmp q6 q9 _ _ q21) q36) _ (@Tropic.Mag.plus q6 q11 _ _ q46 _
           (@Tropic.Mag.weak q6 q11 _ q27 q9 _ (Tropic.spot_intro q6 q11 0 q9 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 6 _ 17 rfl rfl) (@Tropic.Step.promo_cmp q6 q9 _ _ q21) q36 (Tropic.Mag.twoMark q6 (Scale.v G))))
           (@Tropic.checked q6 q11 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 6 _ 17 rfl rfl) q84 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
           (Nat.pow 17 6)) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q50 :); (Tropic.Lin.finish q6 q11 true q9 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
                                                                                               (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
                                                                                               (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 17 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q86) 0 (@Tropic.checked q6 q11 _ 17 rfl rfl) q54 :)
         exact Classical.byContradiction q88)
      nlinarith only [e,this,nn]
    · intro t l i p hp
      let m s := (Y t (a t i) s).mid (Y t (b t i) s)
      let q := ravg (fun s => (Y (t+1) i s).d (m s))
      have lM : Legal m := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Flag.legal_mid J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (ly J) (legal_auto t J)) (legal_auto (a t i) J)) ‹Plot x›)) (Plot.app
        (Plot.app (Plot.app (ly J) (legal_auto t J)) (legal_auto (b t i) J)) ‹Plot x›)
      calc
        _ ≤ q + (ravg (g t (a t i)) + ravg (g t (b t i)))/2 + q := by
          -- first q for outer, second held constant
          conv_rhs => lhs; lhs; unfold q
          (suffices qqq0 : ∀ (i_1 : NSA.Obj.El S), g (t + 1) i i_1 ≤ Flag.d (Y (t + 1) i i_1) (m i_1) + (g t (a t i) i_1 + g t (b t i) i_1) / 2 + q from (by
              set_option backward.isDefEq.respectTransparency false in
              rename_i qqi1 qqi2 qqi3 _ _
              have qq6 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El S) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (t + 1) qq1 :); have qq5 := (Plot.app (Plot.app (lg qq1) qq4)
                (@legal_auto _ _ _ (NSA.instAllLegalEl I) i qq1) :); (Plot.app qq5 qq3 :)
              let qq7 := Space.witness (internalSpace Dyn)
              have qq8 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) qq7 (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => g (t + 1) i i_1) qq6
              let qq9 := HDist.measure (HDist.unif S)
              have qq10 := @HMeasure.slim_of_testable _ qq9 qqi1
              have qq11 := @instModMassMeasure S G (HDist.unif S)
              have qq12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval qq9) (fun i_1 => g (t + 1) i i_1) qq8
              have qq20 := fun (qq13 : Probe) (qq14 : NSA.Obj.El qq13.obj → NSA.Obj.El S) (qq15 : Plot qq14) => have qq16 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq13 :); have qq17 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                (fixed ℕ)) (t + 1) qq13 :); have qq18 := (Plot.app (Plot.app (ly qq13) qq17) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i qq13) :); have qq19 := (Plot.app (Plot.app (@Flag.legal_d G κ C qq13) qq16) (Plot.app qq18 qq15) :);
                (Plot.app qq19 (Plot.app (lM qq13) qq15) :)
              have qq21 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) qq7 (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (Y (t + 1) i i_1) (m i_1)) qq20
              have qq22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval qq9) (fun i_1 => Flag.d (Y (t + 1) i i_1) (m i_1)) qq21
              have qq29 := fun (qq23 : Probe) (qq24 : NSA.Obj.El qq23.obj → NSA.Obj.El S) (qq25 : Plot qq24) => have qq26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t qq23 :); have qq27 := (@legal_auto _ _ _ (NSA.instAllLegalEl I)
                (a t i) qq23 :); (Plot.app (Plot.app (Plot.app (lg qq23) qq26) qq27) qq25 :)
              have qq30 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) qq7 (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => g t (a t i) i_1) qq29
              have qq31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval qq9) (fun i_1 => g t (a t i) i_1) qq30
              have qq38 := fun (qq32 : Probe) (qq33 : NSA.Obj.El qq32.obj → NSA.Obj.El S) (qq34 : Plot qq33) => have qq35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t qq32 :); have qq36 := (@legal_auto _ _ _ (NSA.instAllLegalEl I)
                (b t i) qq32 :); (Plot.app (Plot.app (Plot.app (lg qq32) qq35) qq36) qq34 :)
              have qq39 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) qq7 (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => g t (b t i) i_1) qq38
              have qq40 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval qq9) (fun i_1 => g t (b t i) i_1) qq39
              have qq41 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
              have qq42 := Sums.add _ qq22 (Sums.div _ 2 (Sums.add _ qq31 qq40))
              have qq43 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq10) q rfl
              have qq44 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq10 qq11 _ (@instSupportSupp S qq9)
              have qq45 := @Scale.instIsStrictOrderedRingR G
              exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq12 (Sums.add _ qq42 qq43) True.intro qqq0))
          intro s
          unfold q g
          (suffices qqq0 : ∀ (i_1 : NSA.Obj.El S), Flag.d (Y (t + 1) i s) (Y (t + 1) i i_1) ≤ Flag.d (Y (t + 1) i s) (m s) + (Flag.d (Y t (a t i) s) (Y t (a t i) i_1) + Flag.d (Y t (b t i) s) (Y t (b t i) i_1)) / 2 + Flag.d (Y
             (t + 1) i i_1) (m i_1) from (by
              set_option backward.isDefEq.respectTransparency false in
              rename_i qqi1 qqi2 qqi3 _ _
              let qq5 := t + 1
              have qq10 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El S) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq1 :); have qq6 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V)
                (Y qq5 i s) qq1 :); have qq7 := (Plot.app (Plot.app (@Flag.legal_d G κ C qq1) qq4) qq6 :); have qq8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) qq5 qq1 :); have qq9 := (Plot.app (Plot.app (ly qq1) qq8)
                (@legal_auto _ _ _ (NSA.instAllLegalEl I) i qq1) :); (Plot.app qq7 (Plot.app qq9 qq3) :)
              let qq11 := Space.witness (internalSpace Dyn)
              have qq12 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) qq11 (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (Y qq5 i s) (Y qq5 i i_1)) qq10
              let qq13 := HDist.measure (HDist.unif S)
              have qq14 := @HMeasure.slim_of_testable _ qq13 qqi1
              have qq15 := @instModMassMeasure S G (HDist.unif S)
              have qq16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval qq13) (fun i_1 => Flag.d (Y qq5 i s) (Y qq5 i i_1)) qq12
              have qq17 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq14) (Flag.d (Y qq5 i s) (m s)) rfl
              have qq27 := fun (qq18 : Probe) (qq19 : NSA.Obj.El qq18.obj → NSA.Obj.El S) (qq20 : Plot qq19) => have qq21 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq18 :); have qq22 := (@legal_auto _ _ _
                (@Flag.instAllLegal G κ C V) (Y t (a t i) s) qq18 :); have qq23 := (Plot.app (Plot.app (@Flag.legal_d G κ C qq18) qq21) qq22 :); have qq24 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t qq18 :);
                have qq25 := (@legal_auto _ _ _ (NSA.instAllLegalEl I) (a t i) qq18 :); have qq26 := (Plot.app (Plot.app (Plot.app (ly qq18) qq24) qq25) qq20 :); (Plot.app qq23 qq26 :)
              have qq28 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) qq11 (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (Y t (a t i) s) (Y t (a t i) i_1)) qq27
              have qq29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval qq13) (fun i_1 => Flag.d (Y t (a t i) s) (Y t (a t i) i_1)) qq28
              have qq39 := fun (qq30 : Probe) (qq31 : NSA.Obj.El qq30.obj → NSA.Obj.El S) (qq32 : Plot qq31) => have qq33 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq30 :); have qq34 := (@legal_auto _ _ _
                (@Flag.instAllLegal G κ C V) (Y t (b t i) s) qq30 :); have qq35 := (Plot.app (Plot.app (@Flag.legal_d G κ C qq30) qq33) qq34 :); have qq36 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t qq30 :);
                have qq37 := (@legal_auto _ _ _ (NSA.instAllLegalEl I) (b t i) qq30 :); have qq38 := (Plot.app (Plot.app (Plot.app (ly qq30) qq36) qq37) qq32 :); (Plot.app qq35 qq38 :)
              have qq40 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) qq11 (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (Y t (b t i) s) (Y t (b t i) i_1)) qq39
              have qq41 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval qq13) (fun i_1 => Flag.d (Y t (b t i) s) (Y t (b t i) i_1)) qq40
              have qq42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
              have qq43 := Sums.add _ qq17 (Sums.div _ 2 (Sums.add _ qq29 qq41))
              have qq51 := fun (qq44 : Probe) (qq45 : NSA.Obj.El qq44.obj → NSA.Obj.El S) (qq46 : Plot qq45) => have qq47 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq44 :); have qq48 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                (fixed ℕ)) qq5 qq44 :); have qq49 := (Plot.app (Plot.app (ly qq44) qq48) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i qq44) :); have qq50 := (Plot.app (Plot.app (@Flag.legal_d G κ C qq44) qq47) (Plot.app qq49 qq46) :);
                (Plot.app qq50 (Plot.app (lM qq44) qq46) :)
              have qq52 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) qq11 (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (Y qq5 i i_1) (m i_1)) qq51
              have qq53 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval qq13) (fun i_1 => Flag.d (Y qq5 i i_1) (m i_1)) qq52
              have qq54 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq14 qq15 _ (@instSupportSupp S qq13)
              have qq55 := @Scale.instIsStrictOrderedRingR G
              exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq16 (Sums.add _ qq43 qq53) True.intro qqq0))
          intro u
          exact (d_via _ _ (m s) (m u)).trans
            (add_le_add (add_le_add le_rfl (mid_dist ..)) le_rfl)
        _ ≤ _ := by linarith only [hp (a t i), hp (b t i), show q ≤ r from step t l i]
  have := stamp_test mn
  obtain ⟨z,lz,e⟩ := Legal.choose_min
    (f := fun p : HFin (n+1) ×ᵢ I => g (hval (ifst p)) (isnd p))
    (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (lg J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
          (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (n + 1)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type u_1) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
          (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type u_1) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (n + 1))) I) J) ‹Plot x›))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type u_1) × ρ.1.2 × ρ.2) (fun ρ =>
      ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type u_1) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1))
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (n + 1))) I) J) ‹Plot x›))) (by exact fun I_1 => plot_fun fun J r x a => legal_auto S J)
  let σ t i := z (ipair (stamp n t) i)
  have w t (k : t ≤ n) i : g t i (σ t i) ≤ 2 * G.res n * r := by
    apply le_trans _ (bound t k i)
    (suffices q0 : ∀ (i_1 : NSA.Obj.El S), g t i (σ t i) ≤ g t i i_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3
        have q1 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif S)) qi1
        have q2 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q1) (g t i (σ t i)) rfl
        have q8 := fun (q3 : Probe) (q4 : NSA.Obj.El q3.obj → NSA.Obj.El S) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q3 :); have q7 := (Plot.app (Plot.app (lg q3) q6) (@legal_auto _ _ _
          (NSA.instAllLegalEl I) i q3) :); (Plot.app q7 q5 :)
        have q9 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => g t i i_1) q8
        have q10 := @instModMassMeasure S G (HDist.unif S)
        have q11 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval (HDist.measure (HDist.unif S))) (fun i_1 => g t i i_1) q9
        have q12 := @instSupportSupp S (HDist.measure (HDist.unif S))
        have q13 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q1 q10 _ q12
        have q14 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q2 q11 True.intro q0))
    intro s; simpa [σ,min_eq_left k] using e (ipair (stamp n t) i) s
  refine ⟨σ,by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (lz J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type u_1) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ =>
                 (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type u_1) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type u_1) (fun ρ => ρ.1.2) (legal_auto
                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (n + 1))) I) J_1)
                 (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, Nat.lt_succ_of_le (Nat.min_le_right ρ.2 ρ.1.2)⟩) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                 (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) ‹Plot x_1›)),?_⟩
  dsimp only
  intro t l i
  calc
    _ ≤ g (t+1) i (σ (t+1) i)
        + ravg (fun s => (Y (t+1) i s).d ((Y t (a t i) s).mid (Y t (b t i) s)))
        + (g t (a t i) (σ t (a t i)) + g t (b t i) (σ t (b t i)))/2 := by
      unfold g
      (suffices q0 : ∀ (i_1 : NSA.Obj.El S), Flag.d (Y (t + 1) i (σ (t + 1) i)) (Flag.mid (Y t (a t i) (σ t (a t i))) (Y t (b t i) (σ t (b t i)))) ≤ Flag.d (Y (t + 1) i (σ (t + 1) i)) (Y (t + 1) i i_1) + Flag.d (Y (t + 1) i i_1) (Flag.mid
         (Y t (a t i) i_1) (Y t (b t i) i_1)) + (Flag.d (Y t (a t i) (σ t (a t i))) (Y t (a t i) i_1) + Flag.d (Y t (b t i) (σ t (b t i))) (Y t (b t i) i_1)) / 2 from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2 qi3
          let q5 := t + 1
          have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El S) (q3 : Plot q2) => have q4 := (Plot.app (@Flag.legal_d G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _
            (@Flag.instAllLegal G κ C V) (Y q5 i (σ q5 i)) q1 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) q5 q1 :); have q8 := (Plot.app (Plot.app (ly q1) q7) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q1) :);
            (Plot.app (Plot.app q4 q6) (Plot.app q8 q3) :)
          let q10 := Space.witness (internalSpace Dyn)
          have q11 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (Y q5 i (σ q5 i)) (Y q5 i i_1)) q9
          let q12 := HDist.measure (HDist.unif S)
          have q13 := @HMeasure.slim_of_testable _ q12 qi1
          have q14 := @instModMassMeasure S G (HDist.unif S)
          have q15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval q12) (fun i_1 => Flag.d (Y q5 i (σ q5 i)) (Y q5 i i_1)) q11
          have q29 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El S) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q16 :); have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (fixed ℕ)) q5 q16 :); have q21 := (Plot.app (Plot.app (ly q16) q20) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q16) :); have q22 := (Plot.app (Plot.app (@Flag.legal_d G κ C q16) q19) (Plot.app q21 q18) :);
            have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q16 :); have q24 := (@legal_auto _ _ _ (NSA.instAllLegalEl I) (a t i) q16 :); have q25 := (Plot.app (Plot.app (Plot.app (ly q16) q23) q24) q18 :);
            have q26 := (Plot.app (Plot.app (@Flag.legal_mid G κ C q16) q19) q25 :); have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl I) (b t i) q16 :); have q28 := (Plot.app (Plot.app (Plot.app (ly q16) q23) q27) q18 :);
            (Plot.app q22 (Plot.app q26 q28) :)
          have q30 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (Y q5 i i_1) (Flag.mid (Y t (a t i) i_1) (Y t
            (b t i) i_1))) q29
          have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval q12) (fun i_1 => Flag.d (Y q5 i i_1) (Flag.mid (Y t (a t i) i_1) (Y t (b t i) i_1))) q30
          have q41 := fun (q32 : Probe) (q33 : NSA.Obj.El q32.obj → NSA.Obj.El S) (q34 : Plot q33) => have q35 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q32 :); have q36 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (Y t
            (a t i) (σ t (a t i))) q32 :); have q37 := (Plot.app (Plot.app (@Flag.legal_d G κ C q32) q35) q36 :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q32 :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl I)
            (a t i) q32 :); have q40 := (Plot.app (Plot.app (Plot.app (ly q32) q38) q39) q34 :); (Plot.app q37 q40 :)
          have q42 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (Y t (a t i) (σ t (a t i))) (Y t
            (a t i) i_1)) q41
          have q43 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval q12) (fun i_1 => Flag.d (Y t (a t i) (σ t (a t i))) (Y t (a t i) i_1)) q42
          have q53 := fun (q44 : Probe) (q45 : NSA.Obj.El q44.obj → NSA.Obj.El S) (q46 : Plot q45) => have q47 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q44 :); have q48 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (Y t
            (b t i) (σ t (b t i))) q44 :); have q49 := (Plot.app (Plot.app (@Flag.legal_d G κ C q44) q47) q48 :); have q50 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) t q44 :); have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl I)
            (b t i) q44 :); have q52 := (Plot.app (Plot.app (Plot.app (ly q44) q50) q51) q46 :); (Plot.app q49 q52 :)
          have q54 := @legal_fun (NSA.Obj.El S) (fun x => Scale.R G) (internalSpace Dyn) q10 (instLawElInternalSpaceDyn S) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (Y t (b t i) (σ t (b t i))) (Y t
            (b t i) i_1)) q53
          have q55 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El S) ravg (instSummatorRElReval q12) (fun i_1 => Flag.d (Y t (b t i) (σ t (b t i))) (Y t (b t i) i_1)) q54
          have q56 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q57 := Sums.add _ (Sums.add _ q15 q31) (Sums.div _ 2 (Sums.add _ q43 q55))
          have q58 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportSupp S q12)
          have q59 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (@Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat S G _ (@HMeasure.slim_of_testable S _ qi1)) _ rfl) q57 True.intro q0))
      intro s
      exact (d_via _ _ _ _).trans (add_le_add le_rfl (mid_dist ..))
    _ ≤ _ := by
      linarith only [step t l i, w (t+1) (by (suffices q0 : ∀ (x34 : ℕ), ∀ {x35 : ℕ}, (x34 < x35) → @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x34 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x35 from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                                   (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :);
                                                   have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                                                   have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                                   have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@instAddHy._proof_1 ℕ instAddNat t 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i => q2 (q9.run i) + 1)
                                                   (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :);
                                                   have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 _ (q10 q17)) :);
                                                   (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ l _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                                 exact Transfer.doneClose _ _ q24); clear n consensus mn step bound this z lz e σ w t l; intro t n l); omega) i,
        w t l.le (a t i), w t l.le (b t i)]

end OAI.NumberTheory.RankCircuits.XTR
