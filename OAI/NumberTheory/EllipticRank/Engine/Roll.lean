-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Motion
public import OAI.NumberTheory.RankCircuits.HX.Roll

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor

/-- Lift times (clamping negatives to zero) via fixed subfield. -/
def clock (t : G.R) : Tick G :=
  ⟨(max t 0).val,show 0 ≤ max t 0 from le_max_right _ _,Scale.R.mod _⟩

variable {t u : G.R}

theorem clock_nonpos (h : t ≤ 0) : clock t = 0 := by
  apply Subtype.ext
  change (max t 0).val = _
  rw [max_eq_right h]; rfl

theorem clock_add (h : 0 ≤ t) (k : 0 ≤ u) :
    clock (t+u) = clock t + clock u := by
  apply Subtype.ext
  change (max (t+u) 0).val = (max t 0).val + (max u 0).val
  rw [max_eq_left (add_nonneg h k),max_eq_left h,max_eq_left k]; rfl

set_option maxRecDepth 100000 in
theorem clock_lift {I : NSA.Obj} [Testable I] {t : I → G.R} (h : Legal t) :
    ∃ d : I → Tick G, Legal d ∧ ∀ i,
      G.res (clock (t i)).val = G.res (d i).val := by
  obtain ⟨d,m,rfl⟩ := h.liftRes
  refine ⟨fun i => ⟨max (d i) 0,le_max_right _ _,by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := max (ieval d i) 0
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Tropic.Step.one q5
                                                     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                     let q10 := Tropic.Step.zero q5
                                                     let q11 := Tropic.Op.sub q5 q2 q10
                                                     let q12 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => ieval d i)) (Tropic.fork q5 3 (fun h => q11)
                                                       (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 q2 (ieval d i)) fun h => q10)) }
                                                     have q13 := Tropic.spot_intro q5 q12 4 (Tropic.Op.sub q5 q2 (ieval d i)) 11 rfl rfl
                                                     have q14 := Tropic.spot_intro q5 q12 2 (ieval d i) 11 rfl rfl
                                                     have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ (Tropic.spot_intro q5 q12 1 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 (ieval d i))
                                                     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 5 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 11 rfl rfl)
                                                       (Tropic.Op.subRow q5 q2 q10)
                                                     have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                     have q18 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q10)
                                                     have q19 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q12 5 q10 11 rfl rfl) q18
                                                     have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q17) (Tropic.Pack.spot (Nat.pow 11 5)) q19
                                                     let q23 := Tropic.Step.two q5
                                                     have q24 := Tropic.Lin.ofGood _ _ false q2 false _ _ (Tropic.spot_intro q5 q12 5 q10 11 rfl rfl) rfl
                                                     have q28 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                       (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1))) 11 rfl rfl
                                                     have q45 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                                     have q47 := fun (q1 : ¬Scale.Mod G q2) => have q30 := (fun (q22 : ¬Tropic.Cmp q5 q23 q2 q11) => have q25 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                       (Tropic.spot_intro q5 q12 3 q11 11 rfl rfl) q22 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q24 (Tropic.Pack.spot (Nat.pow 11 3)) q25 :);
                                                       have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q2 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q26 :); (Tropic.Lin.finish q5 q12 false q2 false (Tropic.Pack.spot
                                                       (Nat.pow 11 1)) (Tropic.spot_intro q5 q12 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                       (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) q27 0 q28
                                                       (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q32 := (fun (q21 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q2 (ieval d i))) => Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Op.maxComp q5 (ieval d i) q10 q21) :); have q33 := (Tropic.Step.of_zero _ _ true
                                                       (Classical.byContradiction q32) :); have q38 := (fun (q35 : Tropic.Good q5 true true q11) => have q36 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q5 (ieval d i) q10) q35 :);
                                                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) q36 :) :); have q40 := (fun (q9 : ¬Tropic.Promo q5 true q11 (ieval d i)) =>
                                                       have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                       (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q13 q33) :); (Tropic.Lin.finish q5 q12 true q11 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 q11 11 rfl rfl) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 11 1)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                                       (Tropic.Lin.plus _ _ _ _ _ q20 _ q34) 0 (@Tropic.checked q5 q12 _ 11 rfl rfl) q38 :) :); have q41 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40) :);
                                                       have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _
                                                       (Tropic.spot_intro q5 q12 0 q6 11 rfl rfl) (m i) (Tropic.Step.cmp_link _ q23 _ _ q41 q42) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q44 := (Tropic.Mag.plus _ _ _ _ q43 _
                                                       (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ q23 q2 _ (Tropic.spot_intro q5 q12 1 q2 11 rfl rfl) q11 _ (Tropic.spot_intro q5 q12 3 q11 11 rfl rfl)
                                                       (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q12 _ q23 q11 _
                                                       (Tropic.spot_intro q5 q12 3 q11 11 rfl rfl) _ _ q14 q41 q42 (@Tropic.Mag.twoMark q5 _))) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q12 1 q2 11 rfl rfl) q1 q8 _ q44 q45 :); (Tropic.Mag.finish _ _ q46 :)
                                                     exact Classical.byContradiction q47)⟩,by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
                                                                     let q14 := Tropic.Step.one q13
                                                                     have q16 := fun (q11 : Tropic.Good q13 false false q14) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
                                                                     let q18 := Tropic.Step.zero q13
                                                                     let q20 := fun (h : ℕ) => q14
                                                                     let q22 := fun (h : ℕ) => q18
                                                                     have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q18)
                                                                     let q33 := Tropic.Step.two q13
                                                                     let q67 := fun d => 0 ≤ d ∧ Scale.Mod G d
                                                                     have q110 := fun (q70 : NSA.Obj.El I) => have q71 := (@le_max_right (NSA.Obj.El (fixed ℝ)) instLinearOrderHy (ieval d q70) 0 :); have q74 := (Tropic.Op.subRow q13 (max
                                                                       (ieval d q70) 0) (ieval d q70) :); have q75 := (Tropic.spot_intro q13
                                                                       ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 q20 (Tropic.fork q13 1 (fun h => max (ieval d q70) 0) fun h => ieval d q70)) (Tropic.fork q13 3 (fun h =>
                                                                       Tropic.Op.sub q13 (max (ieval d q70) 0) q18) (Tropic.fork q13 4 (fun h => Tropic.Op.sub q13 (max (ieval d q70) 0) (ieval d q70)) q22)) }) 4 (Tropic.Op.sub q13 (max
                                                                       (ieval d q70) 0) (ieval d q70)) 11 rfl rfl :); have q76 := (Tropic.spot_intro q13
                                                                       ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 q20 (Tropic.fork q13 1 (fun h => max (ieval d q70) 0) fun h => ieval d q70)) (Tropic.fork q13 3 (fun h =>
                                                                       Tropic.Op.sub q13 (max (ieval d q70) 0) q18) (Tropic.fork q13 4 (fun h => Tropic.Op.sub q13 (max (ieval d q70) 0) (ieval d q70)) q22)) }) 2 (ieval d q70) 11 rfl rfl :);
                                                                       have q77 := (Tropic.spot_intro q13 ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 q20 (Tropic.fork q13 1 (fun h => max (ieval d q70) 0) fun h =>
                                                                                                               ieval d q70)) (Tropic.fork q13 3 (fun h => Tropic.Op.sub q13 (max (ieval d q70) 0) q18) (Tropic.fork q13 4 (fun h =>
                                                                       Tropic.Op.sub q13 (max (ieval d q70) 0) (ieval d q70)) q22)) }) 1 (max (ieval d q70) 0) 11 rfl rfl :); have q78 := (Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q13 _ _ _
                                                                       (@Tropic.spot_intro q13 _ 3 _ 11 rfl rfl) q18 _ (@Tropic.spot_intro q13 _ 5 q18 11 (@Eq.refl (Hy ℝ) q18) rfl) _ _ q77 (@Tropic.Op.subRow q13 _ q18)) :);
                                                                       have q79 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q75 _ _ q76 _ _ q77 q74) _ q78 :); have q80 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub q13 (max
                                                                       (ieval d q70) 0) q18) _ q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ q80 (Tropic.Pack.spot (Nat.pow 11 5)) (@Tropic.Lin.ofGood q13 _ _ _ _ q18 _
                                                                       (@Tropic.spot_intro q13 _ 5 q18 11 (@Eq.refl (Hy ℝ) q18) rfl) q27) :); have q84 := (Tropic.Lin.ofZero q13
                                                                       ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 q20 (Tropic.fork q13 1 (fun h => max (ieval d q70) 0) fun h => ieval d q70)) (Tropic.fork q13 3 (fun h =>
                                                                       Tropic.Op.sub q13 (max (ieval d q70) 0) q18) (Tropic.fork q13 4 (fun h => Tropic.Op.sub q13 (max (ieval d q70) 0) (ieval d q70)) q22)) }) false (max (ieval d q70) 0)
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 11 1))))) q78 :); have q85 := (Tropic.spot_intro q13
                                                                       ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 q20 (Tropic.fork q13 1 (fun h => max (ieval d q70) 0) fun h => ieval d q70)) (Tropic.fork q13 3 (fun h =>
                                                                       Tropic.Op.sub q13 (max (ieval d q70) 0) q18) (Tropic.fork q13 4 (fun h => Tropic.Op.sub q13 (max (ieval d q70) 0) (ieval d q70)) q22)) }) 5 q18 11 rfl rfl :);
                                                                       have q86 := (Tropic.Lin.ofGood q13 ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 q20 (Tropic.fork q13 1 (fun h => max (ieval d q70) 0) fun h =>
                                                                                                               ieval d q70)) (Tropic.fork q13 3 (fun h => Tropic.Op.sub q13 (max (ieval d q70) 0) q18) (Tropic.fork q13 4 (fun h =>
                                                                       Tropic.Op.sub q13 (max (ieval d q70) 0) (ieval d q70)) q22)) }) false (max (ieval d q70) 0) false q18 (Tropic.Pack.spot (Nat.pow 11 5)) q85 (@Eq.refl (Hy ℝ) q18) :);
                                                                       have q87 := (Tropic.spot_intro q13 ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 q20 (Tropic.fork q13 1 (fun h => max (ieval d q70) 0) fun h =>
                                                                                                               ieval d q70)) (Tropic.fork q13 3 (fun h => Tropic.Op.sub q13 (max (ieval d q70) 0) q18) (Tropic.fork q13 4 (fun h =>
                                                                       Tropic.Op.sub q13 (max (ieval d q70) 0) (ieval d q70)) q22)) }) 3 (Tropic.Op.sub q13 (max (ieval d q70) 0) q18) 11 rfl rfl :); have q104 := (Tropic.spot_intro q13
                                                                       ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 q20 (Tropic.fork q13 1 (fun h => max (ieval d q70) 0) fun h => ieval d q70)) (Tropic.fork q13 3 (fun h =>
                                                                       Tropic.Op.sub q13 (max (ieval d q70) 0) q18) (Tropic.fork q13 4 (fun h => Tropic.Op.sub q13 (max (ieval d q70) 0) (ieval d q70)) q22)) }) 0 q14 11 rfl rfl :);
                                                                       have q107 := (Tropic.checked q13 ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 q20 (Tropic.fork q13 1 (fun h => max (ieval d q70) 0) fun h => ieval d q70))
                                                                                                             (Tropic.fork q13 3 (fun h => Tropic.Op.sub q13 (max (ieval d q70) 0) q18) (Tropic.fork q13 4 (fun h => Tropic.Op.sub q13 (max
                                                                       (ieval d q70) 0) (ieval d q70)) q22)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl :); have q109 := (fun (q72 : ¬Scale.Mod G (max (ieval d q70) 0)) => have q89 := (Tropic.Step.cmp_z q13 (Scale.v G) (max
                                                                       (ieval d q70) 0) q14 q72 :); have q91 := (fun (q83 : ¬Tropic.Cmp q13 q33 (max (ieval d q70) 0) (Tropic.Op.sub q13 (max (ieval d q70) 0) q18)) =>
                                                                       have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q86 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q87 q83) :);
                                                                       (Tropic.Lin.finish q13 ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 q20 (Tropic.fork q13 1 (fun h => max (ieval d q70) 0) fun h => ieval d q70))
                                                                                                   (Tropic.fork q13 3 (fun h => Tropic.Op.sub q13 (max (ieval d q70) 0) q18) (Tropic.fork q13 4 (fun h => Tropic.Op.sub q13 (max
                                                                       (ieval d q70) 0) (ieval d q70)) q22)) }) false (max (ieval d q70) 0) false (Tropic.Pack.spot (Nat.pow 11 1)) q77 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q84 _ q88) 0 (@Tropic.checked q13 _ _ 11 rfl rfl) q89 :) :);
                                                                       have q93 := (fun (q82 : ¬Tropic.Good q13 false false (Tropic.Op.sub q13 (max (ieval d q70) 0) (ieval d q70))) => Tropic.Step.cmp_link _ _ _ _
                                                                       (Classical.byContradiction q91) q89 (Tropic.Op.maxComp q13 (ieval d q70) q18 q82) :); have q94 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q93) :);
                                                                       have q95 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q13 (max (ieval d q70) 0) q18) _ _ _ q75 q94 :); have q99 := (fun (q97 : Tropic.Good q13 true true (Tropic.Op.sub q13
                                                                       (max (ieval d q70) 0) q18)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) q89 (@Tropic.Step.sign_zero q13 _ (@Tropic.Op.maxY q13 _ q18) q97) :);
                                                                       have q101 := (fun (q73 : ¬Tropic.Promo q13 true (Tropic.Op.sub q13 (max (ieval d q70) 0) q18) (ieval d q70)) => have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 11 2))) (@Tropic.Lin.ofNotPromo q13 _ _ _ _ _ q76 q73) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q95 :); (Tropic.Lin.finish q13
                                                                       ({ base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 q20 (Tropic.fork q13 1 (fun h => max (ieval d q70) 0) fun h => ieval d q70)) (Tropic.fork q13 3 (fun h =>
                                                                       Tropic.Op.sub q13 (max (ieval d q70) 0) q18) (Tropic.fork q13 4 (fun h => Tropic.Op.sub q13 (max (ieval d q70) 0) (ieval d q70)) q22)) }) true (Tropic.Op.sub q13 (max
                                                                       (ieval d q70) 0) q18) true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q13 _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 11 1)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q96) 0 (@Tropic.checked q13 _ _ 11 rfl rfl) q99 :) :); have q102 := (Tropic.Step.promo_cmp _ _ _ _
                                                                       (Classical.byContradiction q101) :); have q103 := (Tropic.Step.cmp_link _ q33 _ _ q102 (@Tropic.Step.cmp_link q13 q33 _ _ (Classical.byContradiction q91) q89) :);
                                                                       have q105 := (Tropic.Mag.weak _ _ _ _ _ _ q76 _ _ q104 (m q70) q103 (Tropic.Mag.rootMark q13 (Scale.v G)) :); have q106 := (Tropic.Mag.plus _ _ _ _ q105 _
                                                                       (@Tropic.Mag.plus q13 _ _ _ (@Tropic.Mag.weak q13 _ _ q33 _ _ q77 _ _ q87 (Classical.byContradiction q91) q89 (@Tropic.Mag.twoMark q13 _)) _
                                                                       (@Tropic.Mag.weak q13 _ _ q33 _ _ q87 _ _ q76 q102 (@Tropic.Step.cmp_link q13 q33 _ _ (Classical.byContradiction q91) q89) (@Tropic.Mag.twoMark q13 _))) :);
                                                                       have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ q104 _ _ q77 q72 q16 _ q106 q107 :); (Tropic.Mag.finish _ _ q108 :) :); (And.intro q71 (Classical.byContradiction q109) :)
                                                                     exact fun (q1 : Probe) => have q69 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El I) (q5 : Plot q4) =>
                                                                       have q59 : (∀ (q6 : NSA.Obj.El q2.obj), 0 ≤ max (ieval d (q4 q6)) 0 ∧ Scale.Mod G (max (ieval d (q4 q6)) 0)) := (fun (q6 : NSA.Obj.El q2.obj) => let q7 := (ieval d
                                                                       (q4 q6) :); have q8 := (@le_max_right (NSA.Obj.El (fixed ℝ)) instLinearOrderHy q7 0 :); let q10 := (max q7 0 :); let q19 := (Tropic.Op.sub q13 q10 q18 :);
                                                                       let q21 := (Tropic.Op.sub q13 q10 q7 :); let q23 : (Tropic.Basis q13) := { base := 11, env := Tropic.fork q13 2 (Tropic.fork q13 0 q20 (Tropic.fork q13 1 (fun h => q10)
                                                                                                                                                    fun h => q7)) (Tropic.fork q13 3 (fun h => q19) (Tropic.fork q13 4 (fun h => q21) q22)) };
                                                                       have q24 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q23 4 q21 11 rfl rfl) _ _ (Tropic.spot_intro q13 q23 2 q7 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q13 q23 1 q10 11 rfl rfl) (Tropic.Op.subRow q13 q10 q7) :); have q25 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q23 3 q19 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q13 q23 5 q18 11 rfl rfl) _ _ (Tropic.spot_intro q13 q23 1 q10 11 rfl rfl) (Tropic.Op.subRow q13 q10 q18) :);
                                                                       have q26 := (Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzNeg _ _ _ q25) :); have q28 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _
                                                                       (Tropic.spot_intro q13 q23 5 q18 11 rfl rfl) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q26) (Tropic.Pack.spot
                                                                       (Nat.pow 11 5)) q28 :); have q34 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q13 q23 5 q18 11 rfl rfl) rfl :); have q38 := (Tropic.checked q13 q23
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1))) 11 rfl rfl :); have q56 := (Tropic.checked q13 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl :); have q58 := (fun (q9 : ¬Scale.Mod G q10) =>
                                                                       have q40 := (fun (q32 : ¬Tropic.Cmp q13 q33 q10 q19) => have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q23 3 q19 11 rfl rfl) q32 :);
                                                                       have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q34 (Tropic.Pack.spot (Nat.pow 11 3)) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _
                                                                       (@Tropic.Lin.ofZero q13 q23 _ q10 _ (Tropic.Lin.rzNeg _ _ _ q25)) _ q36 :); (Tropic.Lin.finish q13 q23 false q10 false (Tropic.Pack.spot (Nat.pow 11 1))
                                                                       (Tropic.spot_intro q13 q23 1 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                       (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) q37 0 q38
                                                                       (Tropic.Step.cmp_z q13 (Scale.v G) q10 q14 q9) :) :); have q42 := (fun (q31 : ¬Tropic.Good q13 false false q21) => Tropic.Step.cmp_link _ _ _ _
                                                                       (Classical.byContradiction q40) (Tropic.Step.cmp_z q13 (Scale.v G) q10 q14 q9) (Tropic.Op.maxComp q13 q7 q18 q31) :); have q43 := (Tropic.Step.of_zero _ _ true
                                                                       (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q13 q23 4 q21 11 rfl rfl) q43 :); have q49 := (fun
                                                                       (q46 : Tropic.Good q13 true true q19) => have q47 := (Tropic.Step.sign_zero _ q19 (Tropic.Op.maxY q13 q7 q18) q46 :); (Tropic.Step.cmp_link _ _ _ _
                                                                       (Classical.byContradiction q40) (Tropic.Step.cmp_z q13 (Scale.v G) q10 q14 q9) q47 :) :); have q51 := (fun (q17 : ¬Tropic.Promo q13 true q19 q7) =>
                                                                       have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q23 2 q7 11 rfl rfl) q17 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 11 2))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q44 :); (Tropic.Lin.finish q13 q23 true q19 true (Tropic.Pack.spot
                                                                       (Nat.pow 11 3)) (@Tropic.spot_intro q13 _ 3 q19 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.spot (Nat.pow 11 5)))
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q45) 0
                                                                       (@Tropic.checked q13 q23 _ 11 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51) :);
                                                                       have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) (Tropic.Step.cmp_z q13 (Scale.v G) q10 q14 q9) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q13 q23 2 q7 11 rfl rfl) _ _ (Tropic.spot_intro q13 q23 0 q14 11 rfl rfl) (m (q4 q6)) (Tropic.Step.cmp_link _ q33 _ _ q52 q53)
                                                                       (Tropic.Mag.rootMark q13 (Scale.v G)) :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.plus q13 q23 _ _ (@Tropic.Mag.weak q13 q23 _ q33 q10 _
                                                                       (Tropic.spot_intro q13 q23 1 q10 11 rfl rfl) q19 _ (Tropic.spot_intro q13 q23 3 q19 11 rfl rfl) (Classical.byContradiction q40) (Tropic.Step.cmp_z q13
                                                                       (Scale.v G) q10 q14 q9) (@Tropic.Mag.twoMark q13 _)) _ (@Tropic.Mag.weak q13 q23 _ q33 q19 _ (Tropic.spot_intro q13 q23 3 q19 11 rfl rfl) q7 _
                                                                       (Tropic.spot_intro q13 q23 2 q7 11 rfl rfl) q52 q53 (@Tropic.Mag.twoMark q13 _))) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q13 q23 0 q14 11 rfl rfl) _ _ (Tropic.spot_intro q13 q23 1 q10 11 rfl rfl) q9 q16 _ q55 q56 :); (Tropic.Mag.finish _ _ q57 :) :); (And.intro q8
                                                                       (Classical.byContradiction q58) :) :); have q62 := (fun (q60 : NSA.Obj.El q2.obj) => @instMaxHy._proof_1 ℝ Real.instMax (ieval d (q4 q60)) 0 :);
                                                                       have q63 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q2 :); have q64 := (Plot.app (@legal_ieval_const I (fixed ℝ) d q2) q5 :);
                                                                       have q65 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 0 q2 :); have q66 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ =>
                                                                       ℝ) q63 q64) q65 :); (@plot_subtype_mk _ (fun i => NSA.Obj.El (fixed ℝ)) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (fixed ℝ)) (fun i => q67) (fun i => max
                                                                       (ieval d (q4 i)) 0) q59 (@Transfer.Prog.plot_read _ _ _ _ _ _ q62 q66) :) :);
                                                                       (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Subtype q67) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                          instLawSubtype q67) (fun i i_1 => ⟨max (ieval d i_1) 0, q110 i_1⟩) q69 :)),fun i => ?_⟩
  change G.res (max (G.res (d i)) 0).val = G.res (max (d i) 0)
  rw [Scale.res_val,Scale.res_max (m i) (by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                             have q5 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                                             exact Classical.byContradiction q5)),Scale.res_zero]

/-- Roll structure for the model. Use alternative, legal lifts of times
to prove plot properties for push and pull; legality on points for fixed time only. -/
instance rolls (H : Motor b K) : H.model.Rolls where
  run x t := (clock t).run x
  push U t := (clock t).push U
  pull U t V := (clock t).pull U V

  run_nonpos _ _ h := by rw [clock_nonpos h,Tick.zero_run]
  run_run _ _ _ h k := by rw [clock_add h k,Tick.run_run]
  run_add _ _ _ := Tick.run_add ..
  act_run _ _ _ := Tick.act_run ..
  run_mem _ _ _ h := Tick.run_mem _ _ h
  mem_push _ _ _ := Tick.mem_push ..
  mem_pull _ _ _ _ := Tick.mem_pull ..
  dim_pull _ _ _ := Tick.dim_pull ..

  legal_run _ _ := by (rename_i p4_1 p4_2; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Tick.legal_run J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                         (plot_id J_1)))) (legal_auto (clock p4_2) J_1)) a_1)
  legal_push := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → K.Wire), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → (model H).Zone (x i)), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → Scale.R G), Plot x_2 → Plot fun i => Tick.push (clock (x_2 i)) (x_1 i) from
      fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j))
      (Plot.reindex a_1 r_1) x_2 a_2
    refine fun I A hA U hU t ht => (?_ : Plot fun i => Tick.push (clock (t i)) (U i))
    obtain ⟨d,_,e⟩ := clock_lift ht.asLegal
    simp only [fun i => Tick.push_congr _ _ (U i) (e i)]
    exact Plot.app (Plot.app (Plot.app (Tick.legal_push I) hA) (Plot.app (‹Legal d› I) (plot_id I))) hU
  legal_pull := by
    suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → K.Wire), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → (model H).Zone (x i)), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → Scale.R G), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → (model H).Zone
      (x i)), Plot x_3 → Plot fun i => Tick.pull (clock (x_2 i)) (x_1 i) (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => h J_3 (fun j => x (ieval r
      (ieval r_1 (ieval r_2 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex a_1 r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex a_2 r_2) x_3 a_3
    refine fun I A hA U hU t ht V hV => (?_ : Plot fun i => Tick.pull (clock (t i)) (U i) (V i))
    obtain ⟨d,_,e⟩ := clock_lift ht.asLegal
    simp only [fun i => Tick.pull_congr _ _ (U i) (V i) (e i)]
    exact Plot.app
            (Plot.app (Plot.app (Plot.app (Tick.legal_pull I) hA) (Plot.app (‹Legal d› I) (plot_id I))) hU) hV

variable {d : ℝˢ}

theorem clock_res (h : 0 ≤ d) (m : G.Mod d) :
    G.res (clock (G.res d)).val = G.res d := by
  change G.res (max (G.res d) 0).val = G.res d
  rw [Scale.res_val, max_eq_left (by (set_option backward.isDefEq.respectTransparency false in
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      let q5 := Scale.R.val (Scale.res G d)
                                      let q6 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5
                                      let q7 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d - q5) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => q5)
                                        (Tropic.fork q4 4 (fun h => d) fun h => Tropic.Step.zero q4)) }
                                      have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 0 (d - q5) 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 4 d 9 rfl rfl) (Tropic.Op.subRow q4 d q5)
                                      have q9 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q7 4 d 9 rfl rfl) h
                                      let q21 := Tropic.Step.two q4
                                      have q22 := Tropic.spot_intro q4 q7 1 (Tropic.Step.one q4) 9 rfl rfl
                                      have q24 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5))
                                      have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (d - q5)) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G d) m)
                                      have q36 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 q6 _ (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) q5 _ (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) _ _
                                        (@Tropic.spot_intro q4 q7 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q5)))
                                      have q37 := Tropic.spot_intro q4 q7 5 (Tropic.Step.zero q4) 9 rfl rfl
                                      have q45 := Tropic.checked q4 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                      have q47 := fun (q1 : ¬0 ≤ Scale.res G d) => have q14 := (fun (q13 : Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q13) :); have q16 := (fun (q2 : ¬Tropic.Promo q4 true q5
                                        (d - q5)) => have q10 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q7 0 (d - q5) 9 rfl rfl) q2 :); have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q9
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q10 :); have q12 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q8) _ q11 :); (Tropic.Lin.finish q4 q7 true q5 false
                                        (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q12 0
                                        (@Tropic.checked q4 q7 _ 9 rfl rfl) q14 :) :); have q17 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q16) :); have q20 := (fun (q18 : Tropic.Good q4 false false q5) =>
                                        have q19 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (Scale.res G d)) (Tropic.Step.of_zero q4 q5 false q18) :); (q1 q19 :) :); have q28 := (fun (q25 : @Eq (NSA.Obj.El (fixed ℝ))
                                        (@Scale.R.val G 0) q5) => have q26 := (Tropic.Step.of_zero q4 q5 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q5) q25) :); have q27 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0
                                        (Scale.res G d)) q26 :); (q1 q27 :) :); have q29 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 (Scale.res G d)) (Iff.mpr q24 q28) :); have q31 := (fun (q23 : ¬Tropic.Cmp q4 (Scale.v G)
                                        (Tropic.Step.one q4) q6) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q6) (@Iff.refl _) q29 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _
                                        (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q34 := (Tropic.Mag.weak _ _ _ q21 _ _
                                        (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 0 (d - q5) 9 rfl rfl) q17 q20 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q40 := (Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) :); have q42 := (fun (q35 : ¬Tropic.Cmp q4 q21 q6 q5) => have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                        (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) q35 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q6 true _ _ q37 rfl)
                                        (Tropic.Pack.spot (Nat.pow 9 3)) q38 :); (Tropic.Lin.finish q4 q7 false q6 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 0 (@Tropic.checked q4 q7 _ 9 rfl rfl) q40 :) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                                        (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) (Classical.byContradiction q42) q40 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                        have q44 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q34 _ q43) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q7 0 (d - q5) 9 rfl rfl) _ _ q22 q32
                                        (Tropic.Step.cmp_link _ q21 _ _ q17 q20) _ q44 q45 :); (Tropic.Mag.finish _ _ q46 :)
                                      exact Classical.byContradiction q47))]

theorem roll_eq_push (v : Tick G) (U : H.model.Zone A) :
    U.roll (G.res v.val) = v.push U :=
  Tick.push_congr _ _ _ (clock_res v.nonneg v.mod)

theorem pre_eq_pull (v : Tick G) (U V : H.model.Zone A) :
    U.rollPre (G.res v.val) V = v.pull U V :=
  Tick.pull_congr _ _ _ _ (clock_res v.nonneg v.mod)

theorem roll_mem_iff (v : Tick G) (U : H.model.Zone A) (p : H.model.Pin o A) :
    p.roll (G.res v.val) ∈ₕ U ↔ v.run p ∈ₕ U :=
  Tick.run_mem_congr _ _ _ (clock_res v.nonneg v.mod) _

variable (H)

theorem plus_le (E : H.Ticket A) {g} (hg : b.Ok g) :
    H.zone (E.plus hg) ≤ H.zone E :=
  fun {_} => pts_plus hg

theorem locked_zone {E : H.Ticket A} {g} (hg : b.Ok g)
    (k : H.Knows o (E.full (H.eye A)) g) {u} (pu : H.Plays o u) (sol : H.Silent o (u ▷ E.g)) :
    H.pin o (u ⋆ₑ E.x) ∈ₕ H.zone (E.plus hg) ↔ H.Silent o (u ▷ g) :=
  locked k pu sol hg

/-- Test a locked guard on a rolled point by testing it earlier. -/
theorem roll_locked (v : Tick G) (E : H.Ticket A) {g} (hg : b.Ok g)
    (k : H.Knows o (E.full (H.eye A)) g) {p : H.model.Pin o A} (hp : p ∈ₕ H.zone E) :
    p.roll (G.res v.val) ∈ₕ H.zone (E.plus hg) ↔
      p ∈ₕ H.zone (E.plus (hg.shift v.neg_mod)) := by
  obtain ⟨i,w,h,rfl⟩ := H.mem_zone.mp hp
  obtain ⟨u,t,e⟩ := v.transport (E := E) w h
  have early : H.Knows o g (g.shift (-v.val)) := by
    simpa using Knows.unshift (M := H.toMarket) (o := o)
      (hg.shift v.neg_mod) v.mod v.nonneg
  rw [roll_mem_iff,e,H.locked_zone hg k u t,H.locked_zone _ (k.trans early) w.plays h]
  simpa [Guard.tick,Guard.move,Guard.load_shift,hop,← Op.mul_load] using
    silent_tick (M := H.toMarket) (o := o) (g := plug i ▷ g.shift (-v.val)) v.mod
