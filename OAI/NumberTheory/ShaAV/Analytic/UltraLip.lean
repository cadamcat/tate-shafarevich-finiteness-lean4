-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Analytic.Convergence

/-!
# Closed-polydisc Lipschitz bound from a coefficient bound

At a finite world, if the appropriately scaled coefficients are bounded by `B`,
the values on the closed polydisc (wherever given by convergent sums) are also
bounded by `B`, and differences by `B` times the normalized distance.

This formulation works even for boundary points: neither the radius nor the
coefficient bound needs slack.
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.EC.World
open MvPowerSeries Filter

variable {w : World} [Mist.Ultra w.v] {ι : Type*} {r : ι → ℝ} {x y : ι → ℂ}

/-- Monomial difference bound, in normalized coordinates. -/
lemma ultra_monomial_lip (hx : x ∈ w.cdisc r) (hy : y ∈ w.cdisc r)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, w.v (x i - y i) ≤ r i * d) (α : ι →₀ ℕ) :
    w.v (monomialValue α x - monomialValue α y) ≤ monomialValue α r * d := by
  let P (a b : ℂ) (s : ℝ) := w.v a ≤ s ∧ w.v b ≤ s ∧ w.v (a - b) ≤ s * d
  have one : P 1 1 1 := by simp [P, hd]
  have mul {a b c e s t} (h₁ : P a b s) (h₂ : P c e t) : P (a * c) (b * e) (s * t) := by
    unfold P at h₁ h₂ ⊢
    rw [show a * c - b * e = a * (c - e) + (a - b) * e by ring]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := DFunLike.coe (v w) (a * c)
     let q3 := DFunLike.coe (v w) (b * e)
     let q4 := DFunLike.coe (v w) (a * (c - e) + (a - b) * e)
     let q5 : ℝ := Tropic.Op.mul Mist.kit s t
     let q6 := Real.log q5
     let q7 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log s) (Real.log t)) q6
     let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q6
     let q9 := DFunLike.coe (v w) a
     let q10 := DFunLike.coe (v w) c
     let q11 : ℝ := Tropic.Op.mul Mist.kit q9 q10
     let q12 : ℝ := Tropic.Op.sub Mist.kit (Real.log q3) q6
     let q13 := DFunLike.coe (v w) b
     let q14 := DFunLike.coe (v w) e
     let q15 : ℝ := Tropic.Op.mul Mist.kit q13 q14
     let q16 : ℝ := Tropic.Op.mul Mist.kit q5 d
     let q17 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log d)) (Real.log q16)
     let q18 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q16)
     let q19 : ℝ := Tropic.Op.mul Mist.kit s d
     let q20 := DFunLike.coe (v w) (a - b)
     let q21 := DFunLike.coe (v w) ((a - b) * e)
     let q22 : ℝ := Tropic.Op.mul Mist.kit q20 q14
     let q23 : ℝ := Tropic.Op.mul Mist.kit t d
     let q24 := DFunLike.coe (v w) (c - e)
     let q25 := DFunLike.coe (v w) (a * (c - e))
     let q26 : ℝ := Tropic.Op.mul Mist.kit q9 q24
     let q27 : (Tropic.Basis Mist.kit) := { base := 47, env := Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log s) (Tropic.fork Mist.kit 1 (fun h =>
                                              Real.log t) fun h => Tropic.Op.add Mist.kit (Real.log s) (Real.log t))) (Tropic.fork Mist.kit 3 (fun h => q7) (Tropic.fork Mist.kit 4 (fun h => q6) fun h => q8))) (Tropic.fork Mist.kit 8
                                              (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log s)) fun h => Real.log q9)) (Tropic.fork Mist.kit 9 (fun h =>
                                              Tropic.Op.sub Mist.kit (Real.log q10) (Real.log t)) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 17
                                              (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h =>
                                              Real.log q11) fun h => q12)) (Tropic.fork Mist.kit 15 (fun h => Real.log q3) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log s)) fun h => Real.log q13)))
                                              (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log t)) (Tropic.fork Mist.kit 19 (fun h => Real.log q14) fun h => Tropic.Op.add Mist.kit
                                              (Real.log q13) (Real.log q14))) (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) (Real.log q14)) (Real.log q15)) (Tropic.fork Mist.kit 22
                                              (fun h => Real.log q15) fun h => Real.log d))))) (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 24 (fun h => Tropic.Op.add Mist.kit q6
       (Real.log d)) (Tropic.fork Mist.kit 25 (fun h => q17) fun h => Real.log q16)) (Tropic.fork Mist.kit 27 (fun h => q18) (Tropic.fork Mist.kit 28 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit (Real.log s) (Real.log d))))
       (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log s) (Real.log d)) (Real.log q19)) (Tropic.fork Mist.kit 31 (fun h => Real.log q19) fun h => Tropic.Op.sub Mist.kit
       (Real.log q20) (Real.log q19))) (Tropic.fork Mist.kit 33 (fun h => Real.log q20) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q4)) fun h => Real.log q21)))) (Tropic.fork Mist.kit 41
       (Tropic.fork Mist.kit 38 (Tropic.fork Mist.kit 36 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q14)) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q14))
       (Real.log q22)) fun h => Real.log q22)) (Tropic.fork Mist.kit 39 (fun h => Tropic.Op.add Mist.kit (Real.log t) (Real.log d)) (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log t) (Real.log d))
       (Real.log q23)) fun h => Real.log q23))) (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 42 (fun h => Tropic.Op.sub Mist.kit (Real.log q24) (Real.log q23)) (Tropic.fork Mist.kit 43 (fun h => Real.log q24) fun h =>
       Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q25))) (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 45 (fun h => Real.log q25) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q24)) (Tropic.fork Mist.kit 47 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q24)) (Real.log q26)) fun h => Real.log q26))))) }
     have q28 := Tropic.spot_intro Mist.kit q27 0 (Real.log s) 47 rfl rfl
     have q29 := Tropic.spot_intro Mist.kit q27 1 (Real.log t) 47 rfl rfl
     have q30 := Tropic.spot_intro Mist.kit q27 2 (Tropic.Op.add Mist.kit (Real.log s) (Real.log t)) 47 rfl rfl
     have q31 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log s) (Real.log t))
     have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q31)
     have q33 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log s) (Real.log t)) q6
     have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 3 q7 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 4 q6 47 rfl rfl) _ _ q30 q33
     have q35 := Tropic.spot_intro Mist.kit q27 6 (Real.log q2) 47 rfl rfl
     have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 5 q8 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 4 q6 47 rfl rfl) _ _ q35 (Tropic.Op.subRow Mist.kit (Real.log q2) q6)
     have q37 := Tropic.spot_intro Mist.kit q27 8 (Real.log q9) 47 rfl rfl
     have q38 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log s)
     have q39 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 7 _ 47 rfl rfl) _ _ q28 _ _ q37 q38
     have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) _ q39
     have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q34) _ q40
     have q42 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q27 _ _ q35 _ _ (@Tropic.spot_intro _ q27 13 _ 47 rfl rfl) (@Mist.Rule.eq_log q2 q11 (@Mist.Abs.mul _ _ _ a c)))
     have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 12 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 13 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 11 _ 47 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q42
     have q44 := Tropic.spot_intro Mist.kit q27 10 (Real.log q10) 47 rfl rfl
     have q45 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log t)
     have q46 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 9 _ 47 rfl rfl) _ _ q29 _ _ q44 q45
     have q47 := Tropic.Lin.radd _ _ _ _ q37 _ _ q44 _ _ (@Tropic.spot_intro _ q27 11 _ 47 rfl rfl) rfl
     have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q46 _ q47) _ q43
     have q49 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q48)
     let q53 : ℝ := Tropic.Op.sub Mist.kit q3 q5
     have q54 := Tropic.spot_intro Mist.kit q27 15 (Real.log q3) 47 rfl rfl
     have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 14 q12 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 4 q6 47 rfl rfl) _ _ q54 (Tropic.Op.subRow Mist.kit (Real.log q3) q6)
     have q56 := Tropic.spot_intro Mist.kit q27 17 (Real.log q13) 47 rfl rfl
     have q57 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log s)
     have q58 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 16 _ 47 rfl rfl) _ _ q28 _ _ q56 q57
     have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q55) _ q58
     have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q34) _ q59
     have q61 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q27 _ _ q54 _ _ (@Tropic.spot_intro _ q27 22 _ 47 rfl rfl) (@Mist.Rule.eq_log q3 q15 (@Mist.Abs.mul _ _ _ b e)))
     have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 21 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 22 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 20 _ 47 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q61
     have q63 := Tropic.spot_intro Mist.kit q27 19 (Real.log q14) 47 rfl rfl
     have q64 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log t)
     have q65 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 18 _ 47 rfl rfl) _ _ q29 _ _ q63 q64
     have q66 := Tropic.Lin.radd _ _ _ _ q56 _ _ q63 _ _ (@Tropic.spot_intro _ q27 20 _ 47 rfl rfl) rfl
     have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q65 _ q66) _ q62
     have q68 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q60 _ q67)
     have q71 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 s)) (Tropic.Op.leSub Mist.kit q9 s) (@And.left _ _ h₁)
     have q72 := And.left (@Mist.Abs.basic ℂ Complex.instField (v w) a)
     have q73 := fun (q70 : ¬Tropic.Good Mist.kit true false s) => Mist.Rule.bridge_np q9 s true q71 q70 q72
     have q75 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 t)) (Tropic.Op.leSub Mist.kit q10 t) (@And.left _ _ h₂)
     have q76 := And.left (@Mist.Abs.basic ℂ Complex.instField (v w) c)
     have q77 := fun (q74 : ¬Tropic.Good Mist.kit true false t) => Mist.Rule.bridge_np q10 t true q75 q74 q76
     have q78 := Tropic.Step.prod_sign _ _ _ q5 rfl _ _ (Classical.byContradiction q73) (Classical.byContradiction q77)
     have q79 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul ℂ Complex.instField (v w) b e)
     have q80 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 s)) (Tropic.Op.leSub Mist.kit q13 s) (@And.left _ _ (@And.right _ _ h₁))
     have q86 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 t)) (Tropic.Op.leSub Mist.kit q14 t) (@And.left _ _ (@And.right _ _ h₂))
     have q121 := fun (q52 : ¬Tropic.Good Mist.kit true true q53) => have q84 := (fun (q69 : Tropic.Good Mist.kit false false s) => have q81 := (Mist.Rule.bridge_nn q13 s true q80 (Tropic.Step.of_zero Mist.kit s true q69) :);
       have q82 := (Tropic.Step.prod_sign Mist.kit q13 q14 q15 rfl true false q81 (@And.left _ _ (@Mist.Abs.basic _ _ _ e)) :); have q83 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q15) q79 q82 :);
       (Mist.Rule.bridge_pn q3 q5 false q52 q78 q83 :) :); have q90 := (fun (q85 : Tropic.Good Mist.kit false false t) => have q87 := (Mist.Rule.bridge_nn q14 t true q86 (Tropic.Step.of_zero Mist.kit t true q85) :);
       have q88 := (Tropic.Step.prod_sign Mist.kit q13 q14 q15 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ b)) q87 :); have q89 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q15) q79 q88 :);
       (Mist.Rule.bridge_pn q3 q5 false q52 q78 q89 :) :); have q91 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit s t q5 rfl q84 q90) :); have q92 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
       (Tropic.spot_intro Mist.kit q27 3 q7 47 rfl rfl) (Tropic.Step.of_zero Mist.kit q7 true q91) :); have q93 := (Tropic.Lin.plus _ _ _ _ _ q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))) q92 :); have q97 := (fun
       (q94 : Tropic.Good Mist.kit true true q13) => have q95 := (Tropic.Step.prod_sign _ _ q14 q15 rfl _ false q94 (@And.left _ _ (@Mist.Abs.basic _ _ _ e)) :); have q96 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
       (Tropic.Good Mist.kit true true q15) q79 q95 :); (Mist.Rule.bridge_pn q3 q5 false q52 q78 q96 :) :); have q98 := (Tropic.Lin.ofGood _ _ true q12 true _ _ (@Tropic.spot_intro _ q27 16 _ 47 rfl rfl)
       (Mist.Rule.bridge_lr q13 s false q80 q97) :); have q102 := (fun (q99 : Tropic.Good Mist.kit true true q14) => have q100 := (Tropic.Step.prod_sign _ q13 _ q15 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ b)) q99 :);
       have q101 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q15) q79 q100 :); (Mist.Rule.bridge_pn q3 q5 false q52 q78 q101 :) :); have q103 := (Tropic.Lin.ofGood _ _ true q12 true _ _
       (@Tropic.spot_intro _ q27 18 _ 47 rfl rfl) (Mist.Rule.bridge_lr q14 t false q86 q102) :); have q107 := (fun (q104 : Tropic.Good Mist.kit false false q13) => have q105 := (Tropic.Step.prod_sign _ _ q14 q15 rfl _ false
       (Tropic.Step.of_zero Mist.kit q13 true q104) (@And.left _ _ (@Mist.Abs.basic _ _ _ e)) :); have q106 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q15) q79 q105 :);
       (Mist.Rule.bridge_pn q3 q5 false q52 q78 q106 :) :); have q111 := (fun (q108 : Tropic.Good Mist.kit false false q14) => have q109 := (Tropic.Step.prod_sign _ q13 _ q15 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ b))
       (Tropic.Step.of_zero Mist.kit q14 true q108) :); have q110 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q15) q79 q109 :); (Mist.Rule.bridge_pn q3 q5 false q52 q78 q110 :) :);
       have q112 := (Tropic.Step.prod_nz Mist.kit q13 q14 q15 rfl q107 q111 :); have q113 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) (Real.log q14)) (Real.log q15)) false
       (Mist.Rule.log_mul _ _ _ rfl q112) :); have q114 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro _ q27 21 _ 47 rfl rfl) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 18))) q103 (Tropic.Pack.spot (Nat.pow 47 21)) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16))) q98 _ q115 :); have q119 := (fun
       (q117 : Tropic.Good Mist.kit true true q5) => Tropic.Step.prod_nz Mist.kit s t q5 rfl q84 q90 (Tropic.Step.sign_zero _ _ q78 q117) :);
       (Tropic.Lin.finish Mist.kit q27 true q12 true (Tropic.Pack.spot (Nat.pow 47 14)) (Tropic.spot_intro Mist.kit q27 14 q12 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 14))
          (Tropic.Pack.spot (Nat.pow 47 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 16)) (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 47 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 47 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20))))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 47 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.spot (Nat.pow 47 21))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q116) 0 (@Tropic.checked _ q27 _ 47 rfl rfl) (Mist.Rule.bridge_s q3 q5 false q52 q119) :)
     have q122 := @Iff.mpr _ (Tropic.Good Mist.kit true true q53) (Tropic.Op.leSub Mist.kit q3 q5) (Classical.byContradiction q121)
     let q124 : ℝ := Tropic.Op.sub Mist.kit q4 q16
     have q125 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 q6 _ (Tropic.spot_intro Mist.kit q27 4 q6 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 23 _ 47 rfl rfl) _ _
       (@Tropic.spot_intro _ q27 24 _ 47 rfl rfl) rfl))
     have q126 := Tropic.spot_intro Mist.kit q27 26 (Real.log q16) 47 rfl rfl
     have q127 := Tropic.spot_intro Mist.kit q27 28 (Real.log q4) 47 rfl rfl
     have q128 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q16)
     have q129 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 27 q18 47 rfl rfl) _ _ q126 _ _ q127 q128
     have q130 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q129) _ q39
     have q131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q27 q17 _ (@Tropic.spot_intro _ q27 25 q17 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 26 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 24 _ 47 rfl rfl)
       (@Tropic.Op.subRow _ _ _)) _ q130
     have q132 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q125) _ q131
     have q133 := Tropic.spot_intro Mist.kit q27 23 (Real.log d) 47 rfl rfl
     have q134 := Tropic.spot_intro Mist.kit q27 39 (Tropic.Op.add Mist.kit (Real.log t) (Real.log d)) 47 rfl rfl
     have q135 := Tropic.Lin.radd _ _ _ _ q29 _ _ q133 _ _ q134 rfl
     have q136 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 40 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 41 _ 47 rfl rfl) _ _ q134 (@Tropic.Op.subRow _ _ _))
     have q137 := Tropic.spot_intro Mist.kit q27 41 (Real.log q23) 47 rfl rfl
     have q138 := Tropic.spot_intro Mist.kit q27 43 (Real.log q24) 47 rfl rfl
     have q139 := Tropic.Op.subRow Mist.kit (Real.log q24) (Real.log q23)
     have q140 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 42 _ 47 rfl rfl) _ _ q137 _ _ q138 q139
     have q141 := Tropic.Lin.rzPlus _ _ _ q135 _ (Tropic.Lin.rzPlus _ _ _ q136 _ q140)
     have q142 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q27 _ _ (@Tropic.spot_intro _ q27 45 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 48 _ 47 rfl rfl) (@Mist.Rule.eq_log q25 q26 (@Mist.Abs.mul _ _ _ a _)))
     have q143 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 47 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 48 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 46 _ 47 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q142
     have q144 := Tropic.spot_intro Mist.kit q27 44 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q25)) 47 rfl rfl
     have q145 := Tropic.spot_intro Mist.kit q27 45 (Real.log q25) 47 rfl rfl
     have q146 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q25)
     have q147 := Tropic.Lin.radd _ _ _ _ q144 _ _ q145 _ _ q127 q146
     have q148 := Tropic.Lin.radd _ _ _ _ q37 _ _ q138 _ _ (@Tropic.spot_intro _ q27 46 _ 47 rfl rfl) rfl
     have q149 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q147 _ q148) _ q143
     have q150 := Tropic.Lin.rzPlus _ _ _ q132 _ (Tropic.Lin.rzPlus _ _ _ q141 _ q149)
     have q152 := Tropic.Step.prod_sign _ _ _ _ rfl false false q78 hd
     have q154 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q27 q17 _ (@Tropic.spot_intro _ q27 25 q17 47 rfl rfl) _ _ q126 _ _ (@Tropic.spot_intro _ q27 24 _ 47 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.rzPlus _ q27 _
       (Tropic.Lin.rzNeg _ _ _ q129) _ (@Tropic.Lin.radd _ q27 _ _ q28 _ _ q133 _ _ (@Tropic.spot_intro _ q27 29 _ 47 rfl rfl) rfl))
     have q155 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q125) _ q154
     have q156 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 30 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 31 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 29 _ 47 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q157 := Tropic.spot_intro Mist.kit q27 31 (Real.log q19) 47 rfl rfl
     have q158 := Tropic.spot_intro Mist.kit q27 33 (Real.log q20) 47 rfl rfl
     have q159 := Tropic.Op.subRow Mist.kit (Real.log q20) (Real.log q19)
     have q160 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 32 _ 47 rfl rfl) _ _ q157 _ _ q158 q159
     have q161 := Tropic.Lin.rzPlus _ _ _ q156 _ (Tropic.Lin.rzPlus _ _ _ q160 _ q65)
     have q162 := Tropic.spot_intro Mist.kit q27 34 (Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q4)) 47 rfl rfl
     have q163 := Tropic.spot_intro Mist.kit q27 35 (Real.log q21) 47 rfl rfl
     have q164 := Tropic.Op.subRow Mist.kit (Real.log q21) (Real.log q4)
     have q165 := Tropic.Lin.radd _ _ _ _ q162 _ _ q127 _ _ q163 q164
     have q166 := Tropic.Lin.radd _ _ _ _ q158 _ _ q63 _ _ (@Tropic.spot_intro _ q27 36 _ 47 rfl rfl) rfl
     have q167 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q165) _ q166
     have q168 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q27 _ _ q163 _ _ (@Tropic.spot_intro _ q27 38 _ 47 rfl rfl) (@Mist.Rule.eq_log q21 q22 (@Mist.Abs.mul _ _ _ _ e)))
     have q169 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 37 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 38 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 36 _ 47 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q168
     have q170 := Tropic.Lin.rzPlus _ _ _ q161 _ (Tropic.Lin.rzPlus _ _ _ q167 _ q169)
     have q171 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q155 _ q170)
     have q174 := @Mist.Abs.mul ℂ Complex.instField (v w) (a - b) e
     have q176 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 q19)) (Tropic.Op.leSub Mist.kit q20 q19) (@And.right _ _ (@And.right _ _ h₁))
     have q200 := Tropic.spot_intro Mist.kit q27 30 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log s) (Real.log d)) (Real.log q19)) 47 rfl rfl
     have q239 := @Mist.Abs.mul ℂ Complex.instField (v w) a (c - e)
     have q247 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q24 q23)) (Tropic.Op.leSub Mist.kit q24 q23) (@And.right _ _ (@And.right _ _ h₂))
     have q272 := Tropic.spot_intro Mist.kit q27 40 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log t) (Real.log d)) (Real.log q23)) 47 rfl rfl
     have q303 := fun (q123 : ¬Tropic.Good Mist.kit true true q124) => have q237 := (fun (q153 : ¬DFunLike.coe (v w) (a * (c - e) + (a - b) * e) ≤ q25) => have q173 := (@Iff.mp _ (Tropic.Good Mist.kit false false
       (Tropic.Op.sub Mist.kit q21 q4)) (Tropic.Op.eqSub Mist.kit q21 q4) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ _ _ _ qi1)) q153) :); have q180 := (fun (q172 : Tropic.Good Mist.kit false false s) =>
       have q175 := (Tropic.Step.prod_sign Mist.kit s d q19 (@Eq.refl ℝ q19) true false (Tropic.Step.of_zero Mist.kit s true q172) hd :); have q177 := (Tropic.Step.prod_sign Mist.kit q20 q14 q22 rfl true false
       (Mist.Rule.bridge_nn q20 q19 true q176 q175) (@And.left _ _ (@Mist.Abs.basic _ _ _ e)) :); have q178 := (@Iff.mpr (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true q174) q177 :);
       (Mist.Rule.bridge_np q21 q4 false (Tropic.Step.of_zero _ _ false q173) (Mist.Rule.bridge_pn q4 q16 false q123 q152) q178 :) :); have q186 := (fun (q181 : Tropic.Good Mist.kit false false t) =>
       have q182 := (Mist.Rule.bridge_nn q14 t true q86 (Tropic.Step.of_zero Mist.kit t true q181) :); have q183 := (Tropic.Step.prod_sign Mist.kit q20 q14 q22 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q182 :);
       have q184 := (@Iff.mpr (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true q174) q183 :); (Mist.Rule.bridge_np q21 q4 false (Tropic.Step.of_zero _ _ false q173)
       (Mist.Rule.bridge_pn q4 q16 false q123 q152) q184 :) :); have q187 := (Tropic.Step.prod_nz Mist.kit s t q5 rfl q180 q186 :); have q188 := (Tropic.Step.of_zero Mist.kit q7 true (Mist.Rule.log_mul _ _ _ rfl q187) :);
       have q189 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro Mist.kit q27 3 q7 47 rfl rfl) q188 :); have q190 := (Tropic.Lin.plus _ _ _ _ _ q171 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))) q189 :); have q196 := (fun
       (q191 : Tropic.Good Mist.kit false false d) => have q192 := (Tropic.Step.prod_sign _ _ _ q19 rfl _ _ (Classical.byContradiction q73) (Tropic.Step.of_zero Mist.kit d true q191) :);
       have q193 := (Tropic.Step.prod_sign Mist.kit q20 q14 q22 rfl true false (Mist.Rule.bridge_nn q20 q19 true q176 q192) (@And.left _ _ (@Mist.Abs.basic _ _ _ e)) :); have q194 := (@Iff.mpr (Tropic.Good Mist.kit true true q21)
       (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true q174) q193 :); (Mist.Rule.bridge_np q21 q4 false (Tropic.Step.of_zero _ _ false q173) (Mist.Rule.bridge_pn q4 q16 false q123 q152) q194 :) :);
       have q197 := (Tropic.Step.prod_nz Mist.kit q5 d q16 (@Eq.refl ℝ q16) q187 q196 :); have q198 := (Tropic.Step.of_zero Mist.kit q17 true (Mist.Rule.log_mul _ _ _ rfl q197) :); have q199 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
       (Tropic.spot_intro Mist.kit q27 25 q17 47 rfl rfl) q198 :); have q201 := (Tropic.Step.prod_nz Mist.kit s d q19 rfl q180 q196 :); have q202 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log s)
       (Real.log d)) (Real.log q19)) false (Mist.Rule.log_mul _ _ _ rfl q201) :); have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 25))) q199 (Tropic.Pack.spot (Nat.pow 47 30))
       (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q200 q202) :); have q208 := (fun (q204 : Tropic.Good Mist.kit true true q20) => have q205 := (Tropic.Step.prod_sign _ _ q14 q22 rfl _ false q204 (@And.left _ _ (@Mist.Abs.basic _ _ _ e)) :);
       have q206 := (@Iff.mpr (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true q174) q205 :); (Mist.Rule.bridge_np q21 q4 false (Tropic.Step.of_zero _ _ false q173)
       (Mist.Rule.bridge_pn q4 q16 false q123 q152) q206 :) :); have q209 := (Tropic.Lin.ofGood _ _ true q18 true _ _ (@Tropic.spot_intro _ q27 32 _ 47 rfl rfl) (Mist.Rule.bridge_lr q20 q19 false q176 q208) :); have q214 := (fun
       (q210 : Tropic.Good Mist.kit true true q14) => have q211 := (Tropic.Step.prod_sign _ q20 _ q22 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q210 :); have q212 := (@Iff.mpr (Tropic.Good Mist.kit true true q21)
       (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true q174) q211 :); (Mist.Rule.bridge_np q21 q4 false (Tropic.Step.of_zero _ _ false q173) (Mist.Rule.bridge_pn q4 q16 false q123 q152) q212 :) :);
       have q215 := (Tropic.Lin.ofGood _ _ true q18 true _ _ (@Tropic.spot_intro _ q27 18 _ 47 rfl rfl) (Mist.Rule.bridge_lr q14 t false q86 q214) :); have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 32))) q209 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18))) q215 :); have q221 := (fun (q217 : Tropic.Good Mist.kit false false q20) => have q218 := (Tropic.Step.prod_sign _ _ q14 q22 rfl _ false
       (Tropic.Step.of_zero Mist.kit q20 true q217) (@And.left _ _ (@Mist.Abs.basic _ _ _ e)) :); have q219 := (@Iff.mpr (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true q174) q218 :);
       (Mist.Rule.bridge_np q21 q4 false (Tropic.Step.of_zero _ _ false q173) (Mist.Rule.bridge_pn q4 q16 false q123 q152) q219 :) :); have q226 := (fun (q222 : Tropic.Good Mist.kit false false q14) =>
       have q223 := (Tropic.Step.prod_sign _ q20 _ q22 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q14 true q222) :); have q224 := (@Iff.mpr (Tropic.Good Mist.kit true true q21)
       (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true q174) q223 :); (Mist.Rule.bridge_np q21 q4 false (Tropic.Step.of_zero _ _ false q173) (Mist.Rule.bridge_pn q4 q16 false q123 q152) q224 :) :);
       have q227 := (Tropic.Step.prod_nz Mist.kit q20 q14 q22 rfl q221 q226 :); have q228 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q14)) (Real.log q22)) false
       (Mist.Rule.log_mul _ _ _ rfl q227) :); have q229 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q27 37 _ 47 rfl rfl) q228 :); have q230 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q21)
       (Real.log q4)) false (Mist.Rule.bridge_eq _ _ q173) :); have q231 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q162 q230) (Tropic.Pack.spot (Nat.pow 47 37)) q229 :);
       have q232 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q190 _ q203) _ (Tropic.Lin.plus _ _ _ _ _ q216 _ q231) :); have q235 := (fun (q233 : Tropic.Good Mist.kit true true q16) => Tropic.Step.prod_nz Mist.kit q5 d q16
       (@Eq.refl ℝ q16) q187 q196 (Tropic.Step.sign_zero _ _ q152 q233) :); (Tropic.Lin.finish Mist.kit q27 true q18 true (Tropic.Pack.spot (Nat.pow 47 27)) (Tropic.spot_intro Mist.kit q27 27 q18 47 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.spot (Nat.pow 47 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 24))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 47 25)) (Tropic.Pack.spot (Nat.pow 47 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 27))
       (Tropic.Pack.spot (Nat.pow 47 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot (Nat.pow 47 23))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 29))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 30)) (Tropic.Pack.spot (Nat.pow 47 31))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 32)) (Tropic.Pack.spot (Nat.pow 47 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 33)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 33)) (Tropic.Pack.spot
       (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 36))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 37)) (Tropic.Pack.spot (Nat.pow 47 38)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 36))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 38))))))))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 25))) (Tropic.Pack.spot (Nat.pow 47 30)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 32)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.spot (Nat.pow 47 37))))) q232 0 (@Tropic.checked _ q27 _ 47 rfl rfl)
       (Mist.Rule.bridge_s q4 q16 false q123 q235) :) :); have q238 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q25)) (Tropic.Op.leSub Mist.kit q4 q25) (Classical.byContradiction q237) :); have q244 := (fun
       (q151 : Tropic.Good Mist.kit false false s) => have q240 := (Mist.Rule.bridge_nn q9 s true q71 (Tropic.Step.of_zero Mist.kit s true q151) :); have q241 := (Tropic.Step.prod_sign Mist.kit q9 q24 q26 rfl true false q240 (@And.left _ _
       (@Mist.Abs.basic _ _ _ _)) :); have q242 := (@Iff.mpr (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q26) (Mist.Rule.eq_sign _ _ true q239) q241 :); (Mist.Rule.bridge_pn q4 q16 false q123 q152
       (Mist.Rule.bridge_nn q4 q25 true q238 q242) :) :); have q251 := (fun (q245 : Tropic.Good Mist.kit false false t) => have q246 := (Tropic.Step.prod_sign Mist.kit t d q23 (@Eq.refl ℝ q23) true false
       (Tropic.Step.of_zero Mist.kit t true q245) hd :); have q248 := (Tropic.Step.prod_sign Mist.kit q9 q24 q26 rfl false true q72 (Mist.Rule.bridge_nn q24 q23 true q247 q246) :); have q249 := (@Iff.mpr (Tropic.Good Mist.kit true true q25)
       (Tropic.Good Mist.kit true true q26) (Mist.Rule.eq_sign _ _ true q239) q248 :); (Mist.Rule.bridge_pn q4 q16 false q123 q152 (Mist.Rule.bridge_nn q4 q25 true q238 q249) :) :);
       have q252 := (Tropic.Step.prod_nz Mist.kit s t q5 rfl q244 q251 :); have q253 := (Tropic.Step.of_zero Mist.kit q7 true (Mist.Rule.log_mul _ _ _ rfl q252) :); have q254 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
       (Tropic.spot_intro Mist.kit q27 3 q7 47 rfl rfl) q253 :); have q255 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q150) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))) q254 :); have q261 := (fun
       (q256 : Tropic.Good Mist.kit false false d) => have q257 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ _ (Classical.byContradiction q77) (Tropic.Step.of_zero Mist.kit d true q256) :);
       have q258 := (Tropic.Step.prod_sign Mist.kit q9 q24 q26 rfl false true q72 (Mist.Rule.bridge_nn q24 q23 true q247 q257) :); have q259 := (@Iff.mpr (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q26)
       (Mist.Rule.eq_sign _ _ true q239) q258 :); (Mist.Rule.bridge_pn q4 q16 false q123 q152 (Mist.Rule.bridge_nn q4 q25 true q238 q259) :) :); have q262 := (Tropic.Step.prod_nz Mist.kit q5 d q16 (@Eq.refl ℝ q16) q252 q261 :);
       have q263 := (Tropic.Step.of_zero Mist.kit q17 true (Mist.Rule.log_mul _ _ _ rfl q262) :); have q264 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro Mist.kit q27 25 q17 47 rfl rfl) q263 :); have q269 := (fun
       (q265 : Tropic.Good Mist.kit true true q9) => have q266 := (Tropic.Step.prod_sign _ _ q24 q26 rfl _ false q265 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q267 := (@Iff.mpr (Tropic.Good Mist.kit true true q25)
       (Tropic.Good Mist.kit true true q26) (Mist.Rule.eq_sign _ _ true q239) q266 :); (Mist.Rule.bridge_pn q4 q16 false q123 q152 (Mist.Rule.bridge_nn q4 q25 true q238 q267) :) :); have q270 := (Tropic.Lin.ofGood _ _ true q18 true _ _
       (@Tropic.spot_intro _ q27 7 _ 47 rfl rfl) (Mist.Rule.bridge_lr q9 s false q71 q269) :); have q271 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 25))) q264 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 7))) q270 :); have q273 := (Tropic.Step.prod_nz Mist.kit t d q23 rfl q251 q261 :); have q274 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log t) (Real.log d))
       (Real.log q23)) false (Mist.Rule.log_mul _ _ _ rfl q273) :); have q279 := (fun (q275 : Tropic.Good Mist.kit true true q24) => have q276 := (Tropic.Step.prod_sign Mist.kit q9 q24 q26 (@Eq.refl ℝ q26) false true q72 q275 :);
       have q277 := (@Iff.mpr (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q26) (Mist.Rule.eq_sign _ _ true q239) q276 :); (Mist.Rule.bridge_pn q4 q16 false q123 q152
       (Mist.Rule.bridge_nn q4 q25 true q238 q277) :) :); have q280 := (Tropic.Lin.ofGood _ _ true q18 true _ _ (@Tropic.spot_intro _ q27 42 _ 47 rfl rfl) (Mist.Rule.bridge_lr q24 q23 false q247 q279) :);
       have q281 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 40)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q272 q274) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 42))) q280 :); have q286 := (fun
       (q282 : Tropic.Good Mist.kit false false q9) => have q283 := (Tropic.Step.prod_sign _ _ q24 q26 rfl _ false (Tropic.Step.of_zero Mist.kit q9 true q282) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q284 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q26) (Mist.Rule.eq_sign _ _ true q239) q283 :); (Mist.Rule.bridge_pn q4 q16 false q123 q152 (Mist.Rule.bridge_nn q4 q25 true q238 q284) :) :); have q291 := (fun
       (q287 : Tropic.Good Mist.kit false false q24) => have q288 := (Tropic.Step.prod_sign Mist.kit q9 q24 q26 (@Eq.refl ℝ q26) false true q72 (Tropic.Step.of_zero Mist.kit q24 true q287) :); have q289 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q26) (Mist.Rule.eq_sign _ _ true q239) q288 :); (Mist.Rule.bridge_pn q4 q16 false q123 q152 (Mist.Rule.bridge_nn q4 q25 true q238 q289) :) :);
       have q292 := (Tropic.Step.prod_nz Mist.kit q9 q24 q26 rfl q286 q291 :); have q293 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q24)) (Real.log q26)) false
       (Mist.Rule.log_mul _ _ _ rfl q292) :); have q294 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q27 47 _ 47 rfl rfl) q293 :); have q295 := (Mist.Rule.bridge_lr q4 q25 false q238
       (Mist.Rule.bridge_pn q4 q16 false q123 q152) :); have q296 := (Tropic.Lin.ofGood _ _ true q18 true _ _ q144 q295 :); have q297 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 44))) q296 (Tropic.Pack.spot
       (Nat.pow 47 47)) q294 :); have q298 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q255 _ q271) _ (Tropic.Lin.plus _ _ _ _ _ q281 _ q297) :); have q301 := (fun (q299 : Tropic.Good Mist.kit true true q16) =>
       Tropic.Step.prod_nz Mist.kit q5 d q16 (@Eq.refl ℝ q16) q252 q261 (Tropic.Step.sign_zero _ _ q152 q299) :);
       (Tropic.Lin.finish Mist.kit q27 true q18 true (Tropic.Pack.spot (Nat.pow 47 27)) (Tropic.spot_intro Mist.kit q27 27 q18 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 47 4)) (Tropic.Pack.spot (Nat.pow 47 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 24))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 25)) (Tropic.Pack.spot
          (Nat.pow 47 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 27)) (Tropic.Pack.spot (Nat.pow 47 26)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8)))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.spot (Nat.pow 47 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 39)))) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 40)) (Tropic.Pack.spot (Nat.pow 47 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 39))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 47 42)) (Tropic.Pack.spot (Nat.pow 47 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 43)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 47 44)) (Tropic.Pack.spot (Nat.pow 47 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.spot (Nat.pow 47 43)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 46))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 47)) (Tropic.Pack.spot (Nat.pow 47 48))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 47 46))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 45)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 48))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 40)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 47 42)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 44))) (Tropic.Pack.spot (Nat.pow 47 47))))) q298 0 (@Tropic.checked _ q27 _ 47 rfl rfl)
          (Mist.Rule.bridge_s q4 q16 false q123 q301) :)
     have q304 := @Iff.mpr _ (Tropic.Good Mist.kit true true q124) (Tropic.Op.leSub Mist.kit q4 q16) (Classical.byContradiction q303)
     have q307 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul ℂ Complex.instField (v w) a c)
     have q348 := fun (q1 : ¬(q2 ≤ s * t ∧ q3 ≤ s * t ∧ q4 ≤ s * t * d)) => have q306 := (fun (q51 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) => have q305 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
       (Tropic.Op.sub Mist.kit q2 q5)) (Tropic.Op.leSub Mist.kit q2 q5) q51 :); (q1 (And.intro q305 (And.intro q122 q304)) :) :); have q311 := (fun (q50 : Tropic.Good Mist.kit false false s) =>
       have q308 := (Mist.Rule.bridge_nn q9 s true q71 (Tropic.Step.of_zero Mist.kit s true q50) :); have q309 := (Tropic.Step.prod_sign Mist.kit q9 q10 q11 rfl true false q308 q76 :); have q310 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q11) q307 q309 :); (Mist.Rule.bridge_pn q2 q5 false q306 q78 q310 :) :); have q316 := (fun (q312 : Tropic.Good Mist.kit false false t) =>
       have q313 := (Mist.Rule.bridge_nn q10 t true q75 (Tropic.Step.of_zero Mist.kit t true q312) :); have q314 := (Tropic.Step.prod_sign Mist.kit q9 q10 q11 rfl false true q72 q313 :); have q315 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q11) q307 q314 :); (Mist.Rule.bridge_pn q2 q5 false q306 q78 q315 :) :); have q317 := (Tropic.Step.prod_nz Mist.kit s t q5 rfl q311 q316 :);
       have q318 := (Tropic.Step.of_zero Mist.kit q7 true (Mist.Rule.log_mul _ _ _ rfl q317) :); have q319 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro Mist.kit q27 3 q7 47 rfl rfl) q318 :);
       have q320 := (Tropic.Lin.plus _ _ _ _ _ q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))) q319 :); have q324 := (fun (q321 : Tropic.Good Mist.kit true true q9) => have q322 := (Tropic.Step.prod_sign Mist.kit q9 q10 q11
       (@Eq.refl ℝ q11) true false q321 q76 :); have q323 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q11) q307 q322 :); (Mist.Rule.bridge_pn q2 q5 false q306 q78 q323 :) :);
       have q325 := (Tropic.Lin.ofGood _ _ true q8 true _ _ (@Tropic.spot_intro _ q27 7 _ 47 rfl rfl) (Mist.Rule.bridge_lr q9 s false q71 q324) :); have q329 := (fun (q326 : Tropic.Good Mist.kit true true q10) =>
       have q327 := (Tropic.Step.prod_sign Mist.kit q9 q10 q11 (@Eq.refl ℝ q11) false true q72 q326 :); have q328 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q11) q307 q327 :);
       (Mist.Rule.bridge_pn q2 q5 false q306 q78 q328 :) :); have q330 := (Tropic.Lin.ofGood _ _ true q8 true _ _ (@Tropic.spot_intro _ q27 9 _ 47 rfl rfl) (Mist.Rule.bridge_lr q10 t false q75 q329) :); have q334 := (fun
       (q331 : Tropic.Good Mist.kit false false q9) => have q332 := (Tropic.Step.prod_sign Mist.kit q9 q10 q11 (@Eq.refl ℝ q11) true false (Tropic.Step.of_zero Mist.kit q9 true q331) q76 :); have q333 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q11) q307 q332 :); (Mist.Rule.bridge_pn q2 q5 false q306 q78 q333 :) :); have q338 := (fun (q335 : Tropic.Good Mist.kit false false q10) =>
       have q336 := (Tropic.Step.prod_sign Mist.kit q9 q10 q11 (@Eq.refl ℝ q11) false true q72 (Tropic.Step.of_zero Mist.kit q10 true q335) :); have q337 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
       (Tropic.Good Mist.kit true true q11) q307 q336 :); (Mist.Rule.bridge_pn q2 q5 false q306 q78 q337 :) :); have q339 := (Tropic.Step.prod_nz Mist.kit q9 q10 q11 rfl q334 q338 :); have q340 := (Tropic.Step.of_zero Mist.kit
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) false (Mist.Rule.log_mul _ _ _ rfl q339) :); have q341 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
       (@Tropic.spot_intro _ q27 12 _ 47 rfl rfl) q340 :); have q342 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9))) q330 (Tropic.Pack.spot (Nat.pow 47 12)) q341 :); have q343 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7))) q325 _ q342 :); have q346 := (fun (q344 : Tropic.Good Mist.kit true true q5) => Tropic.Step.prod_nz Mist.kit s t q5 rfl q311 q316 (Tropic.Step.sign_zero _ _ q78 q344) :);
       (Tropic.Lin.finish Mist.kit q27 true q8 true (Tropic.Pack.spot (Nat.pow 47 5)) (@Tropic.spot_intro _ _ 5 _ 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3))
          (Tropic.Pack.spot (Nat.pow 47 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.spot (Nat.pow 47 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10)))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 47 12)) (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 47 13)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 47 9))) (Tropic.Pack.spot (Nat.pow 47 12))))) (Tropic.Lin.plus _ _ _ _ _ q320 _ q343) 0 (@Tropic.checked _ q27 _ 47 rfl rfl) (Mist.Rule.bridge_s q2 q5 false q306 q346) :)
     exact Classical.byContradiction q348)
  have pow i n : P (x i ^ n) (y i ^ n) (r i ^ n) := by
    induction n with
    | zero => simpa using one
    | succ _ ih =>
      rw [pow_succ, pow_succ, pow_succ]
      exact mul ih ⟨hx i, hy i, h i⟩
  have prod (s : Finset ι) : P (∏ i ∈ s, x i ^ α i) (∏ i ∈ s, y i ^ α i)
      (∏ i ∈ s, r i ^ α i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using one
    | insert _ _ hi ih =>
      simp only [Finset.prod_insert hi]
      exact mul (pow _ _) ih
  exact (prod α.support).2.2

variable {F : MvPowerSeries ι ℂ} {B : ℝ} {a b : ℂ}

/-- A coefficient bound controls series values even on the boundary,
wherever the series sums. -/
lemma CoeffBound.ultra_value (hc : w.CoeffBound r F B)
    (hx : x ∈ w.cdisc r) (ha : w.Sums F x a) :
    w.v a ≤ B := by
  refine le_of_tendsto' (sums_iff.mp ha).limit.norm (fun s => ?_)
  simpa only [w.loss_ultra, one_mul] using
    w.v_sum s _ hc.nonneg (fun α _ => hc.term_le hx α)

/-- Lipschitz bound on the closed polydisc (wherever both sums exist). -/
lemma CoeffBound.ultra_lip (hc : w.CoeffBound r F B)
    (hx : x ∈ w.cdisc r) (hy : y ∈ w.cdisc r)
    (ha : w.Sums F x a) (hb : w.Sums F y b)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, w.v (x i - y i) ≤ r i * d) :
    w.v (a - b) ≤ B * d := by
  refine le_of_tendsto' ((sums_iff.mp ha).limit.sub (sums_iff.mp hb).limit).norm (fun s => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (w.v_sum s _ (mul_nonneg hc.nonneg hd) ?_).trans (by rw [w.loss_ultra, one_mul])
  intro α _
  rw [← mul_sub]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := DFunLike.coe (coeff α) F
   let q3 := DFunLike.coe (v w) (q2 * (monomialValue α x - monomialValue α y))
   let q5 : ℝ := Tropic.Op.mul Mist.kit B d
   let q6 : ℝ := Tropic.Op.sub Mist.kit q3 q5
   let q11 := monomialValue α r
   let q12 := DFunLike.coe (v w) q2
   let q13 : ℝ := Tropic.Op.mul Mist.kit q12 q11
   have q14 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 B)) (Tropic.Op.leSub Mist.kit q13 B) (hc α)
   let q18 := DFunLike.coe (v w) (monomialValue α x - monomialValue α y)
   let q19 : ℝ := Tropic.Op.mul Mist.kit q12 q18
   let q20 : ℝ := Tropic.Op.add Mist.kit (Real.log B) (Real.log d)
   let q21 := Real.log q5
   let q22 : ℝ := Tropic.Op.sub Mist.kit q20 q21
   let q23 := Real.log q3
   let q24 : ℝ := Tropic.Op.sub Mist.kit q23 q21
   let q25 := Real.log q12
   let q26 : ℝ := Tropic.Op.add Mist.kit q25 (Real.log q11)
   let q27 := Real.log q13
   let q28 : ℝ := Tropic.Op.sub Mist.kit q26 q27
   let q29 : ℝ := Tropic.Op.add Mist.kit (Real.log q11) (Real.log d)
   let q30 : ℝ := Tropic.Op.mul Mist.kit q11 d
   let q31 := Real.log q30
   let q32 : ℝ := Tropic.Op.sub Mist.kit q29 q31
   let q33 := Real.log q18
   let q34 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q25 q33) (Real.log q19)
   let q35 : (Tropic.Basis Mist.kit) := { base := 43, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log B) fun h => Real.log d) (Tropic.fork Mist.kit 2 (fun h => q20)
                                            (Tropic.fork Mist.kit 3 (fun h => q22) fun h => q21))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q24) fun h => q23) (Tropic.fork Mist.kit 7 (fun h => q25) (Tropic.fork Mist.kit 8
                                            (fun h => Real.log q11) fun h => q26)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q28) fun h => q27) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit q27 (Real.log B)) (Tropic.fork Mist.kit 13 (fun h => q29) fun h => q32))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h => q31) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit q33 q31)
     fun h => q33)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.add Mist.kit q25 q33) (Tropic.fork Mist.kit 19 (fun h => q34) fun h => Real.log q19)))) }
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 3 q22 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 4 q21 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 2 q20 43 rfl rfl) (Tropic.Op.subRow Mist.kit q20 q21)
   have q37 := Tropic.Lin.radd Mist.kit q35 q24 (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.spot_intro Mist.kit q35 5 q24 43 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.spot_intro Mist.kit q35 4 q21 43 rfl rfl) q23
     (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro Mist.kit q35 6 q23 43 rfl rfl) (Tropic.Op.subRow Mist.kit q23 q21)
   have q38 := Tropic.Lin.rzNeg Mist.kit q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) q37
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 43 rfl rfl) rfl)) _
     (Tropic.Lin.rzPlus _ _ _ q36 _ q38)
   have q40 := Tropic.spot_intro Mist.kit q35 8 (Real.log q11) 43 rfl rfl
   have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 7 q25 43 rfl rfl) _ _ q40 _ _ (Tropic.spot_intro Mist.kit q35 9 q26 43 rfl rfl) (@Eq.refl ℝ q26)
   have q42 := Tropic.Lin.rzNeg Mist.kit q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))) q41
   have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 10 q28 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 11 q27 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 9 q26 43 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q27)
   have q44 := Tropic.spot_intro Mist.kit q35 0 (Real.log B) 43 rfl rfl
   have q45 := Tropic.spot_intro Mist.kit q35 12 (Tropic.Op.sub Mist.kit q27 (Real.log B)) 43 rfl rfl
   have q46 := Tropic.Lin.radd _ _ _ _ q45 _ _ q44 _ _ (Tropic.spot_intro Mist.kit q35 11 q27 43 rfl rfl) (Tropic.Op.subRow Mist.kit q27 (Real.log B))
   have q47 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q46)
   have q48 := Tropic.spot_intro Mist.kit q35 1 (Real.log d) 43 rfl rfl
   have q49 := Tropic.Lin.radd _ _ _ _ q40 _ _ q48 _ _ (Tropic.spot_intro Mist.kit q35 13 q29 43 rfl rfl) rfl
   have q50 := Tropic.Lin.radd Mist.kit q35 q32 (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.spot_intro Mist.kit q35 14 q32 43 rfl rfl) q31 (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.spot_intro Mist.kit q35 15 q31 43 rfl rfl) q29
     (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.spot_intro Mist.kit q35 13 q29 43 rfl rfl) (Tropic.Op.subRow Mist.kit q29 q31)
   have q51 := Tropic.Lin.rzNeg Mist.kit q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))) q50
   have q52 := Tropic.spot_intro Mist.kit q35 16 (Tropic.Op.sub Mist.kit q33 q31) 43 rfl rfl
   have q53 := Tropic.Lin.radd _ _ _ _ q52 _ _ (Tropic.spot_intro Mist.kit q35 15 q31 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 17 q33 43 rfl rfl) (Tropic.Op.subRow Mist.kit q33 q31)
   have q54 := Tropic.Lin.rzPlus _ _ _ q49 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q53)
   have q55 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q35 q23 _ (Tropic.spot_intro Mist.kit q35 6 q23 43 rfl rfl) _ _ (@Tropic.spot_intro _ q35 20 _ 43 rfl rfl) (@Mist.Rule.eq_log q3 q19 (@Mist.Abs.mul _ _ _ q2 _)))
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q35 _ (@Tropic.Lin.radd _ q35 q34 _ (@Tropic.spot_intro _ q35 19 q34 43 rfl rfl) _ _ (@Tropic.spot_intro _ q35 20 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q35 18 _ 43 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q55
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q35 q25 _ (Tropic.spot_intro Mist.kit q35 7 q25 43 rfl rfl) q33 _ (Tropic.spot_intro Mist.kit q35 17 q33 43 rfl rfl) _ _ (@Tropic.spot_intro _ q35 18 _ 43 rfl rfl) rfl) _ q56
   have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q39 _ q47) _ (Tropic.Lin.rzPlus _ _ _ q54 _ q57)
   have q65 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q18 q30)) (Tropic.Op.leSub Mist.kit q18 q30) (@ultra_monomial_lip _ qi1 _ _ _ _ hx hy _ hd h α)
   have q115 := @Mist.Abs.mul ℂ Complex.instField (v w) q2 (monomialValue α x - monomialValue α y)
   have q122 := fun (q120 : ¬Tropic.Good Mist.kit true false q30) => Mist.Rule.bridge_np q18 q30 true q65 q120 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q132 := fun (q1 : ¬q3 ≤ B * d) => have q8 := (fun (q4 : Tropic.Good Mist.kit true true q6) => have q7 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q6) (Tropic.Op.leSub Mist.kit q3 q5) q4 :); (q1 q7 :) :); have q114 := (fun
     (q17 : ¬Tropic.Good Mist.kit true true q19) => have q62 := (fun (q60 : Tropic.Good Mist.kit false false q12) => have q61 := (Tropic.Step.prod_sign _ _ q18 q19 rfl _ false (Tropic.Step.of_zero Mist.kit q12 true q60) (@And.left _ _
     (@Mist.Abs.basic _ _ _ _)) :); (q17 q61 :) :); have q67 := (fun (q63 : Tropic.Good Mist.kit false false q11) => have q64 := (Tropic.Step.prod_sign Mist.kit q11 d q30 (@Eq.refl ℝ q30) true false
     (Tropic.Step.of_zero Mist.kit q11 true q63) hd :); have q66 := (Tropic.Step.prod_sign Mist.kit q12 q18 q19 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) (Mist.Rule.bridge_nn q18 q30 true q65 q64) :); (q17 q66 :) :);
     have q71 := (fun (q68 : ¬Tropic.Good Mist.kit true false q11) => have q69 := (Tropic.Step.prod_sign Mist.kit q11 d q30 rfl true false (Tropic.Step.sign_cover _ _ q68) hd :);
     have q70 := (Tropic.Step.prod_sign Mist.kit q12 q18 q19 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) (Mist.Rule.bridge_nn q18 q30 true q65 q69) :); (q17 q70 :) :); have q72 := (Tropic.Step.prod_sign _ q12 _ q13 rfl false _
     (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) (Classical.byContradiction q71) :); have q75 := (fun (q59 : Tropic.Good Mist.kit false false B) => have q73 := (Mist.Rule.bridge_nn q13 B true q14 (Tropic.Step.of_zero Mist.kit B true q59) :);
     (Tropic.Step.prod_nz Mist.kit q12 q11 q13 rfl q62 q67 (Tropic.Step.sign_zero _ _ q72 q73) :) :); have q79 := (fun (q76 : Tropic.Good Mist.kit false false d) => have q77 := (Tropic.Step.prod_sign _ _ _ q30 rfl _ _
     (Classical.byContradiction q71) (Tropic.Step.of_zero Mist.kit d true q76) :); have q78 := (Tropic.Step.prod_sign Mist.kit q12 q18 q19 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q2))
     (Mist.Rule.bridge_nn q18 q30 true q65 q77) :); (q17 q78 :) :); have q80 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit B d q5 rfl q75 q79) :); have q81 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _
     (Tropic.spot_intro Mist.kit q35 3 q22 43 rfl rfl) (Tropic.Step.of_zero Mist.kit q22 true q80) :); have q82 := (Tropic.Step.prod_nz Mist.kit q12 q11 q13 rfl q62 q67 :); have q83 := (Tropic.Step.of_zero Mist.kit q28 true
     (Mist.Rule.log_mul _ _ _ rfl q82) :); have q84 := (Tropic.Lin.ofGood Mist.kit q35 true q24 true q28 (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro Mist.kit q35 10 q28 43 rfl rfl) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) q84 :); have q86 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q58) _ q85 :); have q89 := (fun
     (q87 : Tropic.Good Mist.kit true true q13) => Tropic.Step.prod_nz Mist.kit q12 q11 q13 rfl q62 q67 (Tropic.Step.sign_zero _ _ q72 q87) :); have q90 := (Tropic.Lin.ofGood _ _ true q24 true _ _ q45
     (Mist.Rule.bridge_lr q13 B false q14 q89) :); have q91 := (Tropic.Step.prod_nz Mist.kit q11 d q30 rfl q67 q79 :); have q92 := (Tropic.Step.of_zero Mist.kit q32 false (Mist.Rule.log_mul _ _ _ rfl q91) :);
     have q93 := (Tropic.Lin.ofGood Mist.kit q35 true q24 false q32 (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.spot_intro Mist.kit q35 14 q32 43 rfl rfl) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 12))) q90 (Tropic.Pack.spot (Nat.pow 43 14)) q93 :); have q97 := (fun (q95 : Tropic.Good Mist.kit true true q18) => have q96 := (Tropic.Step.prod_sign _ q12 _ q19 rfl false _ (@And.left _ _
     (@Mist.Abs.basic _ _ _ q2)) q95 :); (q17 q96 :) :); have q98 := (Tropic.Lin.ofGood _ _ true q24 true _ _ q52 (Mist.Rule.bridge_lr q18 q30 false q65 q97) :); have q101 := (fun (q99 : Tropic.Good Mist.kit false false q18) =>
     have q100 := (Tropic.Step.prod_sign _ q12 _ q19 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) (Tropic.Step.of_zero Mist.kit q18 true q99) :); (q17 q100 :) :);
     have q102 := (Tropic.Step.prod_nz Mist.kit q12 q18 q19 rfl q62 q101 :); have q103 := (Tropic.Step.of_zero Mist.kit q34 false (Mist.Rule.log_mul _ _ _ rfl q102) :); have q104 := (Tropic.Lin.ofGood Mist.kit q35 true q24 false q34
     (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.spot_intro Mist.kit q35 19 q34 43 rfl rfl) q103 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))) q98 (Tropic.Pack.spot (Nat.pow 43 19)) q104 :);
     have q106 := (Tropic.Lin.plus _ _ _ _ _ q86 _ (Tropic.Lin.plus _ _ _ _ _ q94 _ q105) :); have q109 := (fun (q108 : ¬Tropic.Good Mist.kit true false B) => Mist.Rule.bridge_np q13 B true q14 q108 q72 :);
     have q110 := (Tropic.Step.prod_sign Mist.kit B d q5 (@Eq.refl ℝ q5) false false (Classical.byContradiction q109) hd :); have q112 := (fun (q107 : Tropic.Good Mist.kit true true q5) => Tropic.Step.prod_nz Mist.kit B d q5 rfl q75 q79
     (Tropic.Step.sign_zero _ _ q110 q107) :); (Tropic.Lin.finish Mist.kit q35 true q24 true (Tropic.Pack.spot (Nat.pow 43 5)) (@Tropic.spot_intro _ _ 5 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5))
     (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14))
     (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))) (Tropic.Pack.spot (Nat.pow 43 19))))) q106 0
     (@Tropic.checked _ q35 _ 43 rfl rfl) (Mist.Rule.bridge_s q3 q5 false q8 q112) :) :); have q116 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true q115)
     (Classical.byContradiction q114) :); have q117 := (fun (q15 : Tropic.Good Mist.kit true false B) => have q16 := (Tropic.Step.prod_sign Mist.kit B d q5 (@Eq.refl ℝ q5) false false q15 hd :);
     (Mist.Rule.bridge_pn q3 q5 false q8 q16 q116 :) :); have q119 := (fun (q10 : Tropic.Good Mist.kit false false q11) => have q118 := (Tropic.Step.prod_sign _ q12 _ q13 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ q2))
     (Tropic.Step.of_zero Mist.kit q11 false q10) :); (Mist.Rule.bridge_np q13 B true q14 q117 q118 :) :); have q125 := (fun (q123 : Tropic.Good Mist.kit true false q11) => have q124 := (Tropic.Step.prod_sign _ q12 _ q13 rfl false _
     (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) q123 :); (Mist.Rule.bridge_np q13 B true q14 q117 q124 :) :); have q126 := (Tropic.Step.prod_sign Mist.kit q11 d q30 rfl true false (Tropic.Step.sign_cover _ _ q125) hd :);
     have q127 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q122) q126 :); have q129 := (fun (q9 : ¬Tropic.Good Mist.kit false false d) => Tropic.Step.prod_nz Mist.kit q11 d q30 rfl q119 q9 q127 :);
     have q130 := (Tropic.Step.prod_right Mist.kit B d q5 rfl (Classical.byContradiction q129) :); (Mist.Rule.bridge_pn q3 q5 false q8 (Tropic.Step.of_zero Mist.kit q5 false q130) q116 :)
   exact Classical.byContradiction q132)

end OAI.NumberTheory.RankCircuits.EC.World
