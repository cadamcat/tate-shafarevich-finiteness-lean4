-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Trap.Prepared
public import OAI.NumberTheory.ShaAV.Seed.Small.API
public import OAI.NumberTheory.ShaAV.Polar.Bertini
import OAI.NumberTheory.ShaAV.Seed.Trap.Segre

/-!
# Producing prepared tuples

Start with the mixed family: sections obtained locally whose norm is controlled
and whose values give, pointwise, Segre coordinates. These give `Wide` (the first
factor records the difference from the local center). Choose coefficients
via `BertiniTheory` so that the combined tuple has `Robust`; hence by
`TaylorCover.perturb` it has the desired stability and separation.
Moreover comparison with probes follows by interpreting that same linear
combination as a multilinear test.

The output is `PreparedExists` as needed for trapping. The remaining input
is local analytic control of sections (`TestsExist`).
-/

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable (X : AV)

/-- Tests with quantitative control in a cover as in `TaylorCover`.
We ask for some radius r as small as desired, uniform in center, multiplier
and place. -/
@[expose] public def TestsExist : Prop :=
  ∀ (X : AV) [X.Standard] [X.Algebraic], ∀ ε : ℝ, 0 < ε →
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ≤ ε ∧
      ∀ (n : ℕ) (w : World) [Mist.Ultra w.v] (c : X), ∃ test,
        TaylorCover w.v (X.meter n 1 w) (X.sec n 1) (centered X w c) test r ∧
        ∀ f : Fin X.g → X → ℂ, (∀ j, f j ∈ X.sec n 1) →
          (Clear test f ↔ X.Transverse (n^2 * 1) (fun j => X.geo n 1 (f j)))

variable {X}

section Combo
variable {I : Type} [Fintype I] {V : Amb} {w : World} {n : ℕ}
  (g : I → X → ℂ) (a : I → ℂ)

private def mix := ∑ i, a i • g i

private lemma mix_mem (hg : ∀ i, g i ∈ X.sec n 1) : mix g a ∈ X.sec n 1 :=
  sum_mem fun i _ => Submodule.smul_mem _ _ (hg i)

private lemma mix_cov {act : AutC → X → X} {K : Amb} (hk : K ≤ V)
    (hg : ∀ i, Covariant act K (g i)) (ha : ∀ i, a i ∈ V) :
    Covariant act V (mix g a) := by
  intro σ hσ x
  simp [mix, Finset.sum_apply, hg _ σ (hσ.mono hk), hσ _ (ha _)]

private lemma mix_bound [MetricKit] [X.Standard] [X.Algebraic] [Mist.Ultra w.v]
    (hg : ∀ i x, X.fee n 1 w (g i) x ≤ 1) (ha : ∀ i, w.v (a i) ≤ 1) (x : X) :
    X.fee n 1 w (mix g a) x ≤ 1 := by
  have pos := X.meter_pos n 1 w x
  rw [AV.fee, mix, Finset.sum_apply, ← le_div_iff₀ pos]
  refine (w.v_sum _ _ (show 0 ≤ 1 / X.meter n 1 w x by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := AV.meter X n 1 w x
                                                        have q4 := Tropic.Op.divRow Mist.kit (Tropic.Step.one Mist.kit) q2
                                                        have q6 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
                                                        have q7 := Tropic.Step.inv_good Mist.kit q2 (Tropic.Op.inv Mist.kit q2) rfl true true
                                                        have q9 := fun (q5 : ¬Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit q2)) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q6 pos (Iff.mp q7
                                                          (Tropic.Step.sign_cover _ _ q5))
                                                        have q13 := fun (q1 : ¬0 ≤ 1 / q2) => have q11 := (fun (q3 : Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => have q10 := (Tropic.Step.prod_sign _ _ _ _ q4 _ _ q3
                                                          (Classical.byContradiction q9) :); (q1 q10 :) :); (Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q11) :)
                                                        exact Classical.byContradiction q13))
    (fun i _ => ?_)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 _ _ _ qi2
                                let q2 := World.loss w (Nat.cast (Finset.card (α := I) Finset.univ))
                                let q3 := AV.meter X n 1 w x
                                let q4 := Tropic.Step.one Mist.kit
                                let q5 := Tropic.Op.div Mist.kit q4 q3
                                let q6 := Real.log q5
                                let q7 := Tropic.Op.add Mist.kit (Real.log q2) q6
                                let q8 := Tropic.Op.mul Mist.kit q2 q5
                                let q9 := Real.log q8
                                let q10 := Tropic.Op.sub Mist.kit q7 q9
                                let q11 := Tropic.Op.sub Mist.kit q9 q6
                                let q12 : (Tropic.Basis Mist.kit) := { base := 15, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => q6) fun h => q7)) (Tropic.fork Mist.kit 4
                                  (Tropic.fork Mist.kit 3 (fun h => q10) fun h => q9) (Tropic.fork Mist.kit 5 (fun h => q11) fun h => Real.log q4)) }
                                have q13 := Tropic.spot_intro Mist.kit q12 0 (Real.log q2) 15 rfl rfl
                                have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 2 q7 15 rfl rfl) (@Eq.refl ℝ q7)
                                have q15 := Tropic.Lin.radd Mist.kit q12 q10 (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro Mist.kit q12 3 q10 15 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 15 4))
                                  (Tropic.spot_intro Mist.kit q12 4 q9 15 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro Mist.kit q12 2 q7 15 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
                                have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 5 q11 15 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 4 q9 15 rfl rfl)
                                  (Tropic.Op.subRow Mist.kit q9 q6)
                                have q18 := Tropic.spot_intro Mist.kit q12 6 (Real.log q4) 15 rfl rfl
                                have q19 := @World.loss_ultra _ qi2 (Nat.cast (Finset.card (α := I) Finset.univ))
                                have q20 := Tropic.Lin.req _ _ _ _ q13 _ _ q18 (Mist.Rule.eq_log _ q4 q19)
                                have q21 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
                                have q22 := Tropic.Step.of_zero Mist.kit (Real.log q4) false Real.log_one
                                have q25 := fun (q23 : Tropic.Good Mist.kit false false q2) => have q24 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true q19)
                                  (Tropic.Step.of_zero Mist.kit q2 true q23) :); (Tropic.Step.pos_one _ q24 :)
                                have q28 := fun (q26 : Tropic.Good Mist.kit false false q4) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q26)
                                let q30 := Tropic.Op.inv Mist.kit q3
                                have q35 := fun (q33 : ¬Tropic.Good Mist.kit true false q2) => have q34 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true q19)
                                  (Tropic.Step.sign_cover _ _ q33) :); (Tropic.Step.pos_one _ q34 :)
                                have q36 := @Iff.mp (Tropic.Good Mist.kit true false q2) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ q4 false q19) (Classical.byContradiction q35)
                                have q37 := Tropic.Step.inv_good Mist.kit q3 q30 rfl true false
                                have q41 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus _ q12 _ (@Tropic.Lin.rzPlus _ q12 _ q14 _ (@Tropic.Lin.rzNeg _ q12 _ q15)) _ (@Tropic.Lin.rzPlus _ q12 _ (@Tropic.Lin.rzNeg _ q12 _ q17) _
                                  (@Tropic.Lin.rzNeg _ q12 _ q20)))
                                have q42 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                                have q44 := Tropic.Step.inv_good Mist.kit q3 q30 rfl true true
                                have q67 := fun (q1 : ¬q2 * (1 / q3) ≤ 1 / q3) => have q32 := (fun (q31 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q8 q5) q31) :);
                                  have q54 := (fun (q40 : ¬Tropic.Good Mist.kit true true q5) => have q47 := (fun (q43 : Tropic.Good Mist.kit false false q30) => have q45 := (Tropic.Step.of_zero Mist.kit q3 true (@Iff.mp _ _
                                  (@Tropic.Step.inv_good _ q3 q30 rfl _ _) q43) :); have q46 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q4 q3) _ _ q36 (Iff.mpr q44 q45) :); (q40 q46 :) :);
                                  have q48 := (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow Mist.kit q4 q3) q28 q47 :); have q49 := (Tropic.Step.prod_nz Mist.kit q2 q5 q8 (@Eq.refl ℝ q8) q25 q48 :);
                                  have q50 := (Tropic.Step.of_zero Mist.kit q10 false (Mist.Rule.log_mul _ _ _ rfl q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro Mist.kit q12 3 q10 15 rfl rfl) q50 :);
                                  have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q18 q42) (Tropic.Pack.spot (Nat.pow 15 3)) q51 :);
                                  (Tropic.Lin.finish Mist.kit q12 true q11 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro Mist.kit q12 5 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q52) 0
                                  (@Tropic.checked _ q12 _ 15 rfl rfl) (Mist.Rule.bridge_s q8 q5 false q32 q40) :) :); have q55 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Classical.byContradiction q35) (Classical.byContradiction q54) :);
                                  have q56 := (fun (q29 : Tropic.Good Mist.kit false false q30) => have q38 := (Tropic.Step.of_zero Mist.kit q3 false (@Iff.mp _ _ (@Tropic.Step.inv_good _ q3 q30 rfl _ _) q29) :);
                                  have q39 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q4 q3) _ _ q36 (Iff.mpr q37 q38) :); (Mist.Rule.bridge_pn q8 q5 false q32 q39 q55 :) :); have q57 := (Tropic.Step.prod_nz _ _ _ _
                                  (Tropic.Op.divRow Mist.kit q4 q3) q28 q56 :); have q58 := (Tropic.Step.prod_nz Mist.kit q2 q5 q8 (@Eq.refl ℝ q8) q25 q57 :); have q59 := (Tropic.Step.of_zero Mist.kit q10 true
                                  (Mist.Rule.log_mul _ _ _ rfl q58) :); have q60 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro Mist.kit q12 3 q10 15 rfl rfl) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                  (Nat.pow 15 6)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q18 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _
                                  (Tropic.Lin.ofZero _ _ true q11 _ q21) _ q61 :); have q65 := (fun (q63 : Tropic.Good Mist.kit true false q8) => Tropic.Step.prod_nz Mist.kit q2 q5 q8 (@Eq.refl ℝ q8) q25 q57
                                  (Tropic.Step.sign_zero _ _ q63 q55) :); (Tropic.Lin.finish Mist.kit q12 true q11 false (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro _ _ 5 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) q62 0 (@Tropic.checked _ q12 _ 15 rfl rfl)
                                                                             (Mist.Rule.bridge_sr q8 q5 true q32 q65) :)
                                exact Classical.byContradiction q67))
  rw [Pi.smul_apply, smul_eq_mul]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (a i * g i x)
   let q3 := AV.meter X n 1 w x
   let q4 := Tropic.Op.inv Mist.kit q3
   let q5 := Tropic.Step.one Mist.kit
   let q6 := Tropic.Op.add Mist.kit (Real.log q5) (Real.log q4)
   let q7 := Tropic.Op.div Mist.kit q5 q3
   let q8 := Real.log q7
   let q9 := Tropic.Op.sub Mist.kit q6 q8
   let q10 := Real.log q2
   let q11 := Tropic.Op.sub Mist.kit q10 q8
   let q12 := DFunLike.coe (World.v w) (g i x)
   let q13 := Tropic.Op.add Mist.kit (Real.log q12) (Real.log q3)
   let q14 := Tropic.Op.mul Mist.kit q12 q3
   let q15 := Real.log q14
   let q16 := Tropic.Op.sub Mist.kit q13 q15
   let q17 := DFunLike.coe (World.v w) (a i)
   let q18 := Real.log q17
   let q19 := Tropic.Op.mul Mist.kit q17 q12
   let q20 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q18 (Real.log q12)) (Real.log q19)
   let q21 : (Tropic.Basis Mist.kit) := { base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                            Tropic.Step.zero Mist.kit) fun h => Real.log q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q6) fun h => q9) (Tropic.fork Mist.kit 6 (fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                            q11) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q12) fun h => q13) (Tropic.fork Mist.kit 11 (fun h => q16)
     (Tropic.fork Mist.kit 12 (fun h => q15) fun h => Tropic.Op.sub Mist.kit q15 (Real.log q5)))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit q18 (Real.log q5)) fun h => q18) (Tropic.fork Mist.kit 16
     (fun h => Tropic.Op.add Mist.kit q18 (Real.log q12)) (Tropic.fork Mist.kit 17 (fun h => q20) fun h => Real.log q19)))) }
   have q22 := Tropic.spot_intro Mist.kit q21 0 (Real.log q4) 41 rfl rfl
   have q23 := Tropic.spot_intro Mist.kit q21 1 (Real.log q3) 41 rfl rfl
   have q24 := Tropic.spot_intro Mist.kit q21 2 (Tropic.Step.zero Mist.kit) 41 rfl rfl
   have q25 := Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 (Mist.Rule.log_inv q3)
   have q26 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q21 _ _ (@Tropic.spot_intro _ q21 3 _ 41 rfl rfl) _ _ q22 q6 _ (@Tropic.spot_intro _ q21 4 q6 41 rfl rfl) rfl)
   have q27 := Tropic.Lin.radd Mist.kit q21 q9 (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.spot_intro Mist.kit q21 5 q9 41 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.spot_intro Mist.kit q21 6 q8 41 rfl rfl) q6 (Tropic.Pack.spot
     (Nat.pow 41 4)) (Tropic.spot_intro Mist.kit q21 4 q6 41 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
   have q28 := Tropic.Lin.radd Mist.kit q21 q11 (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.spot_intro Mist.kit q21 7 q11 41 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.spot_intro Mist.kit q21 6 q8 41 rfl rfl) q10 (Tropic.Pack.spot
     (Nat.pow 41 8)) (Tropic.spot_intro Mist.kit q21 8 q10 41 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q8)
   have q29 := Tropic.Lin.rzNeg Mist.kit q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8)))) q28
   have q30 := Tropic.spot_intro Mist.kit q21 9 (Real.log q12) 41 rfl rfl
   have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ q23 _ _ (Tropic.spot_intro Mist.kit q21 10 q13 41 rfl rfl) rfl
   have q32 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzNeg _ _ _ q31)
   have q33 := Tropic.Lin.rzPlus Mist.kit q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))) q27 (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))))) q32
   have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26) _ q33
   have q35 := Tropic.Lin.radd Mist.kit q21 q16 (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.spot_intro Mist.kit q21 11 q16 41 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.spot_intro Mist.kit q21 12 q15 41 rfl rfl) q13
     (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.spot_intro Mist.kit q21 10 q13 41 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q15)
   have q36 := Tropic.spot_intro Mist.kit q21 3 (Real.log q5) 41 rfl rfl
   have q37 := Tropic.spot_intro Mist.kit q21 13 (Tropic.Op.sub Mist.kit q15 (Real.log q5)) 41 rfl rfl
   have q38 := Tropic.Lin.radd _ _ _ _ q37 _ _ q36 _ _ (Tropic.spot_intro Mist.kit q21 12 q15 41 rfl rfl) (Tropic.Op.subRow Mist.kit q15 (Real.log q5))
   have q39 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q21 14 _ 41 rfl rfl) _ _ q36 _ _ (Tropic.spot_intro Mist.kit q21 15 q18 41 rfl rfl) (Tropic.Op.subRow Mist.kit q18 (Real.log q5))
   have q40 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q39)
   have q41 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q21 q10 _ (Tropic.spot_intro Mist.kit q21 8 q10 41 rfl rfl) _ _ (@Tropic.spot_intro _ q21 18 _ 41 rfl rfl) (@Mist.Rule.eq_log q2 q19 (@Mist.Abs.mul _ _ _ _ _)))
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q21 _ (@Tropic.Lin.radd _ q21 q20 _ (@Tropic.spot_intro _ q21 17 q20 41 rfl rfl) _ _ (@Tropic.spot_intro _ q21 18 _ 41 rfl rfl) _ _ (@Tropic.spot_intro _ q21 16 _ 41 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q41
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q21 q18 _ (Tropic.spot_intro Mist.kit q21 15 q18 41 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro _ q21 16 _ 41 rfl rfl) rfl) _ q42
   have q44 := Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q43)
   have q45 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q46 := Tropic.Lin.plus Mist.kit q21 true q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.spot
     (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.Pack.spot
     (Nat.pow 41 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18)))))))))
     (Tropic.Lin.ofZero _ _ true q11 _ q44) (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q24 q45)
   have q47 := Tropic.Step.of_zero Mist.kit (Real.log q5) true Real.log_one
   have q53 := @Iff.mp (q17 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q17 q5)) (Tropic.Op.leSub Mist.kit q17 q5) (ha i)
   have q55 := fun (q52 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q17 q5 true q53 q52 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q57 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q3
   have q58 := Tropic.Step.inv_good Mist.kit q3 q4 rfl true true
   have q60 := fun (q56 : ¬Tropic.Good Mist.kit true false q4) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q57 pos (Iff.mp q58 (Tropic.Step.sign_cover _ _ q56))
   have q61 := Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q5 q3) _ _ (Classical.byContradiction q55) (Classical.byContradiction q60)
   have q62 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (a i) (g i x)
   have q67 := Tropic.Step.inv_good Mist.kit q3 q4 rfl false false
   have q70 := fun (q66 : Tropic.Good Mist.kit false false q3) => have q68 := (Iff.mp q58 (Tropic.Step.of_zero _ _ true (Iff.mpr q67 q66)) :); (@Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q57 pos q68 :)
   have q71 := Tropic.Step.prod_sign _ q12 _ q14 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@Iff.mp _ _ (@Tropic.Step.inv_good _ q3 q4 rfl _ _) (Classical.byContradiction q60))
   have q72 := @Iff.mp (AV.fee X n 1 w (g i) x ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 q5)) (Tropic.Op.leSub Mist.kit q14 q5) (hg i x)
   have q78 := fun (q76 : Tropic.Good Mist.kit false false q4) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q57 pos (@Iff.mp _ _ q58 (@Tropic.Step.of_zero _ q4 _ q76))
   have q95 := Tropic.spot_intro Mist.kit q21 14 (Tropic.Op.sub Mist.kit q18 (Real.log q5)) 41 rfl rfl
   have q110 := fun (q1 : ¬q2 ≤ 1 / q3) => have q51 := (fun (q50 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q7)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q7) q50) :); have q65 := (fun
     (q49 : Tropic.Good Mist.kit false false q12) => have q63 := (Tropic.Step.prod_sign _ q17 _ q19 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q12 true q49) :); have q64 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true q62) q63 :); (Mist.Rule.bridge_pn q2 q7 false q51 q61 q64 :) :); have q75 := (fun (q48 : Tropic.Good Mist.kit false false q5) =>
     have q73 := (Mist.Rule.bridge_nn q14 q5 true q72 (Tropic.Step.of_zero _ _ true q48) :); (Tropic.Step.prod_nz Mist.kit q12 q3 q14 (@Eq.refl ℝ q14) q65 q70 (Tropic.Step.sign_zero _ _ q71 q73) :) :);
     have q79 := (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow Mist.kit q5 q3) q75 q78 :); have q80 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q5 q3) q79 :); have q81 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
     (Tropic.spot_intro Mist.kit q21 5 q9 41 rfl rfl) (Tropic.Step.of_zero Mist.kit q9 true q80) :); have q82 := (Tropic.Lin.plus Mist.kit q21 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))
     (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q36 q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) q81 :); have q83 := (Tropic.Step.prod_nz Mist.kit q12 q3 q14 rfl q65 q70 :); have q84 := (Tropic.Step.of_zero Mist.kit q16 true
     (Mist.Rule.log_mul _ _ _ rfl q83) :); have q85 := (Tropic.Lin.ofGood Mist.kit q21 true q11 true q16 (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.spot_intro Mist.kit q21 11 q16 41 rfl rfl) q84 :); have q88 := (fun
     (q86 : Tropic.Good Mist.kit true true q14) => Tropic.Step.prod_nz Mist.kit q12 q3 q14 (@Eq.refl ℝ q14) q65 q70 (Tropic.Step.sign_zero _ _ q71 q86) :); have q89 := (Tropic.Lin.ofGood _ _ true q11 true _ _ q37
     (Mist.Rule.bridge_lr q14 q5 false q72 q88) :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13))) q89 :); have q94 := (fun
     (q91 : Tropic.Good Mist.kit true true q17) => have q92 := (Tropic.Step.prod_sign _ _ q12 q19 rfl _ false q91 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q93 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
     (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true q62) q92 :); (Mist.Rule.bridge_pn q2 q7 false q51 q61 q93 :) :); have q96 := (Tropic.Lin.ofGood _ _ true q11 true _ _ q95 (Mist.Rule.bridge_lr q17 q5 false q53 q94) :);
     have q100 := (fun (q97 : Tropic.Good Mist.kit false false q17) => have q98 := (Tropic.Step.prod_sign _ _ q12 q19 rfl _ false (Tropic.Step.of_zero Mist.kit q17 true q97) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :);
     have q99 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true q62) q98 :); (Mist.Rule.bridge_pn q2 q7 false q51 q61 q99 :) :);
     have q101 := (Tropic.Step.prod_nz Mist.kit q17 q12 q19 rfl q100 q65 :); have q102 := (Tropic.Step.of_zero Mist.kit q20 false (Mist.Rule.log_mul _ _ _ rfl q101) :); have q103 := (Tropic.Lin.ofGood Mist.kit q21 true q11 false q20
     (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.spot_intro Mist.kit q21 17 q20 41 rfl rfl) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14))) q96 (Tropic.Pack.spot (Nat.pow 41 17)) q103 :);
     have q105 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q46 _ q82) _ (Tropic.Lin.plus _ _ _ _ _ q90 _ q104) :); have q108 := (fun (q106 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz _ _ _ _
     (Tropic.Op.divRow Mist.kit q5 q3) q75 q78 (Tropic.Step.sign_zero _ _ q61 q106) :); (Tropic.Lin.finish Mist.kit q21 true q11 true (Tropic.Pack.spot (Nat.pow 41 7)) (@Tropic.spot_intro _ _ 7 _ 41 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 41 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7))
                                                                                           (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))))))) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 41 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Pack.spot
                                                                                           (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14))
                                                                                           (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16)))) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 41 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 41 18))))))))) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 41 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 41 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14))) (Tropic.Pack.spot
                                                                                           (Nat.pow 41 17))))) q105 0 (@Tropic.checked _ q21 _ 41 rfl rfl) (Mist.Rule.bridge_s q2 q7 false q51 q108) :)
   exact Classical.byContradiction q110)

private lemma adjust [Mist.Ultra w.v] (i k : I) (u v : ℂ)
    (hu : w.v u < 1) (hv : w.v v < 1) :
    ∃ b, (∀ t, w.v (b t - a t) < 1) ∧ mix g a + u • g i + v • g k = mix g b := by
  classical
  refine ⟨fun t => a t + ((if i=t then u else 0) + (if k=t then v else 0)), ?_, ?_⟩
  · intro t
    rw [add_sub_cancel_left]
    split_ifs <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 _ _
                      let q2 := DFunLike.coe (World.v w) (u + v)
                      let q3 := Tropic.Step.one Mist.kit
                      let q4 := DFunLike.coe (World.v w) u
                      let q5 := Real.log q4
                      let q6 := Real.log q2
                      let q7 := Tropic.Op.sub Mist.kit (Real.log q3) q5
                      let q8 := DFunLike.coe (World.v w) v
                      let q9 := Real.log q8
                      let q10 := Tropic.Op.sub Mist.kit (Real.log q3) q9
                      let q11 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) q6) fun h => q6) (Tropic.fork Mist.kit 2
                                                               (fun h => Real.log q3) fun h => q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h => Tropic.Op.sub Mist.kit q6 q5) (Tropic.fork Mist.kit 6 (fun h => q10)
                        (Tropic.fork Mist.kit 7 (fun h => q9) fun h => Tropic.Op.sub Mist.kit q9 q6))) }
                      have q12 := Tropic.spot_intro Mist.kit q11 2 (Real.log q3) 13 rfl rfl
                      have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 4 q5 13 rfl rfl) _ _ q12 (Tropic.Op.subRow Mist.kit (Real.log q3) q5)
                      have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 5 _ 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 4 q5 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 1 q6 13 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q5)
                      have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                      have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 0 _ 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 1 q6 13 rfl rfl) _ _ q12 (Tropic.Op.subRow Mist.kit (Real.log q3) q6)
                      have q17 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q15)
                      have q23 := fun (q21 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q8)) => @Iff.mp (q8 < 1) _ (Tropic.Op.ltNot Mist.kit q8 q3) hv (@Iff.mpr _ _ (@Tropic.Op.leSub _ q3 q8) q21)
                      have q24 := Mist.Rule.bridge_pn q3 q8 false q23 (@And.left _ _ (@Mist.Abs.basic _ _ _ v))
                      have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 6 q10 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 7 q9 13 rfl rfl) _ _ q12 (Tropic.Op.subRow Mist.kit (Real.log q3) q9)
                      have q28 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 8 _ 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 7 q9 13 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q6)
                      have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ (Tropic.Lin.rzNeg _ _ _ q28)
                      have q30 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q29)
                      have q47 := fun (q45 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) => @Iff.mp (q4 < 1) _ (Tropic.Op.ltNot Mist.kit q4 q3) hu (@Iff.mpr _ _ (@Tropic.Op.leSub _ q3 q4) q45)
                      have q53 := fun (q1 : ¬q2 < 1) => have q19 := (fun (q18 : ¬Tropic.Op.le Mist.kit q3 q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q2 q3) q18) :); have q20 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                        (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.leSub Mist.kit q3 q2) (Classical.byContradiction q19) :); have q25 := (Tropic.Lin.ofGood _ _ true q7 true _ _ (@Tropic.spot_intro _ q11 0 _ 13 rfl rfl)
                        (Mist.Rule.bridge_lr q3 q2 false q20 q24) :); have q34 := (Tropic.Lin.ofGood _ _ true q10 true _ _ (@Tropic.spot_intro _ q11 0 _ 13 rfl rfl) (Mist.Rule.bridge_lr q3 q2 false q20 q24) :); have q38 := (fun
                        (q36 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn q3 q8 false q23 (@And.left _ _ (@Mist.Abs.basic _ _ _ v)) (Mist.Rule.bridge_nn q3 q2 true q20 q36) :); have q41 := (fun (q26 : ¬DFunLike.coe
                        (World.v w) (u + v) ≤ DFunLike.coe (World.v w) u) => have q31 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q8 q2)) (Tropic.Op.eqSub Mist.kit q8 q2) (@Tropic.Op.orElim _ _ (@And.left _ _
                        (@Mist.Ultra.add _ _ _ u v qi1)) q26) :); have q32 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q9 q6) false (Mist.Rule.bridge_eq _ _ q31) :); have q33 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                        (@Tropic.spot_intro _ q11 8 _ 13 rfl rfl) q32 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q34 (Tropic.Pack.spot (Nat.pow 13 8)) q33 :);
                        have q39 := (Mist.Rule.bridge_np q8 q2 false (Tropic.Step.of_zero _ _ false q31) q38 :); (Tropic.Lin.finish Mist.kit q11 true q10 true (Tropic.Pack.spot (Nat.pow 13 6))
                        (Tropic.spot_intro Mist.kit q11 6 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))) (Tropic.Pack.plus
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q35) 0 (@Tropic.checked _ q11 _ 13 rfl rfl) (Mist.Rule.bridge_s q3 q8 false q23 q39) :) :);
                        have q42 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) (Tropic.Op.leSub Mist.kit q2 q4) (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.ofGood _ _ true q7 true _ _
                        (@Tropic.spot_intro _ q11 5 _ 13 rfl rfl) (Mist.Rule.bridge_lr q2 q4 false q42 q38) :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q25 (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 13 5))) q43 :); have q51 := (fun (q48 : Tropic.Good Mist.kit true true q4) => have q49 := (Mist.Rule.bridge_nn q3 q2 true q20 (Mist.Rule.bridge_nn q2 q4 true q42 q48) :);
                        (Mist.Rule.bridge_pn q3 q8 false q23 (@And.left _ _ (@Mist.Abs.basic _ _ _ v)) q49 :) :);
                        (Tropic.Lin.finish Mist.kit q11 true q7 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                           (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 13 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q44) 0
                           (@Tropic.checked _ q11 _ 13 rfl rfl) (Mist.Rule.bridge_s q3 q4 false q47 q51) :)
                      exact Classical.byContradiction q53)
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 _ _
                      let q2 := DFunLike.coe (World.v w) (u + 0)
                      let q3 := Tropic.Step.one Mist.kit
                      let q4 := DFunLike.coe (World.v w) u
                      let q5 := Real.log q4
                      let q6 := Real.log q2
                      let q7 := Tropic.Op.sub Mist.kit (Real.log q3) q5
                      let q8 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) q6) (Tropic.fork Mist.kit 1 (fun h => q6) fun h => Real.log q3))
                                                              (Tropic.fork Mist.kit 3 (fun h => q7) (Tropic.fork Mist.kit 4 (fun h => q5) fun h => Tropic.Op.sub Mist.kit q6 q5)) }
                      have q9 := Tropic.spot_intro Mist.kit q8 2 (Real.log q3) 13 rfl rfl
                      have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q8 4 q5 13 rfl rfl) _ _ q9 (Tropic.Op.subRow Mist.kit (Real.log q3) q5)
                      have q11 := Tropic.spot_intro Mist.kit q8 5 (Tropic.Op.sub Mist.kit q6 q5) 13 rfl rfl
                      have q12 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro Mist.kit q8 4 q5 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q8 1 q6 13 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q5)
                      have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q12
                      have q14 := Tropic.spot_intro Mist.kit q8 0 (Tropic.Op.sub Mist.kit (Real.log q3) q6) 13 rfl rfl
                      have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro Mist.kit q8 1 q6 13 rfl rfl) _ _ q9 (Tropic.Op.subRow Mist.kit (Real.log q3) q6)
                      have q16 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q13)
                      let q21 := DFunLike.coe (World.v w) v
                      have q23 := fun (q20 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q21)) => @Iff.mp (q21 < 1) _ (Tropic.Op.ltNot Mist.kit q21 q3) hv (@Iff.mpr _ _ (@Tropic.Op.leSub _ q3 q21) q20)
                      have q24 := Mist.Rule.bridge_pn q3 q21 false q23 (@And.left _ _ (@Mist.Abs.basic _ _ _ v))
                      let q27 := DFunLike.coe (World.v w) 0
                      have q32 := Mist.Rule.eq_sign _ (Tropic.Step.zero Mist.kit) true (@Mist.Abs.zero ℂ Complex.instField (World.v w))
                      have q33 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                      have q34 := @Iff.mpr (Tropic.Good Mist.kit true true q27) (Tropic.Good Mist.kit true true (Tropic.Step.zero Mist.kit)) q32 q33
                      have q42 := fun (q40 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) => @Iff.mp (q4 < 1) _ (Tropic.Op.ltNot Mist.kit q4 q3) hu (@Iff.mpr _ _ (@Tropic.Op.leSub _ q3 q4) q40)
                      have q48 := fun (q1 : ¬q2 < 1) => have q18 := (fun (q17 : ¬Tropic.Op.le Mist.kit q3 q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q2 q3) q17) :); have q19 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                        (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.leSub Mist.kit q3 q2) (Classical.byContradiction q18) :); have q25 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q14 (Mist.Rule.bridge_lr q3 q2 false q19 q24) :);
                        have q31 := (fun (q29 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn q3 q21 false q23 (@And.left _ _ (@Mist.Abs.basic _ _ _ v)) (Mist.Rule.bridge_nn q3 q2 true q19 q29) :); have q36 := (fun
                        (q26 : ¬DFunLike.coe (World.v w) (u + 0) ≤ DFunLike.coe (World.v w) u) => have q28 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q27 q2)) (Tropic.Op.eqSub Mist.kit q27 q2)
                        (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ _ u _ qi1)) q26) :); (Mist.Rule.bridge_np q27 q2 false (Tropic.Step.of_zero _ _ false q28) q31 q34 :) :); have q37 := (@Iff.mp _
                        (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) (Tropic.Op.leSub Mist.kit q2 q4) (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q11
                        (Mist.Rule.bridge_lr q2 q4 false q37 q31) :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q38 :);
                        have q46 := (fun (q43 : Tropic.Good Mist.kit true true q4) => have q44 := (Mist.Rule.bridge_nn q3 q2 true q19 (Mist.Rule.bridge_nn q2 q4 true q37 q43) :); (Mist.Rule.bridge_pn q3 q21 false q23 (@And.left _ _
                        (@Mist.Abs.basic _ _ _ v)) q44 :) :); (Tropic.Lin.finish Mist.kit q8 true q7 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 13 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))
                                                                 (Tropic.Lin.plus _ _ _ _ _ q16 _ q39) 0 (@Tropic.checked _ q8 _ 13 rfl rfl) (Mist.Rule.bridge_s q3 q4 false q42 q46) :)
                      exact Classical.byContradiction q48)
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 _ _
                      let q2 := DFunLike.coe (World.v w) (0 + v)
                      let q3 := Tropic.Step.one Mist.kit
                      let q4 := DFunLike.coe (World.v w) v
                      let q5 := Real.log q4
                      let q6 := Real.log q2
                      let q7 := Tropic.Op.sub Mist.kit (Real.log q3) q5
                      let q8 := Tropic.Op.sub Mist.kit q5 q6
                      let q9 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) q6) (Tropic.fork Mist.kit 1 (fun h => q6) fun h => Real.log q3))
                                                              (Tropic.fork Mist.kit 3 (fun h => q7) (Tropic.fork Mist.kit 4 (fun h => q5) fun h => q8)) }
                      have q10 := Tropic.spot_intro Mist.kit q9 2 (Real.log q3) 13 rfl rfl
                      have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q9 4 q5 13 rfl rfl) _ _ q10 (Tropic.Op.subRow Mist.kit (Real.log q3) q5)
                      have q12 := Tropic.Lin.radd Mist.kit q9 q8 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro Mist.kit q9 5 q8 13 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro Mist.kit q9 1 q6 13 rfl rfl) q5
                        (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro Mist.kit q9 4 q5 13 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q6)
                      have q13 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q12
                      have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q13
                      have q15 := Tropic.spot_intro Mist.kit q9 0 (Tropic.Op.sub Mist.kit (Real.log q3) q6) 13 rfl rfl
                      have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro Mist.kit q9 1 q6 13 rfl rfl) _ _ q10 (Tropic.Op.subRow Mist.kit (Real.log q3) q6)
                      have q17 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q14)
                      have q23 := fun (q21 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) => @Iff.mp (q4 < 1) _ (Tropic.Op.ltNot Mist.kit q4 q3) hv (@Iff.mpr _ _ (@Tropic.Op.leSub _ q3 q4) q21)
                      have q24 := Mist.Rule.bridge_pn q3 q4 false q23 (@And.left _ _ (@Mist.Abs.basic _ _ _ v))
                      let q27 := DFunLike.coe (World.v w) 0
                      have q29 := Mist.Rule.eq_sign _ (Tropic.Step.zero Mist.kit) true (@Mist.Abs.zero ℂ Complex.instField (World.v w))
                      have q30 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                      have q31 := @Iff.mpr (Tropic.Good Mist.kit true true q27) (Tropic.Good Mist.kit true true (Tropic.Step.zero Mist.kit)) q29 q30
                      have q45 := fun (q1 : ¬q2 < 1) => have q19 := (fun (q18 : ¬Tropic.Op.le Mist.kit q3 q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q2 q3) q18) :); have q20 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                        (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.leSub Mist.kit q3 q2) (Classical.byContradiction q19) :); have q25 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q15 (Mist.Rule.bridge_lr q3 q2 false q20 q24) :);
                        have q34 := (fun (q26 : DFunLike.coe (World.v w) (0 + v) ≤ q27) => have q28 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q27)) (Tropic.Op.leSub Mist.kit q2 q27) q26 :);
                        have q32 := (Mist.Rule.bridge_nn q3 q2 true q20 (Mist.Rule.bridge_nn q2 q27 true q28 q31) :); (Mist.Rule.bridge_pn q3 q4 false q23 (@And.left _ _ (@Mist.Abs.basic _ _ _ v)) q32 :) :);
                        have q35 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ _ _ v qi1)) q34 :); have q36 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 q2))
                        (Tropic.Op.eqSub Mist.kit q4 q2) q35 :); have q37 := (Tropic.Step.of_zero Mist.kit q8 false (Mist.Rule.bridge_eq _ _ q36) :); have q38 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
                        (Tropic.spot_intro Mist.kit q9 5 q8 13 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q25 (Tropic.Pack.spot (Nat.pow 13 5)) q38 :); have q42 := (fun
                        (q40 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn q3 q4 false q23 (@And.left _ _ (@Mist.Abs.basic _ _ _ v)) (Mist.Rule.bridge_nn q3 q2 true q20 q40) :); have q43 := (Mist.Rule.bridge_np q4 q2 false
                        (Tropic.Step.of_zero _ _ false q36) q42 :); (Tropic.Lin.finish Mist.kit q9 true q7 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 5))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ q17 _ q39) 0 (@Tropic.checked _ q9 _ 13 rfl rfl) (Mist.Rule.bridge_s q3 q4 false q23 q43) :)
                      exact Classical.byContradiction q45)
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 _ _
                      let q2 := DFunLike.coe (World.v w) (0 + 0)
                      let q3 := DFunLike.coe (World.v w) 0
                      let q6 := Tropic.Step.one Mist.kit
                      let q7 := DFunLike.coe (World.v w) v
                      have q9 := fun (q5 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q7)) => @Iff.mp (q7 < 1) _ (Tropic.Op.ltNot Mist.kit q7 q6) hv (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q7) q5)
                      have q14 := Mist.Rule.eq_sign _ (Tropic.Step.zero Mist.kit) true (@Mist.Abs.zero ℂ Complex.instField (World.v w))
                      have q15 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                      have q16 := @Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true (Tropic.Step.zero Mist.kit)) q14 q15
                      have q26 := fun (q1 : ¬q2 < 1) => have q11 := (fun (q10 : ¬Tropic.Op.le Mist.kit q6 q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q2 q6) q10) :); have q12 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                        (Tropic.Op.sub Mist.kit q6 q2)) (Tropic.Op.leSub Mist.kit q6 q2) (Classical.byContradiction q11) :); have q19 := (fun (q4 : DFunLike.coe (World.v w) (0 + 0) ≤ q3) => have q13 := (@Iff.mp _
                        (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) (Tropic.Op.leSub Mist.kit q2 q3) q4 :); have q17 := (Mist.Rule.bridge_nn q6 q2 true q12 (Mist.Rule.bridge_nn q2 q3 true q13 q16) :);
                        (Mist.Rule.bridge_pn q6 q7 false q9 (@And.left _ _ (@Mist.Abs.basic _ _ _ v)) q17 :) :); have q20 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ _ _ _ qi1)) q19 :); have q21 := (@Iff.mp _
                        (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.eqSub Mist.kit q3 q2) q20 :); have q24 := (fun (q22 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn q6 q7 false q9
                        (@And.left _ _ (@Mist.Abs.basic _ _ _ v)) (Mist.Rule.bridge_nn q6 q2 true q12 q22) :); (Mist.Rule.bridge_np q3 q2 false (Tropic.Step.of_zero _ _ false q21) q24 q16 :)
                      exact Classical.byContradiction q26))
  · simp [mix, add_smul, Finset.sum_add_distrib, ite_smul, add_assoc]

end Combo

private lemma bertini [BertiniTheory] (X : AV) [X.Standard] :
    ∃ D : ℕ, ∀ {n : ℕ}, 2 ≤ n →
      ∀ {V : Amb} {p : Nat.Primes}, ResidueWide V p (n^D) → ∀ e : Pad p,
      ∀ {I : Type} [Fintype I] (g : I → X → ℂ),
        (∀ i, g i ∈ X.sec n 1) → (∀ x, ∃ i, g i x ≠ 0) →
      ∀ test, (∀ f : Fin X.g → X → ℂ, (∀ j, f j ∈ X.sec n 1) →
        (Clear test f ↔ X.Transverse (n^2 * 1) (fun j => X.geo n 1 (f j)))) →
      ∃ a : Fin X.g → I → ℂ,
        (∀ j i, a j i ∈ V) ∧ (∀ j i, (World.fin e).v (a j i) ≤ 1) ∧
        Robust (World.fin e).v test g (fun j => mix g (a j)) := by
  classical
  obtain ⟨C, choose⟩ := BertiniTheory.bertini X
  refine ⟨3*C+1, ?_⟩
  intro n hn V p res e I _ g mem free test clear
  let w := World.fin e
  obtain ⟨t, ht, sep⟩ := res e
  let s := Finset.univ.image t
  have good : ∀ x ∈ s, x ∈ V ∧ w.v x ≤ 1 := by
    simp only [s, Finset.mem_image]
    rintro _ ⟨i, -, rfl⟩
    exact ht i
  have apart : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ w.v (x-y) := by
    simp only [s, Finset.mem_image]
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ h
    exact (sep i j (ne_of_apply_ne _ h)).ge
  have many : (n^2 * 1 + 2)^C < s.card := by
    have inj : Function.Injective t := by
      intro i j eq
      by_contra ne
      simpa [eq] using sep i j ne
    simp only [s, Finset.card_image_of_injective _ inj, Finset.card_univ,
      Fintype.card_fin, mul_one]
    calc
      _ ≤ (n^3)^C := Nat.pow_le_pow_left (by nlinarith) _
      _ < _ := by rw [← pow_mul]; exact pow_lt_pow_right₀ (by omega) (by omega)
  have nz x : ∃ i, X.geo n 1 (g i) x ≠ 0 :=
    (free x).imp fun i h => mul_ne_zero (pow_ne_zero _ (X.normer_ne_zero n x)) h
  obtain ⟨a, ha, trans⟩ := choose (fun _ => 0) (fun i => X.geo n 1 (g i))
    (fun _ => Submodule.zero_mem _) (fun i => X.mem_sec.mp (mem i)) nz
    w.v Mist.Ultra.na s (fun x hx => (good x hx).2) apart many
  refine ⟨a, fun j i => (good _ (ha j i)).1, fun j i => (good _ (ha j i)).2,
    fun i k u v hu hv => ?_⟩
  choose b near eq using fun j => adjust g (a j) i k _ _ (hu j) (hv j)
  rw [funext eq]
  refine (clear _ (fun j => mix_mem g (b j) mem)).mpr ?_
  simpa only [mix, ← AV.geoLM_apply, map_sum, map_smul, zero_add] using trans b near

variable [MetricKit]

private lemma mixed [X.Standard] [X.Algebraic] (n : ℕ) (w : World) [Mist.Ultra w.v] (c : X)
    {K : Amb} {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (hr' : r < 1) (hsmall : r ≤ (B⁻¹)^2)
    {I : Type} [Fintype I] [DecidableEq I] (m : I → ℕ) (b : I → X) (hb : ∀ i, X.Rat K (b i))
    (t : I) (hm : m t = 1) (hbt : b t = 0)
    (g : (I → X.ι) → X → ℂ) (mem : ∀ i, g i ∈ X.sec n 1)
    (seg : ∀ x, Segre X (fun j => m j • (c-x) + b j) (fun i => g i x))
    (upper : ∀ i x, X.fee n 1 w (g i) x ≤ 1) (lower : ∀ x, ∃ i, B⁻¹ ≤ X.fee n 1 w (g i) x) :
    (∀ x, ∃ i, g i x ≠ 0) ∧
    Wide w.v (X.meter n 1 w) (X.sec n 1) (centered X w c) r g ∧
    ∀ a, (∀ i, a i ∈ K) → (∀ i, w.v (a i) ≤ 1) →
      Comparable X n w c K (r^8) (mix g a) := by
  have pos := X.meter_pos n 1 w
  let row x i := g i x
  have lo x : B⁻¹ ≤ w.sup (row x) * X.meter n 1 w x := by
    obtain ⟨i, hi⟩ := lower x
    exact hi.trans (mul_le_mul_of_nonneg_right (w.le_sup (row x) i) (pos x).le)
  have hi x : w.sup (row x) * X.meter n 1 w x ≤ 1 :=
    (le_div_iff₀ (pos x)).mp (w.sup_le (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := AV.meter X n 1 w x
                                            have q4 := Tropic.Op.divRow Mist.kit (Tropic.Step.one Mist.kit) q2
                                            have q6 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
                                            have q7 := Tropic.Step.inv_good Mist.kit q2 (Tropic.Op.inv Mist.kit q2) rfl true true
                                            have q9 := fun (q5 : ¬Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit q2)) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q6 (pos x) (Iff.mp q7 (Tropic.Step.sign_cover _ _ q5))
                                            have q13 := fun (q1 : ¬0 ≤ 1 / q2) => have q11 := (fun (q3 : Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => have q10 := (Tropic.Step.prod_sign _ _ _ _ q4 _ _ q3
                                              (Classical.byContradiction q9) :); (q1 q10 :) :); (Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q11) :)
                                            exact Classical.byContradiction q13)) fun i =>
      (le_div_iff₀ (pos x)).mpr (upper i x))
  refine ⟨?_, ⟨mem, upper, ?_⟩, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := lower x
    exact ⟨i, by (set_option backward.isDefEq.respectTransparency false in
                  have q3 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) B
                  have q4 := Tropic.Step.inv_good Mist.kit B (Tropic.Op.inv Mist.kit B) rfl true true
                  have q5 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (g i x)
                  let q8 := Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) (g i x)) (AV.meter X n 1 w x)
                  have q9 := Tropic.Op.leSub Mist.kit (Tropic.Op.inv Mist.kit B) q8
                  have q10 := @Iff.mp (B⁻¹ ≤ AV.fee X n 1 w (g i) x) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Op.inv Mist.kit B) q8)) q9 hi
                  have q14 := fun (q7 : ¬Tropic.Good Mist.kit true false (AV.meter X n 1 w x)) => have q11 := (Tropic.Step.prod_sign Mist.kit (DFunLike.coe (World.v w) (g i x)) (AV.meter X n 1 w x) q8 rfl false true (@And.left _ _ q5)
                    (Tropic.Step.sign_cover _ _ q7) :); have q12 := (Mist.Rule.bridge_nn (Tropic.Op.inv Mist.kit B) q8 true q10 q11 :); (@Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q3 hB (Iff.mp q4 q12) :)
                  have q18 := fun (q2 : g i x = 0) => have q6 := (Tropic.Step.of_zero Mist.kit (DFunLike.coe (World.v w) (g i x)) true (Iff.mpr (And.right q5) q2) :); have q15 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q6
                    (Classical.byContradiction q14) :); have q16 := (Mist.Rule.bridge_nn (Tropic.Op.inv Mist.kit B) q8 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) hi) q15 :);
                    (@Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q3 hB (Iff.mp q4 q16) :)
                  have q19 := fun (q1 : ¬g i x ≠ 0) => q1 (Iff.mpr (Iff.refl (¬g i x = 0)) q18)
                  exact Classical.byContradiction q19)⟩
  · intro x y hxy _
    obtain ⟨i,j,h⟩ := Segre.wedge w (seg x) (seg y) t
    rw [hm, hbt, add_zero, add_zero, one_smul, one_smul] at h
    exact ⟨i,j, by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _ _
       let q2 := DFunLike.coe (World.v w) (g i x * g j y - g j x * g i y)
       let q3 := AV.meter X n 1 w x
       let q4 := AV.meter X n 1 w y
       let q5 := PV.chord X.toPV w (c - x) (c - y)
       let q6 := Real.log q5
       let q7 := Tropic.Op.add Mist.kit (Real.log r) q6
       let q8 := Tropic.Op.mul Mist.kit r q5
       let q9 := Real.log q8
       let q10 := Tropic.Op.sub Mist.kit q7 q9
       let q11 := Real.log q2
       let q12 := Real.log q3
       let q13 := Tropic.Op.add Mist.kit q11 q12
       let q14 := Tropic.Op.mul Mist.kit q2 q3
       let q15 := Real.log q14
       let q16 := Tropic.Op.sub Mist.kit q13 q15
       let q17 := Real.log q4
       let q18 := Tropic.Op.add Mist.kit q15 q17
       let q19 := Tropic.Op.mul Mist.kit q14 q4
       let q20 := Real.log q19
       let q21 := Tropic.Op.sub Mist.kit q18 q20
       let q22 := Tropic.Op.sub Mist.kit q9 q20
       let q23 := Tropic.Op.inv Mist.kit B
       let q24 := Tropic.Op.pow Mist.kit q23 2
       let q25 := Real.log q24
       let q26 := Real.log q23
       let q27 := World.sup w fun i => g i x
       let q28 := Real.log q27
       let q29 := Tropic.Op.add Mist.kit q6 q28
       let q30 := Tropic.Op.mul Mist.kit q5 q27
       let q31 := Real.log q30
       let q32 := Tropic.Op.sub Mist.kit q29 q31
       let q33 := World.sup w fun i => g i y
       let q34 := Real.log q33
       let q35 := Tropic.Op.add Mist.kit q31 q34
       let q36 := Tropic.Op.mul Mist.kit q30 q33
       let q37 := Real.log q36
       let q38 := Tropic.Op.sub Mist.kit q35 q37
       let q39 := Tropic.Op.add Mist.kit q28 q12
       let q40 := Tropic.Op.mul Mist.kit q27 q3
       let q41 := Real.log q40
       let q42 := Tropic.Op.sub Mist.kit q39 q41
       let q43 := Tropic.Op.add Mist.kit q34 q17
       let q44 := Tropic.Op.mul Mist.kit q33 q4
       let q45 := Real.log q44
       let q46 := Tropic.Op.sub Mist.kit q43 q45
       let q47 : (Tropic.Basis Mist.kit) := { base := 73, env := Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log r) fun h => q6)
                                                (Tropic.fork Mist.kit 2 (fun h => q7) fun h => q10)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q9) fun h => q11) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13)))
                                                (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q16) fun h => q15) (Tropic.fork Mist.kit 10 (fun h => q17) fun h => q18)) (Tropic.fork Mist.kit 13
                                                (Tropic.fork Mist.kit 12 (fun h => q21) fun h => q20) (Tropic.fork Mist.kit 14 (fun h => q22) (Tropic.fork Mist.kit 15 (fun h => q25) fun h => q26))))) (Tropic.fork Mist.kit 25
         (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log r) q25) fun h => q28) (Tropic.fork Mist.kit 19 (fun h => q29) fun h => q32)) (Tropic.fork Mist.kit 22
         (Tropic.fork Mist.kit 21 (fun h => q31) fun h => q34) (Tropic.fork Mist.kit 23 (fun h => q35) (Tropic.fork Mist.kit 24 (fun h => q38) fun h => q37)))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 26
         (fun h => Tropic.Op.sub Mist.kit q37 q11) fun h => q39) (Tropic.fork Mist.kit 28 (fun h => q42) fun h => q41)) (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.sub Mist.kit q26 q41) fun h => q43)
         (Tropic.fork Mist.kit 32 (fun h => q46) (Tropic.fork Mist.kit 33 (fun h => q45) fun h => Tropic.Op.sub Mist.kit q26 q45))))) }
       have q48 := Tropic.spot_intro Mist.kit q47 0 (Real.log r) 73 rfl rfl
       have q49 := Tropic.Lin.radd _ _ _ _ q48 _ _ (Tropic.spot_intro Mist.kit q47 1 q6 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 2 q7 73 rfl rfl) (@Eq.refl ℝ q7)
       have q50 := Tropic.Lin.radd Mist.kit q47 q10 (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.spot_intro Mist.kit q47 3 q10 73 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 73 4)) (Tropic.spot_intro Mist.kit q47 4 q9 73 rfl rfl) q7
         (Tropic.Pack.spot (Nat.pow 73 2)) (Tropic.spot_intro Mist.kit q47 2 q7 73 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
       have q51 := Tropic.Lin.rzNeg Mist.kit q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.spot (Nat.pow 73 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 2)))) q50
       have q52 := Tropic.Lin.radd Mist.kit q47 q16 (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.spot_intro Mist.kit q47 8 q16 73 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.spot_intro Mist.kit q47 9 q15 73 rfl rfl) q13
         (Tropic.Pack.spot (Nat.pow 73 7)) (Tropic.spot_intro Mist.kit q47 7 q13 73 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q15)
       have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 9 q15 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 10 q17 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 11 q18 73 rfl rfl) rfl
       have q54 := Tropic.Lin.rzNeg Mist.kit q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.Pack.spot (Nat.pow 73 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 11)))) q53
       have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q47 _ (@Tropic.Lin.radd _ q47 q11 _ (@Tropic.spot_intro _ q47 5 q11 73 rfl rfl) q12 _ (@Tropic.spot_intro _ q47 6 q12 73 rfl rfl) q13 _
         (@Tropic.spot_intro _ q47 7 q13 73 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q52 _ q54)
       have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q49 _ q51) _ q55
       have q57 := Tropic.Lin.radd Mist.kit q47 q21 (Tropic.Pack.spot (Nat.pow 73 12)) (Tropic.spot_intro Mist.kit q47 12 q21 73 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 73 13)) (Tropic.spot_intro Mist.kit q47 13 q20 73 rfl rfl) q18
         (Tropic.Pack.spot (Nat.pow 73 11)) (Tropic.spot_intro Mist.kit q47 11 q18 73 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q20)
       have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 14 q22 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 13 q20 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 4 q9 73 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q20)
       have q59 := Tropic.Lin.rzNeg Mist.kit q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 14)) (Tropic.Pack.spot (Nat.pow 73 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4)))) q58
       have q60 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q47 17 _ 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 15 q25 73 rfl rfl) _ _ q48 (Tropic.Op.subRow Mist.kit (Real.log r) q25)
       have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 1 q6 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 18 q28 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 19 q29 73 rfl rfl) rfl
       have q62 := Tropic.Lin.rzPlus _ _ _ q60 _ (Tropic.Lin.rzNeg _ _ _ q61)
       have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q47 _ (@Tropic.Lin.rscale _ q47 q25 _ (@Tropic.spot_intro _ q47 15 q25 73 rfl rfl) q26 _ (@Tropic.spot_intro _ q47 16 q26 73 rfl rfl) 1 2 (@Mist.Rule.log_pow q23 2))) _ q62
       have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q57 _ q59) _ q63
       have q65 := Tropic.Lin.radd Mist.kit q47 q32 (Tropic.Pack.spot (Nat.pow 73 20)) (Tropic.spot_intro Mist.kit q47 20 q32 73 rfl rfl) q31 (Tropic.Pack.spot (Nat.pow 73 21)) (Tropic.spot_intro Mist.kit q47 21 q31 73 rfl rfl) q29
         (Tropic.Pack.spot (Nat.pow 73 19)) (Tropic.spot_intro Mist.kit q47 19 q29 73 rfl rfl) (Tropic.Op.subRow Mist.kit q29 q31)
       have q66 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 21 q31 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 22 q34 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 23 q35 73 rfl rfl) rfl
       have q67 := Tropic.Lin.rzPlus _ _ _ q65 _ (Tropic.Lin.rzNeg _ _ _ q66)
       have q68 := Tropic.Lin.radd Mist.kit q47 q38 (Tropic.Pack.spot (Nat.pow 73 24)) (Tropic.spot_intro Mist.kit q47 24 q38 73 rfl rfl) q37 (Tropic.Pack.spot (Nat.pow 73 25)) (Tropic.spot_intro Mist.kit q47 25 q37 73 rfl rfl) q35
         (Tropic.Pack.spot (Nat.pow 73 23)) (Tropic.spot_intro Mist.kit q47 23 q35 73 rfl rfl) (Tropic.Op.subRow Mist.kit q35 q37)
       have q69 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 18 q28 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 6 q12 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 27 q39 73 rfl rfl) (@Eq.refl ℝ q39)
       have q70 := Tropic.spot_intro Mist.kit q47 26 (Tropic.Op.sub Mist.kit q37 q11) 73 rfl rfl
       have q71 := Tropic.Lin.radd _ _ _ _ q70 _ _ (Tropic.spot_intro Mist.kit q47 5 q11 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 25 q37 73 rfl rfl) (Tropic.Op.subRow Mist.kit q37 q11)
       have q72 := Tropic.Lin.rzPlus _ _ _ q68 _ (Tropic.Lin.rzPlus _ _ _ q71 _ q69)
       have q73 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 28 q42 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 29 q41 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 27 q39 73 rfl rfl) (Tropic.Op.subRow Mist.kit q39 q41)
       have q74 := Tropic.spot_intro Mist.kit q47 30 (Tropic.Op.sub Mist.kit q26 q41) 73 rfl rfl
       have q75 := Tropic.Lin.radd _ _ _ _ q74 _ _ (Tropic.spot_intro Mist.kit q47 29 q41 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 16 q26 73 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q41)
       have q76 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q73) _ q75
       have q77 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 22 q34 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 10 q17 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 31 q43 73 rfl rfl) rfl
       have q78 := Tropic.Lin.radd Mist.kit q47 q46 (Tropic.Pack.spot (Nat.pow 73 32)) (Tropic.spot_intro Mist.kit q47 32 q46 73 rfl rfl) q45 (Tropic.Pack.spot (Nat.pow 73 33)) (Tropic.spot_intro Mist.kit q47 33 q45 73 rfl rfl) q43
         (Tropic.Pack.spot (Nat.pow 73 31)) (Tropic.spot_intro Mist.kit q47 31 q43 73 rfl rfl) (Tropic.Op.subRow Mist.kit q43 q45)
       have q79 := Tropic.Lin.rzNeg Mist.kit q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 32)) (Tropic.Pack.spot (Nat.pow 73 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 31)))) q78
       have q80 := Tropic.spot_intro Mist.kit q47 34 (Tropic.Op.sub Mist.kit q26 q45) 73 rfl rfl
       have q81 := Tropic.Lin.radd _ _ _ _ q80 _ _ (Tropic.spot_intro Mist.kit q47 33 q45 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 16 q26 73 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q45)
       have q82 := Tropic.Lin.rzPlus _ _ _ q77 _ (Tropic.Lin.rzPlus _ _ _ q79 _ q81)
       have q83 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q67 _ q72) _ (Tropic.Lin.rzPlus _ _ _ q76 _ q82)
       have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q56 _ q64) _ q83
       have q90 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q3
       have q92 := fun (q89 : ¬Tropic.Good Mist.kit true false q3) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q90 (pos x) (Tropic.Step.sign_cover _ _ q89)
       have q93 := Tropic.Step.prod_sign _ q2 _ q14 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q92)
       have q95 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q4
       have q97 := fun (q94 : ¬Tropic.Good Mist.kit true false q4) => @Iff.mp (0 < q4) (¬Tropic.Good Mist.kit true true q4) q95 (pos y) (Tropic.Step.sign_cover _ _ q94)
       have q98 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q93 (Classical.byContradiction q97)
       have q102 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q5
       have q104 := fun (q101 : Tropic.Good Mist.kit false false q5) => @Iff.mp (0 < centered X w c x y) (¬Tropic.Good Mist.kit true true q5) q102 hxy (Tropic.Step.of_zero Mist.kit q5 true q101)
       have q110 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) B
       have q111 := Tropic.Step.inv_good Mist.kit B q23 rfl true true
       have q112 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q23 q40)) (Tropic.Op.leSub Mist.kit q23 q40) (lo x)
       have q116 := fun (q109 : Tropic.Good Mist.kit false false q27) => have q113 := (Tropic.Step.prod_sign _ _ _ q40 rfl _ _ (Tropic.Step.of_zero Mist.kit q27 true q109) (Classical.byContradiction q92) :); have q114 := (Iff.mp q111
         (Mist.Rule.bridge_nn q23 q40 true q112 q113) :); (@Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q110 hB q114 :)
       have q117 := Tropic.Step.prod_nz Mist.kit q5 q27 q30 rfl q104 q116
       have q119 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q23 q44)) (Tropic.Op.leSub Mist.kit q23 q44) (lo y)
       have q123 := fun (q118 : Tropic.Good Mist.kit false false q33) => have q120 := (Tropic.Step.prod_sign _ _ _ q44 rfl _ _ (Tropic.Step.of_zero Mist.kit q33 true q118) (Classical.byContradiction q97) :); have q121 := (Iff.mp q111
         (Mist.Rule.bridge_nn q23 q44 true q119 q120) :); (@Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q110 hB q121 :)
       have q125 := @Pi.finite _ _ (@Finite.of_fintype I qi1) (fun (q124 : I) => @Finite.of_fintype X.ι X.fin)
       have q126 := Tropic.Step.prod_sign Mist.kit q5 q27 q30 rfl false false (PV.chord_nonneg X.toPV w (c - x) (c - y)) (@World.sup_nonneg w _ q125 (fun i => g i x))
       have q127 := Tropic.Step.prod_sign _ _ _ _ rfl false false q126 (@World.sup_nonneg w _ q125 (fun i => g i y))
       have q130 := fun (q108 : Tropic.Good Mist.kit false false q2) => have q128 := (Mist.Rule.bridge_nn q36 q2 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q36 q2) h) (Tropic.Step.of_zero Mist.kit q2 true q108) :);
         (Tropic.Step.prod_nz _ _ _ _ rfl q117 q123 (Tropic.Step.sign_zero _ _ q127 q128) :)
       have q133 := fun (q131 : Tropic.Good Mist.kit false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q90 (pos x) (Tropic.Step.of_zero Mist.kit q3 true q131)
       have q134 := Tropic.Step.prod_nz Mist.kit q2 q3 q14 rfl q130 q133
       have q135 := Tropic.Step.of_zero Mist.kit q16 true (Mist.Rule.log_mul _ _ _ rfl q134)
       have q136 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro Mist.kit q47 8 q16 73 rfl rfl) q135
       have q141 := fun (q139 : Tropic.Good Mist.kit false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good Mist.kit true true q4) q95 (pos y) (Tropic.Step.of_zero Mist.kit q4 true q139)
       have q142 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q134 q141)
       have q143 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro Mist.kit q47 12 q21 73 rfl rfl) (Tropic.Step.of_zero Mist.kit q21 true q142)
       have q147 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q24)) (Tropic.Op.leSub Mist.kit r q24) hsmall
       have q148 := Tropic.spot_intro Mist.kit q47 17 (Tropic.Op.sub Mist.kit (Real.log r) q25) 73 rfl rfl
       have q150 := Tropic.Step.of_zero Mist.kit q32 true (Mist.Rule.log_mul _ _ _ rfl q117)
       have q151 := Tropic.Lin.ofGood Mist.kit q47 true q22 true q32 (Tropic.Pack.spot (Nat.pow 73 20)) (Tropic.spot_intro Mist.kit q47 20 q32 73 rfl rfl) q150
       have q154 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q117 q123)
       have q155 := Tropic.Lin.ofGood Mist.kit q47 true q22 true q38 (Tropic.Pack.spot (Nat.pow 73 24)) (Tropic.spot_intro Mist.kit q47 24 q38 73 rfl rfl) (Tropic.Step.of_zero Mist.kit q38 true q154)
       have q158 := fun (q156 : Tropic.Good Mist.kit true true q36) => Tropic.Step.prod_nz _ _ _ _ rfl q117 q123 (Tropic.Step.sign_zero _ _ q127 q156)
       have q159 := Mist.Rule.bridge_lr q36 q2 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q36 q2) h) q158
       have q160 := Tropic.Step.prod_nz Mist.kit q27 q3 q40 rfl q116 q133
       have q161 := Tropic.Step.of_zero Mist.kit q42 false (Mist.Rule.log_mul _ _ _ rfl q160)
       have q162 := Tropic.Lin.ofGood Mist.kit q47 true q22 false q42 (Tropic.Pack.spot (Nat.pow 73 28)) (Tropic.spot_intro Mist.kit q47 28 q42 73 rfl rfl) q161
       have q163 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 26))) (Tropic.Lin.ofGood _ _ true q22 true _ _ q70 q159) (Tropic.Pack.spot (Nat.pow 73 28)) q162
       have q164 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 24))) q155 _ q163
       have q167 := fun (q165 : Tropic.Good Mist.kit true true q23) => @Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q110 hB (Iff.mp q111 q165)
       have q168 := Tropic.Lin.ofGood _ _ true q22 true _ _ q74 (Mist.Rule.bridge_lr q23 q40 false q112 q167)
       have q169 := Tropic.Step.prod_nz Mist.kit q33 q4 q44 rfl q123 q141
       have q170 := Tropic.Step.of_zero Mist.kit q46 false (Mist.Rule.log_mul _ _ _ rfl q169)
       have q171 := Tropic.Lin.ofGood Mist.kit q47 true q22 false q46 (Tropic.Pack.spot (Nat.pow 73 32)) (Tropic.spot_intro Mist.kit q47 32 q46 73 rfl rfl) q170
       have q172 := Tropic.Lin.ofGood _ _ true q22 true _ _ q80 (Mist.Rule.bridge_lr q23 q44 false q119 q167)
       have q173 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 32)) q171 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 34))) q172
       have q174 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 30))) q168 _ q173
       have q178 := fun (q176 : Tropic.Good Mist.kit true true q19) => Tropic.Step.prod_nz _ _ _ _ rfl q134 q141 (Tropic.Step.sign_zero _ _ q98 q176)
       have q180 := fun (q1 : ¬r * centered X w c x y ≤ q2 * q3 * q4) => have q88 := (fun (q86 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q19)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q8 q19) q86) :); have q100 := (fun
         (q85 : Tropic.Good Mist.kit false false r) => have q99 := (Tropic.Step.prod_sign _ _ q5 q8 rfl _ false (Tropic.Step.of_zero Mist.kit r true q85) (PV.chord_nonneg X.toPV w (c - x) (c - y)) :);
         (Mist.Rule.bridge_pn q8 q19 false q88 q98 q99 :) :); have q105 := (Tropic.Step.prod_nz Mist.kit r q5 q8 rfl q100 q104 :); have q106 := (Tropic.Step.of_zero Mist.kit q10 false (Mist.Rule.log_mul _ _ _ rfl q105) :);
         have q107 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro Mist.kit q47 3 q10 73 rfl rfl) q106 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 3)) q107 (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 73 8))) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q84) _ q137 :); have q146 := (fun (q144 : Tropic.Good Mist.kit true true r) =>
         have q145 := (Tropic.Step.prod_sign _ _ q5 q8 rfl _ false q144 (PV.chord_nonneg X.toPV w (c - x) (c - y)) :); (Mist.Rule.bridge_pn q8 q19 false q88 q98 q145 :) :); have q149 := (Tropic.Lin.ofGood _ _ true q22 true _ _ q148
         (Mist.Rule.bridge_lr r q24 false q147 q146) :); have q152 := (Tropic.Lin.plus Mist.kit q47 true q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 17))) q149 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 20))) q151 :);
         have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 12))) q143 _ q152 :); have q175 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q138 _ q153) _
         (Tropic.Lin.plus _ _ _ _ _ q164 _ q174) :); (Tropic.Lin.finish Mist.kit q47 true q22 true (Tropic.Pack.spot (Nat.pow 73 14)) (@Tropic.spot_intro _ _ 14 _ 73 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 0)) (Tropic.Pack.spot (Nat.pow 73 1)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.spot (Nat.pow 73 4)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.spot
                                                        (Nat.pow 73 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.Pack.spot
                                                        (Nat.pow 73 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.Pack.spot
                                                        (Nat.pow 73 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 11)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 12))
                                                        (Tropic.Pack.spot (Nat.pow 73 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 14))
                                                        (Tropic.Pack.spot (Nat.pow 73 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                        (Nat.pow 73 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 16)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 73 17)) (Tropic.Pack.spot (Nat.pow 73 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 73 1)) (Tropic.Pack.spot (Nat.pow 73 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 19))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 20)) (Tropic.Pack.spot (Nat.pow 73 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 19)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 21)) (Tropic.Pack.spot (Nat.pow 73 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 23)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 24)) (Tropic.Pack.spot (Nat.pow 73 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 23)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 26)) (Tropic.Pack.spot (Nat.pow 73 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 25)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 73 18)) (Tropic.Pack.spot (Nat.pow 73 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 27))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 28)) (Tropic.Pack.spot (Nat.pow 73 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 27))))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 30)) (Tropic.Pack.spot (Nat.pow 73 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 16))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 22)) (Tropic.Pack.spot (Nat.pow 73 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 31)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 32)) (Tropic.Pack.spot (Nat.pow 73 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 31))))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 34)) (Tropic.Pack.spot (Nat.pow 73 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 16))))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 73 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 12))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 73 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 24)))
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 26))) (Tropic.Pack.spot (Nat.pow 73 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 30)))
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 34))))))) q175 0 (@Tropic.checked _ q47 _ 73 rfl rfl)
                                                        (Mist.Rule.bridge_s q8 q19 false q88 q178) :)
       exact Classical.byContradiction q180)⟩
  · intro a ha ha'
    refine ⟨I, inferInstance, inferInstance, m, b, a, hb, ha, ha', fun x => ?_⟩
    have eq : w.v (mix g a x) = w.sup (row x) * probe X w m b a (c-x) := by
      rw [mix, Finset.sum_apply]
      exact Segre.value w (seg x) _ (fun _ => frame_rep ..) (fun _ => frame_sup ..) a
    have : 0 ≤ probe X w m b a (c-x) := w.v.nonneg _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := probe X w m b a (c - x)
     let q3 := r ^ 8 * q2
     let q4 := AV.fee X n 1 w (mix g a) x
     let q5 : ℝ := Tropic.Op.pow Mist.kit r 8
     let q6 := Real.log q2
     let q7 : ℝ := Tropic.Op.add Mist.kit (Real.log q5) q6
     let q8 : ℝ := Tropic.Op.mul Mist.kit q5 q2
     let q9 := Real.log q8
     let q10 : ℝ := Tropic.Op.sub Mist.kit q7 q9
     let q11 := DFunLike.coe (World.v w) (mix g a x)
     let q12 := AV.meter X n 1 w x
     let q13 : ℝ := Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)
     let q14 : ℝ := Tropic.Op.mul Mist.kit q11 q12
     let q15 := Real.log q14
     let q16 : ℝ := Tropic.Op.sub Mist.kit q13 q15
     let q17 : ℝ := Tropic.Op.sub Mist.kit q9 q15
     let q18 := World.sup w (row x)
     let q19 : ℝ := Tropic.Op.mul Mist.kit q18 q2
     let q20 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) q6) (Real.log q19)
     let q21 : ℝ := Tropic.Op.mul Mist.kit q18 q12
     let q22 := Real.log q21
     let q23 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q12)) q22
     let q24 : ℝ := Tropic.Op.inv Mist.kit B
     let q25 : ℝ := Tropic.Op.pow Mist.kit q24 2
     let q26 : ℝ := Tropic.Step.one Mist.kit
     let q27 : ℝ := Tropic.Op.sub Mist.kit q15 q6
     let q28 : (Tropic.Basis Mist.kit) := { base := 177, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) (Tropic.fork Mist.kit 1 (fun h => Real.log r) fun h =>
                                              q6)) (Tropic.fork Mist.kit 3 (fun h => q7) (Tropic.fork Mist.kit 4 (fun h => q10) fun h => q9))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q11) (Tropic.fork Mist.kit 7
                                              (fun h => Real.log q12) fun h => q13)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q16) fun h => q15) (Tropic.fork Mist.kit 11 (fun h => q17) fun h => Real.log q18))))
                                              (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.add Mist.kit (Real.log q18) q6) (Tropic.fork Mist.kit 14 (fun h => q20) fun h => Real.log q19))
       (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q12)) fun h => q23) (Tropic.fork Mist.kit 18 (fun h => q22) fun h => Tropic.Op.sub Mist.kit (Real.log q24) q22)))
       (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 20 (fun h => Real.log q24) (Tropic.fork Mist.kit 21 (fun h => Real.log q25) fun h => Tropic.Op.sub Mist.kit (Real.log r) (Real.log q25))) (Tropic.fork Mist.kit 24
       (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Real.log q26) (Real.log r)) fun h => Real.log q26) (Tropic.fork Mist.kit 25 (fun h => q27) fun h => Tropic.Op.sub Mist.kit q22 (Real.log q26))))) }
     have q29 := Tropic.spot_intro Mist.kit q28 0 (Real.log q5) 177 rfl rfl
     have q30 := Tropic.spot_intro Mist.kit q28 1 (Real.log r) 177 rfl rfl
     have q31 := Tropic.Lin.rscale _ _ _ _ q29 _ _ q30 _ _ (Mist.Rule.log_pow r 8)
     have q32 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) 2
     have q33 := Tropic.Lin.radd Mist.kit q28 q10 (Tropic.Pack.spot (Nat.pow 177 4)) (Tropic.spot_intro Mist.kit q28 4 q10 177 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 177 5)) (Tropic.spot_intro Mist.kit q28 5 q9 177 rfl rfl) q7
       (Tropic.Pack.spot (Nat.pow 177 3)) (Tropic.spot_intro Mist.kit q28 3 q7 177 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
     have q34 := Tropic.Lin.rzNeg Mist.kit q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 4)) (Tropic.Pack.spot (Nat.pow 177 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 3)))) q33
     have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q28 _ (@Tropic.Lin.radd _ q28 _ _ q29 q6 _ (@Tropic.spot_intro _ q28 2 q6 177 rfl rfl) q7 _ (@Tropic.spot_intro _ q28 3 q7 177 rfl rfl) rfl) 2) _
       (Tropic.Lin.rzTimes _ _ _ q34 2)
     have q36 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q28 _ (@Tropic.Lin.radd _ q28 _ _ (@Tropic.spot_intro _ q28 6 _ 177 rfl rfl) _ _ (@Tropic.spot_intro _ q28 7 _ 177 rfl rfl) q13 _
       (@Tropic.spot_intro _ q28 8 q13 177 rfl rfl) rfl)) 2
     have q37 := Tropic.spot_intro Mist.kit q28 10 q15 177 rfl rfl
     have q38 := Tropic.Lin.radd Mist.kit q28 q16 (Tropic.Pack.spot (Nat.pow 177 9)) (Tropic.spot_intro Mist.kit q28 9 q16 177 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 177 10)) q37 q13 (Tropic.Pack.spot (Nat.pow 177 8))
       (Tropic.spot_intro Mist.kit q28 8 q13 177 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q15)
     have q39 := Tropic.Lin.rzTimes Mist.kit q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 9)) (Tropic.Pack.spot (Nat.pow 177 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 8)))) q38 2
     have q40 := Tropic.spot_intro Mist.kit q28 11 q17 177 rfl rfl
     have q41 := Tropic.Lin.radd _ _ _ _ q40 _ _ q37 _ _ (Tropic.spot_intro Mist.kit q28 5 q9 177 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q15)
     have q42 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q41) 2
     have q43 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q28 _ (@Tropic.Lin.radd _ q28 _ _ (@Tropic.spot_intro _ q28 12 _ 177 rfl rfl) q6 _ (@Tropic.spot_intro _ q28 2 q6 177 rfl rfl) _ _
       (@Tropic.spot_intro _ q28 13 _ 177 rfl rfl) rfl)) 2
     have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q36 _ q39) _ (Tropic.Lin.rzPlus _ _ _ q42 _ q43)
     have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q35) _ q44
     have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q28 _ (@Tropic.Lin.radd _ q28 q20 _ (@Tropic.spot_intro _ q28 14 q20 177 rfl rfl) _ _ (@Tropic.spot_intro _ q28 15 _ 177 rfl rfl) _ _
       (@Tropic.spot_intro _ q28 13 _ 177 rfl rfl) (@Tropic.Op.subRow _ _ _)) 2) _ (@Tropic.Lin.rzTimes _ q28 _ (@Tropic.Lin.req _ q28 _ _ (@Tropic.spot_intro _ q28 6 _ 177 rfl rfl) _ _ (@Tropic.spot_intro _ q28 15 _ 177 rfl rfl)
       (@Mist.Rule.eq_log q11 q19 eq)) 2)
     have q47 := Tropic.spot_intro Mist.kit q28 17 q23 177 rfl rfl
     have q48 := Tropic.spot_intro Mist.kit q28 18 q22 177 rfl rfl
     have q49 := Tropic.spot_intro Mist.kit q28 16 (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q12)) 177 rfl rfl
     have q50 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q12)) q22
     have q51 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ q49 q50)
     have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q28 _ (@Tropic.Lin.radd _ q28 _ _ (@Tropic.spot_intro _ q28 12 _ 177 rfl rfl) _ _ (@Tropic.spot_intro _ q28 7 _ 177 rfl rfl) _ _
       (@Tropic.spot_intro _ q28 16 _ 177 rfl rfl) rfl) 2) _ (Tropic.Lin.rzTimes _ _ _ q51 2)
     have q53 := Tropic.spot_intro Mist.kit q28 20 (Real.log q24) 177 rfl rfl
     have q54 := Tropic.spot_intro Mist.kit q28 19 (Tropic.Op.sub Mist.kit (Real.log q24) q22) 177 rfl rfl
     have q55 := Tropic.Lin.radd _ _ _ _ q54 _ _ q48 _ _ q53 (Tropic.Op.subRow Mist.kit (Real.log q24) q22)
     have q56 := Tropic.spot_intro Mist.kit q28 21 (Real.log q25) 177 rfl rfl
     have q57 := Tropic.Lin.rscale _ _ _ _ q56 _ _ q53 _ _ (Mist.Rule.log_pow q24 2)
     have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q55 2) _ (Tropic.Lin.rzNeg _ _ _ q57)
     have q59 := Tropic.spot_intro Mist.kit q28 23 (Tropic.Op.sub Mist.kit (Real.log q26) (Real.log r)) 177 rfl rfl
     have q60 := Tropic.spot_intro Mist.kit q28 24 (Real.log q26) 177 rfl rfl
     have q61 := Tropic.Op.subRow Mist.kit (Real.log q26) (Real.log r)
     have q62 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q59 _ _ q30 _ _ q60 q61)
     have q63 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q25)
     have q64 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q28 22 _ 177 rfl rfl) _ _ q56 _ _ q30 q63
     have q65 := Tropic.Lin.rzPlus _ _ _ q64 _ (Tropic.Lin.rzTimes _ _ _ q62 15)
     have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q46 _ q52) _ (Tropic.Lin.rzPlus _ _ _ q58 _ q65)
     have q67 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q66)
     have q69 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
     have q72 := fun (q68 : Tropic.Good Mist.kit false false q5) => have q70 := (@Iff.mp (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q5 7 rfl) q68 :);
       (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q69 hr (Tropic.Step.of_zero Mist.kit r true q70) :)
     let q75 : ℝ := Tropic.Op.sub Mist.kit q8 q14
     let q77 : ℝ := Tropic.Op.sub Mist.kit q14 q2
     have q78 := Tropic.spot_intro Mist.kit q28 25 q27 177 rfl rfl
     have q79 := Tropic.Lin.radd _ _ _ _ q78 _ _ (Tropic.spot_intro Mist.kit q28 2 q6 177 rfl rfl) _ _ q37 (Tropic.Op.subRow Mist.kit q15 q6)
     have q80 := Tropic.spot_intro Mist.kit q28 12 (Real.log q18) 177 rfl rfl
     have q81 := Tropic.Lin.radd _ _ _ _ q80 _ _ (Tropic.spot_intro Mist.kit q28 2 q6 177 rfl rfl) _ _ (@Tropic.spot_intro _ q28 13 _ 177 rfl rfl) rfl
     have q82 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q79) _ q81
     have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q28 _ (@Tropic.Lin.radd _ q28 _ _ (@Tropic.spot_intro _ q28 6 _ 177 rfl rfl) _ _ (@Tropic.spot_intro _ q28 7 _ 177 rfl rfl) q13 _
       (Tropic.spot_intro Mist.kit q28 8 q13 177 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q28 _ q38)) _ q82
     have q84 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q28 _ (@Tropic.Lin.radd _ q28 q20 _ (@Tropic.spot_intro _ q28 14 q20 177 rfl rfl) _ _ (@Tropic.spot_intro _ q28 15 _ 177 rfl rfl) _ _ (@Tropic.spot_intro _ q28 13 _ 177 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rzNeg _ q28 _ (@Tropic.Lin.req _ q28 _ _ (@Tropic.spot_intro _ q28 6 _ 177 rfl rfl) _ _ (@Tropic.spot_intro _ q28 15 _ 177 rfl rfl) (@Mist.Rule.eq_log q11 q19 eq)))
     have q85 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q28 _ _ q80 _ _ (@Tropic.spot_intro _ q28 7 _ 177 rfl rfl) _ _ q49 rfl)
     have q86 := Tropic.spot_intro Mist.kit q28 26 (Tropic.Op.sub Mist.kit q22 (Real.log q26)) 177 rfl rfl
     have q87 := Tropic.Lin.radd _ _ _ _ q86 _ _ q60 _ _ q48 (Tropic.Op.subRow Mist.kit q22 (Real.log q26))
     have q88 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ q49 q50) _ q87
     have q89 := Tropic.Lin.rzPlus _ _ _ q84 _ (Tropic.Lin.rzPlus _ _ _ q85 _ q88)
     have q90 := Tropic.Lin.ofZero _ _ true q27 _ (Tropic.Lin.rzPlus _ _ _ q83 _ q89)
     have q93 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) B
     have q94 := Tropic.Step.inv_good Mist.kit B q24 rfl true true
     have q95 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q24 q21)) (Tropic.Op.leSub Mist.kit q24 q21) (lo x)
     have q97 := @Pi.finite _ _ (@Finite.of_fintype I qi1) (fun (q96 : I) => @Finite.of_fintype X.ι X.fin)
     have q101 := fun (q92 : ¬Tropic.Good Mist.kit true false q12) => have q98 := (Tropic.Step.prod_sign Mist.kit q18 q12 q21 rfl false true (@World.sup_nonneg w _ q97 (fun i => g i x)) (Tropic.Step.sign_cover _ _ q92) :);
       have q99 := (Iff.mp q94 (Mist.Rule.bridge_nn q24 q21 true q95 q98) :); (@Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q93 hB q99 :)
     have q108 := fun (q104 : Tropic.Good Mist.kit false false q12) => have q105 := (Tropic.Step.prod_sign Mist.kit q18 q12 q21 (@Eq.refl ℝ q21) false true (@World.sup_nonneg w _ q97 (fun i => g i x))
       (Tropic.Step.of_zero Mist.kit q12 true q104) :); have q106 := (Iff.mp q94 (Mist.Rule.bridge_nn q24 q21 true q95 q105) :); (@Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q93 hB q106 :)
     have q112 := Tropic.spot_intro Mist.kit q28 14 q20 177 rfl rfl
     have q117 := fun (q113 : Tropic.Good Mist.kit false false q18) => have q114 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (Tropic.Step.of_zero Mist.kit q18 true q113) (Classical.byContradiction q101) :); have q115 := (Iff.mp q94
       (Mist.Rule.bridge_nn q24 q21 true q95 q114) :); (@Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q93 hB q115 :)
     have q126 := Tropic.Step.prod_nz Mist.kit q18 q12 q21 rfl q117 q108
     have q127 := Tropic.Step.of_zero Mist.kit q23 true (Mist.Rule.log_mul _ _ _ rfl q126)
     have q128 := Tropic.Lin.ofGood Mist.kit q28 true q27 true q23 (Tropic.Pack.spot (Nat.pow 177 17)) q47 q127
     have q129 := Tropic.Step.of_zero Mist.kit (Real.log q26) true Real.log_one
     have q130 := @Iff.mp (q18 * q12 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q21 q26)) (Tropic.Op.leSub Mist.kit q21 q26) (hi x)
     have q134 := fun (q131 : Tropic.Good Mist.kit true true q21) => have q132 := (Iff.mp q94 (Mist.Rule.bridge_nn q24 q21 true q95 q131) :); (@Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q93 hB q132 :)
     have q135 := Tropic.Lin.ofGood _ _ true q27 true _ _ q86 (Mist.Rule.bridge_lr q21 q26 false q130 q134)
     have q136 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 24))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q60 q129) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 26))) q135
     have q137 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 17))) q128 _ q136
     have q145 := fun (q76 : ¬Tropic.Good Mist.kit true true q77) => have q103 := (fun (q91 : Tropic.Good Mist.kit false false q11) => have q102 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ (Tropic.Step.of_zero Mist.kit q11 true q91)
       (Classical.byContradiction q101) :); (Mist.Rule.bridge_pn q14 q2 false q76 this q102 :) :); have q109 := (Tropic.Step.prod_nz Mist.kit q11 q12 q14 rfl q103 q108 :); have q110 := (Tropic.Step.of_zero Mist.kit q16 false
       (Mist.Rule.log_mul _ _ _ rfl q109) :); have q111 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro Mist.kit q28 9 q16 177 rfl rfl) q110 :); have q122 := (fun (q118 : Tropic.Good Mist.kit false false q2) =>
       have q119 := (Tropic.Step.prod_sign Mist.kit q18 q2 q19 (@Eq.refl ℝ q19) false true (@World.sup_nonneg w _ q97 (fun i => g i x)) (Tropic.Step.of_zero Mist.kit q2 true q118) :); have q120 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true eq) q119 :); have q121 := (Tropic.Step.prod_sign _ _ _ q14 (@Eq.refl ℝ q14) _ _ q120 (Classical.byContradiction q101) :);
       (Mist.Rule.bridge_pn q14 q2 false q76 this q121 :) :); have q123 := (Tropic.Step.prod_nz Mist.kit q18 q2 q19 rfl q117 q122 :); have q124 := (Tropic.Step.of_zero Mist.kit q20 false (Mist.Rule.log_mul _ _ _ rfl q123) :);
       have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 177 9)) q111 (Tropic.Pack.spot (Nat.pow 177 14)) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q112 q124) :); have q138 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q90 _ q125) _ q137 :); have q143 := (fun (q139 : Tropic.Good Mist.kit true true q2) => have q140 := (Tropic.Step.prod_sign Mist.kit q18 q2 q19 (@Eq.refl ℝ q19) false true (@World.sup_nonneg w _ q97
       (fun i => g i x)) q139 :); have q141 := (@Iff.mpr (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true eq) q140 :); have q142 := (Tropic.Step.prod_sign _ _ _ q14
       (@Eq.refl ℝ q14) _ _ q141 (Classical.byContradiction q101) :); (Mist.Rule.bridge_pn q14 q2 false q76 this q142 :) :);
       (Tropic.Lin.finish Mist.kit q28 true q27 true (Tropic.Pack.spot (Nat.pow 177 25)) q78 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 177 6)) (Tropic.Pack.spot (Nat.pow 177 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 9)) (Tropic.Pack.spot
          (Nat.pow 177 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 25)) (Tropic.Pack.spot (Nat.pow 177 2)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 12)) (Tropic.Pack.spot (Nat.pow 177 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 13))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 14)) (Tropic.Pack.spot (Nat.pow 177 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 13)))))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 177 12)) (Tropic.Pack.spot (Nat.pow 177 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 17)) (Tropic.Pack.spot
          (Nat.pow 177 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 26)) (Tropic.Pack.spot (Nat.pow 177 24))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 177 18)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 9)) (Tropic.Pack.spot (Nat.pow 177 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 17))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 177 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 26)))))) q138 0 (@Tropic.checked _ q28 _ 177 rfl rfl) (Mist.Rule.bridge_s q14 q2 false q76 q143) :)
     have q146 := @Iff.mpr (q4 ≤ q2) (Tropic.Good Mist.kit true true q77) (Tropic.Op.leSub Mist.kit q14 q2) (Classical.byContradiction q145)
     have q149 := Tropic.Step.prod_sign _ q11 _ q14 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q101)
     have q157 := @Iff.mp (Tropic.Good Mist.kit true false q11) (Tropic.Good Mist.kit true false q19) (Mist.Rule.eq_sign _ _ false eq) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q170 := Tropic.Step.of_zero Mist.kit q23 false (Mist.Rule.log_mul _ _ _ rfl q126)
     have q171 := Tropic.Lin.ofGood Mist.kit q28 true q17 false q23 (Tropic.Pack.spot (Nat.pow 177 17)) q47 q170
     have q172 := Tropic.Lin.times Mist.kit q28 true q17 (Tropic.Pack.spot (Nat.pow 177 17)) q171 2
     have q175 := fun (q173 : Tropic.Good Mist.kit true true q24) => @Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q93 hB (Iff.mp q94 q173)
     have q176 := Tropic.Lin.ofGood _ _ true q17 true _ _ q54 (Mist.Rule.bridge_lr q24 q21 false q95 q175)
     have q177 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 19))) q176 2
     have q178 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 24))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q60 q129) 15
     have q179 := @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q69 hr
     have q180 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q25)) (Tropic.Op.leSub Mist.kit r q25) hsmall
     have q181 := Tropic.Lin.ofGood _ _ true q17 true _ _ (@Tropic.spot_intro _ q28 22 _ 177 rfl rfl) (Mist.Rule.bridge_lr r q25 false q180 q179)
     have q185 := fun (q182 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q26 r)) => have q183 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q26 r)) (Tropic.Op.leSub Mist.kit q26 r)
       (Tropic.Step.sign_cover _ _ q182) :); (@Iff.mp (r < 1) _ (Tropic.Op.ltNot Mist.kit r q26) hr' q183 :)
     have q186 := Mist.Rule.bridge_l q26 r false (Classical.byContradiction q185) q179
     have q187 := Tropic.Lin.ofGood _ _ true q17 false _ _ q59 q186
     have q188 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 177 23)) q187 15
     have q189 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 22))) q181 _ q188
     have q190 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q172 _ q177) _ (Tropic.Lin.plus _ _ _ _ _ q178 _ q189)
     have q195 := fun (q1 : ¬(q3 ≤ q4 ∧ q4 ≤ q2)) => have q148 := (fun (q74 : Tropic.Good Mist.kit true true q75) => have q147 := (@Iff.mpr (q3 ≤ q4) (Tropic.Good Mist.kit true true q75) (Tropic.Op.leSub Mist.kit q8 q14) q74 :); (q1
       (And.intro q147 q146) :) :); have q151 := (fun (q73 : Tropic.Good Mist.kit false false q2) => have q150 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit r q5 4 rfl)
       (Tropic.Step.of_zero Mist.kit q2 true q73) :); (Mist.Rule.bridge_pn q8 q14 false q148 q149 q150 :) :); have q152 := (Tropic.Step.prod_nz Mist.kit q5 q2 q8 (@Eq.refl ℝ q8) q72 q151 :);
       have q153 := (Tropic.Step.of_zero Mist.kit q10 false (Mist.Rule.log_mul _ _ _ rfl q152) :); have q154 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro Mist.kit q28 4 q10 177 rfl rfl) q153 :);
       have q155 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 177 4)) q154 2 :); have q160 := (fun (q156 : Tropic.Good Mist.kit false false q11) => have q158 := (@Iff.mp (Tropic.Good Mist.kit true true q11)
       (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true eq) (Tropic.Step.of_zero Mist.kit q11 true q156) :); (Tropic.Step.prod_nz Mist.kit q18 q2 q19 rfl q117 q151 (Tropic.Step.sign_zero _ _ q157 q158) :) :);
       have q161 := (Tropic.Step.prod_nz Mist.kit q11 q12 q14 rfl q160 q108 :); have q162 := (Tropic.Step.of_zero Mist.kit q16 true (Mist.Rule.log_mul _ _ _ rfl q161) :); have q163 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _
       (Tropic.spot_intro Mist.kit q28 9 q16 177 rfl rfl) q162 :); have q164 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 9))) q163 2 :);
       have q165 := (Tropic.Step.prod_nz Mist.kit q18 q2 q19 rfl q117 q151 :); have q166 := (Tropic.Step.of_zero Mist.kit q20 true (Mist.Rule.log_mul _ _ _ rfl q165) :); have q167 := (Tropic.Lin.ofGood Mist.kit q28 true q17 true q20
       (Tropic.Pack.spot (Nat.pow 177 14)) q112 q166 :); have q168 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 14))) q167 2 :); have q169 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q67 _ q155) _ (Tropic.Lin.plus _ _ _ _ _ q164 _ q168) :); have q193 := (fun (q191 : Tropic.Good Mist.kit true true q14) => Tropic.Step.prod_nz Mist.kit q11 q12 q14 rfl q160 q108
       (Tropic.Step.sign_zero _ _ q149 q191) :); (Tropic.Lin.finish Mist.kit q28 true q17 true (Tropic.Pack.spot (Nat.pow 177 11)) (@Tropic.spot_intro _ _ 11 _ 177 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 177 0)) 1) (Tropic.Pack.swap
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 177 1)) 8)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 0)) (Tropic.Pack.spot
                                                    (Nat.pow 177 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 3)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 4))
                                                    (Tropic.Pack.spot (Nat.pow 177 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 3))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 6)) (Tropic.Pack.spot (Nat.pow 177 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 8))))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 9)) (Tropic.Pack.spot (Nat.pow 177 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 8)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 11)) (Tropic.Pack.spot (Nat.pow 177 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 5))))) 2)
                                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 12)) (Tropic.Pack.spot (Nat.pow 177 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 177 13))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 14))
                                                    (Tropic.Pack.spot (Nat.pow 177 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 13)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 6)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 177 15)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 12)) (Tropic.Pack.spot (Nat.pow 177 7)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 16)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 17)) (Tropic.Pack.spot
                                                    (Nat.pow 177 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 16))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 177 19)) (Tropic.Pack.spot (Nat.pow 177 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 20)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                    (Tropic.Pack.spot (Nat.pow 177 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 177 20)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 177 22)) (Tropic.Pack.spot (Nat.pow 177 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 177 23)) (Tropic.Pack.spot (Nat.pow 177 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 24))))) 15))))) (Tropic.Pack.times
                                                    (Tropic.Pack.spot (Nat.pow 177 4)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 9))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 177 14))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 177 17)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 177 19))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 177 24))) 15) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 177 22))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 177 23)) 15))))) (Tropic.Lin.plus _ _ _ _ _ q169 _ q190) 1 (@Tropic.checked _ q28 _ 177 rfl rfl)
                                                    (Mist.Rule.bridge_s q8 q14 false q148 q193) :)
     exact Classical.byContradiction q195)

public theorem prepare [SeedSmall.Theory] [BertiniTheory] (tests : TestsExist) :
    PreparedExists := by
  intro X _ _ F _ d
  obtain ⟨B, hB, supply⟩ := SeedSmall.Theory.mixed_local X F d
  obtain ⟨r, hr, hr', small, covers⟩ := tests X (B⁻¹ ^ 2) (by positivity)
  obtain ⟨D, choose⟩ := bertini X
  refine ⟨D, r^8, pow_pos hr _, by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : ℝ := Tropic.Step.one Mist.kit
                                    have q3 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log r)
                                    let q4 : ℝ := Tropic.Op.pow Mist.kit r 8
                                    let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log r)
                                    let q6 : (Tropic.Basis Mist.kit) := { base := 53, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit
                                      (Real.log q2) (Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => q5)) }
                                    have q7 := Tropic.spot_intro Mist.kit q6 1 (Real.log r) 53 rfl rfl
                                    have q8 := Tropic.spot_intro Mist.kit q6 3 (Real.log q2) 53 rfl rfl
                                    have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q6 4 q5 53 rfl rfl) _ _ q7 _ _ q8 q3
                                    have q10 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) 8
                                    have q11 := Tropic.spot_intro Mist.kit q6 0 (Real.log q4) 53 rfl rfl
                                    have q12 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q4)
                                    have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q6 2 _ 53 rfl rfl) _ _ q11 _ _ q8 q12
                                    have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 53 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 53 rfl rfl) 1 8
                                      (@Mist.Rule.log_pow r 8))) _ (Tropic.Lin.rzPlus _ _ _ q13 _ q10)
                                    have q15 := Tropic.Step.of_zero Mist.kit (Real.log q2) true Real.log_one
                                    have q16 := Tropic.Lin.times Mist.kit q6 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 3))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q8 q15) 7
                                    let q22 : ℝ := Tropic.Op.sub Mist.kit q2 r
                                    have q25 := fun (q21 : ¬Tropic.Good Mist.kit true false q22) => have q23 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q22) (Tropic.Op.leSub Mist.kit q2 r) (Tropic.Step.sign_cover _ _ q21) :);
                                      (@Iff.mp (r < 1) _ (Tropic.Op.ltNot Mist.kit r q2) hr' q23 :)
                                    have q26 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                                    have q27 := @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q26 hr
                                    have q28 := Mist.Rule.bridge_np q2 r false (Classical.byContradiction q25) q27
                                    have q29 := Tropic.spot_intro Mist.kit q6 2 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) 53 rfl rfl
                                    have q35 := fun (q33 : Tropic.Good Mist.kit true true q22) => @Iff.mp (r < 1) _ (Tropic.Op.ltNot Mist.kit r q2) hr' (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q2 r) q33)
                                    have q37 := fun (q1 : (¬r ^ 8 < 1 :)) => have q19 := (fun (q17 : ¬Tropic.Op.le Mist.kit q2 q4) => have q18 := (@Iff.mpr (r ^ 8 < 1 :) _ (Tropic.Op.ltNot Mist.kit q4 q2) q17 :); (q1 q18 :) :);
                                      have q20 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) (Tropic.Op.leSub Mist.kit q2 q4) (Classical.byContradiction q19) :);
                                      have q30 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q29 (Mist.Rule.bridge_lr q2 q4 false q20 q28) :); have q31 := (Tropic.Lin.plus Mist.kit q6 true q5 (Tropic.Pack.times (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 53 3))) 7) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 2))) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q14) _ q31 :);
                                      (Tropic.Lin.finish Mist.kit q6 true q5 true (Tropic.Pack.spot (Nat.pow 53 4)) (@Tropic.spot_intro _ _ 4 _ 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 1)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 53 2)) (Tropic.Pack.spot (Nat.pow 53 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 3)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 53 4)) (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 3))))) 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 53 3))) 7) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 2))))) q32 7 (@Tropic.checked _ q6 _ 53 rfl rfl) (Mist.Rule.bridge_s q2 r false q35 q27) :)
                                    exact Classical.byContradiction q37), ?_⟩
  intro n hn T ht V hV p res e
  let w := World.fin e
  let c := T.ctr e
  obtain ⟨m, b, g, hm, -, hb0, hb, mem, cov, seg, upper, lower⟩ := supply n hn T ht p e
  have le : F ⊔ padQ e ≤ V ⊔ ur e := sup_le_sup hV le_sup_left
  obtain ⟨free, wide, cmp⟩ := mixed n w c hB hr hr' small m b (fun j => (hb j).mono le)
    0 hm hb0 g mem seg upper lower
  obtain ⟨test, cover, clear⟩ := covers n w c
  obtain ⟨a, ha, ha', robust⟩ := choose hn res e g mem free test clear
  have hm j := mix_mem g (a j) mem
  have hu j := mix_bound g (a j) upper (ha' j)
  refine ⟨fun j => mix g (a j), fun j => ⟨hm j, ?_, hu j⟩, ?_, ?_⟩
  · exact mix_cov g (a j) (sup_le_sup_right hV _) cov
      (fun i => (show V ≤ V ⊔ padQ e from le_sup_left) (ha j i))
  · exact fun j => cmp (a j) (fun i => (show V ≤ V ⊔ ur e from le_sup_left) (ha j i)) (ha' j)
  · intro f fm near
    obtain ⟨good, sep⟩ := cover.perturb wide robust hm hu f fm near
    exact ⟨(clear f fm).mp good, sep⟩

end SAV.Trap
