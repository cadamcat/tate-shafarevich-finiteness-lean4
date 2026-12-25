-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.NN.Basic
public import OAI.NumberTheory.RankCircuits.EC.World
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Elementary bookkeeping for weighted diagonal systems
-/

@[expose] public section
noncomputable section
namespace SAV.AV

variable [NNData] (X : AV)

/-- Natural exponent multiplier for this variable, complementary to its weight. -/
def factor (i : Fin X.g) : ℕ := if i.val + 1 = X.g then X.e else 1

theorem factor_pos (i : Fin X.g) : 0 < X.factor i := by
  unfold factor; split; exact X.e_pos; exact Nat.one_pos

theorem factor_le (i : Fin X.g) : X.factor i ≤ X.e := by
  unfold factor; split; exact le_rfl; exact X.e_pos

theorem factor_mul_wt (i : Fin X.g) : X.factor i * X.wt i = X.e := by
  unfold factor wt; split <;> simp

theorem factor_prod (hg : 0 < X.g) : ∏ i, X.factor i = X.e := by
  let j : Fin X.g := ⟨X.g-1, by omega⟩
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · exact if_pos (by dsimp [j]; omega)
  · intro i _ h
    exact if_neg fun he => h (Fin.ext (by dsimp [j]; omega))

end SAV.AV

namespace SAV.Inner

open OAI.NumberTheory.ShaFiniteness MvPowerSeries OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
variable {ι : Type*}

/-- Prescribed binomial jet for the equation in variable `i`. -/
def binomial (i : ι) (n : ℕ) (c : ℂ) : MvPowerSeries ι ℂ := X i ^ n - C c

lemma coeff_binomial_int (w : World) [Mist.Ultra w.v] {c : ℂ} (hc : w.v c ≤ 1)
    (i : ι) (n : ℕ) (α : ι →₀ ℕ) :
    w.v (coeff α (binomial i n c)) ≤ 1 := by
  classical
  rw [binomial, map_sub, coeff_X_pow, coeff_C]
  split_ifs <;> (first
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 _ _
                    let q2 := DFunLike.coe (World.v w) (1 - c)
                    have q3 := Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) (@Mist.Abs.one ℂ Complex.instField (World.v w))
                    let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log (Tropic.Step.one Mist.kit))
                    let q5 := DFunLike.coe (World.v w) 1
                    let q6 := DFunLike.coe (World.v w) c
                    let q7 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2
                                                            (fun h => Real.log q2) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h =>
                      Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q2))) }
                    have q8 := Tropic.spot_intro Mist.kit q7 4 (Real.log q5) 13 rfl rfl
                    have q9 := Tropic.spot_intro Mist.kit q7 1 (Real.log (Tropic.Step.one Mist.kit)) 13 rfl rfl
                    have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q8 _ _ q9 q3)
                    have q11 := Tropic.spot_intro Mist.kit q7 3 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5)) 13 rfl rfl
                    have q12 := Tropic.spot_intro Mist.kit q7 2 (Real.log q2) 13 rfl rfl
                    have q13 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q5)
                    have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q8 _ _ q12 q13) _ q10
                    have q15 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log (Tropic.Step.one Mist.kit))
                    have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q7 0 q4 13 rfl rfl) _ _ q9 _ _ q12 q15
                    have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q14
                    have q19 := Tropic.spot_intro Mist.kit q7 6 (Real.log q6) 13 rfl rfl
                    have q20 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))
                    have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q7 5 _ 13 rfl rfl) _ _ q9 _ _ q19 q20
                    have q22 := Tropic.spot_intro Mist.kit q7 7 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q2)) 13 rfl rfl
                    have q23 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q2)
                    have q24 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q22 _ _ q12 _ _ q19 q23)
                    have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q24)
                    have q28 := Tropic.Op.leSub Mist.kit q2 (Tropic.Step.one Mist.kit)
                    have q33 := Tropic.Op.leSub Mist.kit q6 (Tropic.Step.one Mist.kit)
                    have q34 := @Iff.mp (q6 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 (Tropic.Step.one Mist.kit))) q33 hc
                    have q47 := fun (q1 : ¬q2 ≤ 1) => have q30 := (fun (q27 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit))) => have q29 := (@Iff.mpr (q2 ≤ 1) (Tropic.Good Mist.kit true true
                      (Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit))) q28 q27 :); (q1 q29 :) :); have q31 := (Mist.Rule.bridge_pn q2 (Tropic.Step.one Mist.kit) false q30 (@Iff.mp _ _ (@Mist.Rule.eq_sign q5 _ _
                      (@Mist.Abs.one ℂ Complex.instField (World.v w))) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))) :); have q40 := (Mist.Rule.bridge_s q2 (Tropic.Step.one Mist.kit) false q30 (Tropic.Step.pos_one Mist.kit) :);
                      have q42 := (fun (q18 : ¬DFunLike.coe (World.v w) (1 - c) ≤ q5) => have q26 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q6 q2)) (Tropic.Op.eqSub Mist.kit q6 q2) (@Tropic.Op.orElim _ _
                      (@And.left _ _ (@Mist.Ultra.sub _ _ _ _ c qi1)) q18) :); have q32 := (Mist.Rule.bridge_np q6 q2 false (Tropic.Step.of_zero _ _ false q26) q31 :); have q35 := (Mist.Rule.bridge_lr q6
                      (Tropic.Step.one Mist.kit) false q34 q32 :); have q36 := (Tropic.Lin.ofGood _ _ true q4 true _ _ (@Tropic.spot_intro _ q7 5 _ 13 rfl rfl) q35 :); have q37 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                      (Real.log q6) (Real.log q2)) false (Mist.Rule.bridge_eq _ _ q26) :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q36 (Tropic.Pack.spot (Nat.pow 13 7))
                      (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q22 q37) :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q25) _ q38 :); (Tropic.Lin.finish Mist.kit q7 true q4 true (Tropic.Pack.spot (Nat.pow 13 0))
                      (Tropic.spot_intro Mist.kit q7 0 q4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 7)))) q39 0 (@Tropic.checked _ q7 _ 13 rfl rfl) q40 :) :); have q43 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                      (Tropic.Op.sub Mist.kit q2 q5)) (Tropic.Op.leSub Mist.kit q2 q5) (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q11 (Mist.Rule.bridge_lr q2 q5 false q43 q31) :);
                      have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q44 :);
                      (Tropic.Lin.finish Mist.kit q7 true q4 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                         (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) q45 0 (@Tropic.checked _ q7 _ 13 rfl rfl) q40 :)
                    exact Classical.byContradiction q47)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 _ _
                    let q2 := DFunLike.coe (World.v w) (1 - 0)
                    have q3 := Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) (@Mist.Abs.one ℂ Complex.instField (World.v w))
                    let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log (Tropic.Step.one Mist.kit))
                    let q5 := DFunLike.coe (World.v w) 1
                    have q6 := Tropic.spot_intro Mist.kit ({ base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                      (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5)) fun h => Real.log q5)) }) 4 (Real.log q5) 11 rfl rfl
                    have q7 := Tropic.spot_intro Mist.kit ({ base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                      (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5)) fun h => Real.log q5)) }) 1 (Real.log (Tropic.Step.one Mist.kit)) 11 rfl rfl
                    have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q6 _ _ q7 q3)
                    have q9 := Tropic.spot_intro Mist.kit ({ base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                      (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5)) fun h => Real.log q5)) }) 3 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5)) 11 rfl rfl
                    have q10 := Tropic.spot_intro Mist.kit ({ base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                      (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5)) fun h => Real.log q5)) }) 2 (Real.log q2) 11 rfl rfl
                    have q11 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q5)
                    have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q6 _ _ q10 q11) _ q8
                    have q13 := Tropic.spot_intro Mist.kit ({ base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                      (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5)) fun h => Real.log q5)) }) 0 q4 11 rfl rfl
                    have q14 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log (Tropic.Step.one Mist.kit))
                    have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q7 _ _ q10 q14)
                    have q16 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q12)
                    have q18 := Tropic.Op.eqSub Mist.kit (DFunLike.coe (World.v w) 0) q2
                    have q21 := Tropic.Op.leSub Mist.kit q2 (Tropic.Step.one Mist.kit)
                    have q25 := Mist.Rule.eq_sign _ (Tropic.Step.zero Mist.kit) true (@Mist.Abs.zero ℂ Complex.instField (World.v w))
                    have q26 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                    have q27 := @Iff.mpr (Tropic.Good Mist.kit true true (DFunLike.coe (World.v w) 0)) (Tropic.Good Mist.kit true true (Tropic.Step.zero Mist.kit)) q25 q26
                    have q35 := fun (q1 : ¬q2 ≤ 1) => have q23 := (fun (q20 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit))) => have q22 := (@Iff.mpr (q2 ≤ 1) (Tropic.Good Mist.kit true true
                      (Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit))) q21 q20 :); (q1 q22 :) :); have q24 := (Mist.Rule.bridge_pn q2 (Tropic.Step.one Mist.kit) false q23 (@Iff.mp _ _ (@Mist.Rule.eq_sign q5 _ _
                      (@Mist.Abs.one ℂ Complex.instField (World.v w))) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))) :); have q29 := (fun (q17 : ¬DFunLike.coe (World.v w) (1 - 0) ≤ q5) => have q19 := (@Iff.mp _
                      (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit (DFunLike.coe (World.v w) 0) q2)) q18 (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1)) q17) :); (Mist.Rule.bridge_np (DFunLike.coe
                      (World.v w) 0) q2 false (Tropic.Step.of_zero _ _ false q19) q24 q27 :) :); have q30 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) (Tropic.Op.leSub Mist.kit q2 q5)
                      (Classical.byContradiction q29) :); have q31 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q9 (Mist.Rule.bridge_lr q2 q5 false q30 q24) :); have q32 := (Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 11 3))) q31 :); have q33 := (Mist.Rule.bridge_s q2 (Tropic.Step.one Mist.kit) false q23 (Tropic.Step.pos_one Mist.kit) :);
                      (Tropic.Lin.finish Mist.kit ({ base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                         (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5)) fun h => Real.log q5)) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl)
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) q32 0 (@Tropic.checked _ _ _ 11 rfl rfl) q33 :)
                    exact Classical.byContradiction q35)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 _ _
                    let q2 := DFunLike.coe (World.v w) (0 - c)
                    let q3 := DFunLike.coe (World.v w) c
                    let q4 : ℝ := Tropic.Step.one Mist.kit
                    have q5 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
                    let q6 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)
                    have q7 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 3
                      (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2))) }) 3 (Tropic.Op.sub Mist.kit (Real.log q3)
                      (Real.log q4)) 13 rfl rfl
                    have q8 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 3
                      (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2))) }) 1 (Real.log q4) 13 rfl rfl
                    have q9 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 3
                      (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2))) }) 4 (Real.log q3) 13 rfl rfl
                    have q10 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 3
                      (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2))) }) 5 (Tropic.Op.sub Mist.kit (Real.log q3)
                      (Real.log q2)) 13 rfl rfl
                    have q11 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 3
                      (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2))) }) 2 (Real.log q2) 13 rfl rfl
                    have q12 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q2)
                    have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q9 q12)
                    have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q5) _ q13
                    have q15 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 3
                      (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2))) }) 0 q6 13 rfl rfl
                    have q16 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q4)
                    have q17 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q8 _ _ q11 q16)
                    have q18 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q14)
                    have q24 := @Iff.mp (q3 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) (Tropic.Op.leSub Mist.kit q3 q4) hc
                    have q25 := @Mist.Abs.basic ℂ Complex.instField (World.v w) c
                    have q27 := fun (q23 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q3 q4 true q24 q23 (And.left q25)
                    have q28 := Tropic.Op.leSub Mist.kit q2 (DFunLike.coe (World.v w) 0)
                    have q30 := Mist.Rule.eq_sign _ (Tropic.Step.zero Mist.kit) true (@Mist.Abs.zero ℂ Complex.instField (World.v w))
                    have q31 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                    have q32 := @Iff.mpr (Tropic.Good Mist.kit true true (DFunLike.coe (World.v w) 0)) (Tropic.Good Mist.kit true true (Tropic.Step.zero Mist.kit)) q30 q31
                    have q45 := fun (q1 : ¬q2 ≤ 1) => have q22 := (fun (q20 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) => have q21 := (@Iff.mpr (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4))
                      (Tropic.Op.leSub Mist.kit q2 q4) q20 :); (q1 q21 :) :); have q35 := (fun (q19 : DFunLike.coe (World.v w) (0 - c) ≤ DFunLike.coe (World.v w) 0) => have q29 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                      (Tropic.Op.sub Mist.kit q2 (DFunLike.coe (World.v w) 0))) q28 q19 :); have q33 := (Mist.Rule.bridge_nn q2 (DFunLike.coe (World.v w) 0) true q29 q32 :); (Mist.Rule.bridge_pn q2 q4 false q22
                      (Classical.byContradiction q27) q33 :) :); have q36 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub _ _ _ _ c qi1)) q35 :); have q37 := (@Iff.mp _ (Tropic.Good Mist.kit false false
                      (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.eqSub Mist.kit q3 q2) q36 :); have q38 := (Mist.Rule.bridge_pn q2 q4 false q22 (Classical.byContradiction q27) :); have q39 := (Mist.Rule.bridge_np q3 q2 false
                      (Tropic.Step.of_zero _ _ false q37) q38 :); have q40 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q7 (Mist.Rule.bridge_lr q3 q4 false q24 q39) :); have q41 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                      (Real.log q3) (Real.log q2)) false (Mist.Rule.bridge_eq _ _ q37) :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q40 (Tropic.Pack.spot (Nat.pow 13 5))
                      (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q10 q41) :); have q43 := (Mist.Rule.bridge_s q2 q4 false q22 (Tropic.Step.pos_one Mist.kit) :);
                      (Tropic.Lin.finish Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 3 (fun h =>
                         Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2))) }) true q6 true (Tropic.Pack.spot (Nat.pow 13 0))
                         (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1)))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q42) 0 (@Tropic.checked _ _ _ 13 rfl rfl) q43 :)
                    exact Classical.byContradiction q45)
                 | (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 _ _
                    let q2 := DFunLike.coe (World.v w) (0 - 0)
                    let q3 := DFunLike.coe (World.v w) 0
                    have q6 := Tropic.Op.leSub Mist.kit q2 (Tropic.Step.one Mist.kit)
                    have q10 := Tropic.Op.leSub Mist.kit (DFunLike.coe (World.v w) c) (Tropic.Step.one Mist.kit)
                    have q11 := @Iff.mp (DFunLike.coe (World.v w) c ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (DFunLike.coe (World.v w) c) (Tropic.Step.one Mist.kit))) q10 hc
                    have q12 := @Mist.Abs.basic ℂ Complex.instField (World.v w) c
                    have q14 := fun (q9 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Mist.Rule.bridge_np (DFunLike.coe (World.v w) c) (Tropic.Step.one Mist.kit) true q11 q9 (And.left q12)
                    have q16 := Mist.Rule.eq_sign _ (Tropic.Step.zero Mist.kit) true (@Mist.Abs.zero ℂ Complex.instField (World.v w))
                    have q17 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                    have q18 := @Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true (Tropic.Step.zero Mist.kit)) q16 q17
                    have q25 := fun (q1 : ¬q2 ≤ 1) => have q8 := (fun (q5 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit))) => have q7 := (@Iff.mpr (q2 ≤ 1) (Tropic.Good Mist.kit true true
                      (Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit))) q6 q5 :); (q1 q7 :) :); have q20 := (fun (q4 : DFunLike.coe (World.v w) (0 - 0) ≤ q3) => have q15 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                      (Tropic.Op.sub Mist.kit q2 q3)) (Tropic.Op.leSub Mist.kit q2 q3) q4 :); (Mist.Rule.bridge_pn q2 (Tropic.Step.one Mist.kit) false q8 (Classical.byContradiction q14) (Mist.Rule.bridge_nn q2 q3 true q15 q18) :) :);
                      have q21 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1)) q20 :); have q22 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q2))
                      (Tropic.Op.eqSub Mist.kit q3 q2) q21 :); have q23 := (Mist.Rule.bridge_pn q2 (Tropic.Step.one Mist.kit) false q8 (Classical.byContradiction q14) :);
                      (Mist.Rule.bridge_np q3 q2 false (Tropic.Step.of_zero _ _ false q22) q23 q18 :)
                    exact Classical.byContradiction q25))

lemma coeff_binomial_mem {K : Amb} {c : ℂ} (hc : c ∈ K) (i : ι) (n : ℕ) (α : ι →₀ ℕ) :
    coeff α (binomial i n c) ∈ K := by
  classical
  rw [binomial, map_sub, coeff_X_pow, coeff_C]
  apply K.sub_mem <;> split <;> simp [hc]

end SAV.Inner
