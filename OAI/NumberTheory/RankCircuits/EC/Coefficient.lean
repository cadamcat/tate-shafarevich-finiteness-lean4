-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
import Mathlib.RingTheory.RootsOfUnity.Complex
public import OAI.NumberTheory.RankCircuits.EC.DiskMax
public import OAI.NumberTheory.RankCircuits.EC.Weierstrass

/-!
# Absolute-value estimates for Weierstrass coefficients

Exponential cost in degree, exact at standard places.
Even/odd split reduces to univariate polynomials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace World

lemma exists_count (w : World) (m : ℕ) : ∃ n : ℕ, m < n ∧ w.v (n:ℂ) = w.loss n := by
  cases w with
  | inf => exact ⟨_,m.lt_succ_self,by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1
                                       let q2 := DFunLike.coe (v (inf qi1)) (Nat.cast (Nat.succ m))
                                       let q3 : ℝ := Nat.cast (Nat.succ m)
                                       let q4 := loss (inf qi1) q3
                                       let q5 := Real.log q2
                                       let q6 := Real.log q4
                                       let q7 := Tropic.Op.sub Mist.kit q5 q6
                                       let q8 : (Tropic.Basis Mist.kit) := { base := 9, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => q6) (Tropic.fork Mist.kit 2 (fun h => q5) fun h => Real.log q3) }
                                       have q9 := Tropic.spot_intro Mist.kit q8 3 (Real.log q3) 9 rfl rfl
                                       have q10 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q8 1 q6 9 rfl rfl) _ _ q9 (Mist.Rule.eq_log _ _ (loss_inf qi1 q3))
                                       have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (@Mist.Rule.eq_log q2 q3 (@inf_nat qi1 _))) _
                                         (Tropic.Lin.rzNeg _ _ _ q10)
                                       have q12 := Tropic.Lin.radd Mist.kit q8 q7 (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.spot_intro Mist.kit q8 0 q7 9 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 9 1))
                                         (Tropic.spot_intro Mist.kit q8 1 q6 9 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro Mist.kit q8 2 q5 9 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q6)
                                       have q13 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q11)
                                       let q15 := Tropic.Op.sub Mist.kit q2 q4
                                       have q21 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q8 2 q5 9 rfl rfl) _ _ q9 (Mist.Rule.eq_log _ _ (inf_nat qi1 (Nat.succ m)))
                                       have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q10
                                       have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q8 _ q12) _ q22
                                       have q25 := fun (q20 : ¬Tropic.Good Mist.kit true true q7) => Tropic.Lin.finish Mist.kit q8 true q7 true (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.spot_intro Mist.kit q8 0 q7 9 rfl rfl)
                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))
                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))))) (Tropic.Lin.ofZero _ _ true q7 _ q23) 0 (@Tropic.checked _ q8 _ 9 rfl rfl) q20
                                       have q27 := fun (q16 : ¬Tropic.Good Mist.kit true true q15) => have q19 := (fun (q17 : Tropic.Good Mist.kit true true q4) => Mist.Rule.bridge_pn q2 q4 false q16 (@Iff.mpr _ _
                                         (@Mist.Rule.eq_sign q4 q3 _ (loss_inf qi1 q3)) (@Mist.nnonneg _)) (@Iff.mpr _ _ (@Mist.Rule.eq_sign q2 q3 _ (@inf_nat qi1 _)) (@Iff.mp _ _ (@Mist.Rule.eq_sign q4 q3 _ (loss_inf qi1 q3)) q17)) :);
                                         (Mist.Rule.bridge_s _ _ false q16 q19 (Classical.byContradiction q25) :)
                                       have q35 := fun (q1 : ¬q2 = q4) => have q30 := (fun (q14 : Tropic.Good Mist.kit true false q15) => have q28 := (Tropic.Step.sign_zero _ _ q14 (Classical.byContradiction q27) :); have q29 := (@Iff.mpr _
                                         (Tropic.Good Mist.kit false false q15) (Tropic.Op.eqSub Mist.kit q2 q4) q28 :); (q1 q29 :) :); have q33 := (fun (q31 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn q2 q4 true q30
                                         (@Iff.mpr _ _ (@Mist.Rule.eq_sign q4 q3 _ (loss_inf qi1 q3)) (@Iff.mp _ _ (@Mist.Rule.eq_sign q2 q3 _ (inf_nat qi1 (Nat.succ m))) q31)) (@Iff.mpr _ _ (@Mist.Rule.eq_sign q2 q3 _ (inf_nat qi1
                                         (Nat.succ m))) (@Mist.nnonneg _)) :); (Tropic.Lin.finish Mist.kit q8 true q7 false (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                  (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) q13 0 (@Tropic.checked _ q8 _ 9 rfl rfl) (Mist.Rule.bridge_sr q2 q4 false q30 q33) :)
                                       exact Classical.byContradiction q35)⟩
  | @fin p e =>
    obtain ⟨q,l,qpr⟩ := Nat.exists_infinite_primes (max (m+1) (p.val+1))
    exact ⟨q,by omega,(v_nat_unit ..).mpr
      (mt (Nat.prime_dvd_prime_iff_eq p.prop qpr).mp (by omega))⟩

lemma cauchy (w : World) {ι : Type*} (s : Finset ι) (p : ι → ℕ) (c : ι → ℂ)
    (inj : Set.InjOn p s) (x : ℂ) {A : ℝ}
    (h : ∀ z, w.v z = w.v x → w.v (∑ i ∈ s, c i * z^p i) ≤ A)
    {i} (hi : i ∈ s) :
    w.v (c i * x^p i) ≤ A := by
  obtain ⟨n,l,r⟩ := w.exists_count (s.sup p)
  have pos : 0 < n := by omega
  have sm {j} (hj : j ∈ s) : p j < n := lt_of_le_of_lt (Finset.le_sup (f := p) hj) l
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_,Complex.isPrimitiveRoot_exp _ pos.ne'⟩
  have vζ := w.v_of_pow pos hζ.pow_eq_one

  let F (k : ℕ) := ∑ j ∈ s, c j * x ^ p j * (ζ ^ p j / ζ ^ p i) ^ k
  have sum : ∑ k ∈ Finset.range n, F k = c i * x ^ p i * n := by
    have nz : ζ ^ p i ≠ 0 := pow_ne_zero _ (by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) true vζ
                                                have q5 := And.right (@Mist.Abs.basic ℂ Complex.instField (v w) ζ)
                                                have q8 := fun (q1 : ¬ζ ≠ 0) => have q4 := (fun (q3 : ¬ζ = 0) => q1 (Iff.mpr (Iff.refl (¬ζ = 0)) q3) :); have q6 := (Tropic.Step.of_zero Mist.kit (DFunLike.coe (v w) ζ) true (Iff.mpr q5
                                                  (Classical.byContradiction q4)) :); have q7 := (@Iff.mp (Tropic.Good Mist.kit true true (DFunLike.coe (v w) ζ)) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q2 q6 :);
                                                  (Tropic.Step.pos_one _ q7 :)
                                                exact Classical.byContradiction q8))
    unfold F
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [div_self nz]
    · intro j hj ne
      have u : ζ ^ p j / ζ ^ p i ≠ 1 := mt (div_eq_one_iff_eq nz).mp
        (mt (hζ.pow_inj (sm hj) (sm hi)) (mt (inj hj hi) ne))
      rw [geom_sum_eq u, div_pow, pow_right_comm ζ _ n,pow_right_comm ζ (p i) n,
        hζ.pow_eq_one]
      simp
  have b (k : ℕ) : w.v (F k) ≤ A := by
    have a : F k = (∑ j ∈ s, c j * (x*ζ^k)^p j) / (ζ ^ p i)^k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ ↦ by rw [div_pow,mul_pow,pow_right_comm ζ k]; ring)
    rw [a,map_div₀,map_pow,map_pow,vζ,one_pow,one_pow,div_one]
    exact h _ (by simp [vζ])
  have ub := w.v_sum (Finset.range n) F ((w.v.nonneg _).trans (b 0)) (fun k _ ↦ b k)
  rw [sum,map_mul,r,Finset.card_range,mul_comm] at ub
  exact le_of_mul_le_mul_left ub (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := loss w (Nat.cast n)
                                      have q4 := Tropic.Op.eqSub Mist.kit q2 (Tropic.Step.one Mist.kit)
                                      have q6 := Tropic.Op.eqSub ((Mist.kit : Tropic.Kit) :) ((q2 : ℝ) :) (((Nat.cast n) : ℝ) :)
                                      have q9 := Tropic.Op.ltNot ((Mist.kit : Tropic.Kit) :) (((Mist.Rule.nat 0) : ℝ) :) (((Nat.cast n) : ℝ) :)
                                      have q10 := @Mist.DiscreteLift.lt ℕ Nat.instLinearOrder Mist.liftN 0 n
                                      have q11 := Tropic.Op.leSub ((Mist.kit : Tropic.Kit) :) (((Nat.cast n) : ℝ) :) (((Mist.Rule.nat 0) : ℝ) :)
                                      have q14 := fun (q8 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (@Nat.cast Real Real.instNatCast n) (Mist.Rule.nat (nat_lit 0)))) => have q12 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                        (Tropic.Op.sub Mist.kit (@Nat.cast Real Real.instNatCast n) (Mist.Rule.nat (nat_lit 0)))) q11 q8 :); (@Iff.mp (Mist.liftN.f 0 < Mist.liftN.f n) _ q9 (Iff.mp q10 pos) q12 :)
                                      have q15 := Tropic.Step.of_zero Mist.kit (Mist.Rule.nat 0) false Mist.Rule.nat_zero
                                      have q16 := Mist.Rule.bridge_pn (Nat.cast n) (Mist.Rule.nat 0) false q14 q15
                                      have q18 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
                                      have q28 := fun (q1 : ¬0 < q2) => have q20 := (fun (q17 : ¬Tropic.Good Mist.kit true true q2) => have q19 := (@Iff.mpr (0 < q2) (¬Tropic.Good Mist.kit true true q2) q18 q17 :); (q1 q19 :) :);
                                        have q22 := (fun (q5 : q2 = Nat.cast n ∧ ¬Mist.Ultra (v w)) => have q7 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q2 (@Nat.cast Real Real.instNatCast n))) q6
                                        (And.left q5) :); (Mist.Rule.bridge_np q2 (Nat.cast n) false (Tropic.Step.of_zero _ _ false q7) q16 (Classical.byContradiction q20) :) :); have q23 := (Tropic.Op.orElim _ _ (loss_cases w
                                        (Nat.cast n)) q22 :); have q24 := (@Iff.mp (q2 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit))) q4 (And.left q23) :); have q26 := (fun
                                        (q3 : ¬Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) => Mist.Rule.bridge_np q2 (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q24) q3 (Classical.byContradiction q20) :);
                                        (Tropic.Step.pos_one _ (Classical.byContradiction q26) :)
                                      exact Classical.byContradiction q28))

end World

namespace Geo

variable (E : Geo) (w : World) {d : ℕ}

lemma v_two : 1 ≤ w.v 2 * E.slack w := by
  cases w with
  | inf => (set_option backward.isDefEq.respectTransparency false in
            rename_i qi1
            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            let q3 := DFunLike.coe (World.v (World.inf qi1)) 2
            let q4 := slack E (World.inf qi1)
            let q5 := Real.log q4
            let q6 := Tropic.Op.add Mist.kit (Real.log q3) q5
            let q7 := Tropic.Op.mul Mist.kit q3 q4
            let q8 := Real.log q7
            let q9 := Tropic.Op.sub Mist.kit q6 q8
            let q10 := Tropic.Step.one Mist.kit
            let q11 := Tropic.Op.sub Mist.kit (Real.log q10) q8
            let q12 := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q10)
            let q13 := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q10)
            let q14 : (Tropic.Basis Mist.kit) := { base := 9611492967, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h => q6))
                                                     (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q9) fun h => q8) (Tropic.fork Mist.kit 5 (fun h => q11) fun h => Real.log q10))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
              (Tropic.fork Mist.kit 7 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 9 (fun h => Mist.Rule.scale 69314 q10) fun h => q10)) (Tropic.fork Mist.kit 12
              (Tropic.fork Mist.kit 11 (fun h => q12) fun h => Mist.Rule.scale 69315 q10) (Tropic.fork Mist.kit 13 (fun h => q13) fun h => Tropic.Op.sub Mist.kit (Real.log q10) q5))) }
            have q15 := Tropic.spot_intro Mist.kit q14 0 (Real.log q3) 9611492967 rfl rfl
            have q16 := Tropic.spot_intro Mist.kit q14 1 q5 9611492967 rfl rfl
            have q17 := Tropic.spot_intro Mist.kit q14 2 q6 9611492967 rfl rfl
            have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 (@Eq.refl ℝ q6)
            have q19 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) 100000
            have q20 := Tropic.spot_intro Mist.kit q14 3 q9 9611492967 rfl rfl
            have q21 := Tropic.spot_intro Mist.kit q14 4 q8 9611492967 rfl rfl
            have q22 := Tropic.Lin.radd Mist.kit q14 q9 (Tropic.Pack.spot (Nat.pow 9611492967 3)) q20 q8 (Tropic.Pack.spot (Nat.pow 9611492967 4)) q21 q6 (Tropic.Pack.spot (Nat.pow 9611492967 2)) q17 (Tropic.Op.subRow Mist.kit q6 q8)
            have q23 := Tropic.Lin.rzTimes Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611492967 3)) (Tropic.Pack.spot (Nat.pow 9611492967 4))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 9611492967 2)))) q22 100000
            have q24 := Tropic.spot_intro Mist.kit q14 5 q11 9611492967 rfl rfl
            have q25 := Tropic.spot_intro Mist.kit q14 6 (Real.log q10) 9611492967 rfl rfl
            have q26 := Tropic.Lin.radd _ _ _ _ q24 _ _ q21 _ _ q25 (Tropic.Op.subRow Mist.kit (Real.log q10) q8)
            have q27 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611492967 5)) (Tropic.Pack.spot (Nat.pow 9611492967 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 6)))) q26
            have q28 := Tropic.spot_intro Mist.kit q14 7 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9611492967 rfl rfl
            have q29 := Tropic.spot_intro Mist.kit q14 8 (Real.log (Mist.Rule.nat 2)) 9611492967 rfl rfl
            have q30 := Mist.Rule.scale_row (Real.log (Mist.Rule.nat 2)) 100000
            have q31 := Tropic.Lin.rscale Mist.kit q14 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Tropic.Pack.spot (Nat.pow 9611492967 7)) q28 (Real.log (Mist.Rule.nat 2)) (Tropic.Pack.spot
              (Nat.pow 9611492967 8)) q29 1 100000 q30
            have q32 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9611492967 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9611492967 8)) 100000))) q31
            have q33 := Tropic.spot_intro Mist.kit q14 9 (Mist.Rule.scale 69314 q10) 9611492967 rfl rfl
            have q34 := Tropic.spot_intro Mist.kit q14 10 q10 9611492967 rfl rfl
            have q35 := Tropic.Lin.rscale Mist.kit q14 (Mist.Rule.scale 69314 q10) (Tropic.Pack.spot (Nat.pow 9611492967 9)) q33 q10 (Tropic.Pack.spot (Nat.pow 9611492967 10)) q34 1 69314 (Mist.Rule.scale_row q10 69314)
            have q36 := Tropic.Lin.rzTimes Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9611492967 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9611492967 10)) 69314))) q35 69315
            have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q27 100000) _ (Tropic.Lin.rzPlus _ _ _ q32 _ q36)
            have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q23) _ q37
            have q39 := Tropic.spot_intro Mist.kit q14 11 q12 9611492967 rfl rfl
            have q40 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q10)
            have q41 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611492967 11)) (Tropic.Pack.spot (Nat.pow 9611492967 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 7))))
              (Tropic.Lin.radd _ _ _ _ q39 _ _ q33 _ _ q28 q40)
            have q42 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q14 _ (@Tropic.Lin.rscale _ q14 _ _ (@Tropic.spot_intro _ q14 12 _ 9611492967 rfl rfl) q10 _ q34 1 69315 (@Mist.Rule.scale_row q10 69315))) 69314
            have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q41 69315) _ q42
            have q44 := Mist.Rule.eq_log _ (Mist.Rule.nat 2) (@World.inf_num qi1 _ q2)
            have q45 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.req _ _ _ _ q15 _ _ q29 q44) 100000
            have q46 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q14 14 _ 9611492967 rfl rfl) _ _ q16 _ _ q25 (Tropic.Op.subRow Mist.kit (Real.log q10) q5)
            have q47 := Tropic.Lin.rzPlus _ _ _ q45 _ (Tropic.Lin.rzTimes _ _ _ q46 100000)
            have q48 := Tropic.spot_intro Mist.kit q14 13 q13 9611492967 rfl rfl
            have q49 := Tropic.spot_intro Mist.kit q14 12 (Mist.Rule.scale 69315 q10) 9611492967 rfl rfl
            have q50 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q10)
            have q51 := Tropic.Lin.rzTimes Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611492967 13)) (Tropic.Pack.spot (Nat.pow 9611492967 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 7))))
              (Tropic.Lin.radd _ _ _ _ q48 _ _ q49 _ _ q28 q50) 69314
            have q52 := Tropic.Lin.rzPlus _ _ _ q43 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q47)
            have q53 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q52)
            have q55 := Mist.Rule.eq_sign _ (Mist.Rule.nat 2) true (@World.inf_num qi1 _ q2)
            have q57 := fun (q54 : Tropic.Good Mist.kit false false q3) => have q56 := (@Iff.mp (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true (Mist.Rule.nat 2)) q55 (Tropic.Step.of_zero Mist.kit q3 true q54) :);
              (Mist.Rule.pos_nat _ q56 :)
            have q59 := Mist.Rule.eq_sign _ (Mist.Rule.nat 2) true (World.loss_inf qi1 2)
            let q60 := World.loss (World.inf qi1) 2
            have q61 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q60 q4)) (Tropic.Op.leSub Mist.kit q60 q4) (@And.right _ _ (@slack_basic E _))
            have q64 := fun (q58 : Tropic.Good Mist.kit false false q4) => have q62 := (Mist.Rule.bridge_nn q60 q4 true q61 (Tropic.Step.of_zero Mist.kit q4 true q58) :); have q63 := (@Iff.mp (Tropic.Good Mist.kit true true q60)
              (Tropic.Good Mist.kit true true (Mist.Rule.nat 2)) q59 q62 :); (Mist.Rule.pos_nat _ q63 :)
            have q65 := Tropic.Step.prod_nz Mist.kit q3 q4 q7 rfl q57 q64
            have q66 := Tropic.Step.of_zero Mist.kit q9 true (Mist.Rule.log_mul _ _ _ rfl q65)
            have q67 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 3))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q20 q66) 100000
            have q70 := fun (q68 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.log_two_lower (Tropic.Step.sign_cover _ _ q68)
            have q71 := Tropic.Lin.ofGood Mist.kit q14 true q11 false q12 (Tropic.Pack.spot (Nat.pow 9611492967 11)) q39 (Classical.byContradiction q70)
            have q72 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9611492967 11)) q71 69315
            have q73 := Tropic.Step.sign_cover Mist.kit q13 Mist.Rule.log_two_upper
            have q74 := Tropic.Lin.ofGood Mist.kit q14 true q11 true q13 (Tropic.Pack.spot (Nat.pow 9611492967 13)) q48 q73
            have q75 := Tropic.Lin.times Mist.kit q14 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 13))) q74 69314
            have q81 := fun (q79 : ¬Tropic.Good Mist.kit true false q3) => have q80 := (@Iff.mp (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true (Mist.Rule.nat 2)) q55 (Tropic.Step.sign_cover _ _ q79) :);
              (Mist.Rule.pos_nat _ q80 :)
            have q84 := fun (q82 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q60 q4 true q61 q82 (@Iff.mpr _ _ (@Mist.Rule.eq_sign q60 _ _ (World.loss_inf qi1 2)) (@Iff.mp _ _ (@Mist.Rule.eq_sign q3 _ _
              (@World.inf_num qi1 _ q2)) (Classical.byContradiction q81)))
            have q85 := Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Classical.byContradiction q81) (Classical.byContradiction q84)
            have q86 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q4)) (Tropic.Op.leSub Mist.kit q10 q4) (@And.left _ _ (@slack_basic E _))
            have q88 := Tropic.spot_intro Mist.kit q14 14 (Tropic.Op.sub Mist.kit (Real.log q10) q5) 9611492967 rfl rfl
            have q94 := fun (q92 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit q3 q4 q7 (@Eq.refl ℝ q7) q57 q64 (Tropic.Step.sign_zero _ _ q85 q92)
            have q96 := fun (q1 : ¬1 ≤ q3 * q4) => have q78 := (fun (q76 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q7)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q10 q7) q76) :);
              have q87 := (Mist.Rule.bridge_lr q10 q4 false q86 (Mist.Rule.bridge_pn q10 q7 false q78 q85) :); have q89 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 14)))
              (Tropic.Lin.ofGood _ _ true q11 true _ _ q88 q87) 100000 :); have q90 := (Tropic.Lin.plus Mist.kit q14 true q11 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 13))) 69314) q75 (Tropic.Pack.times
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 14))) 100000) q89 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q53 _ q67) _ (Tropic.Lin.plus _ _ _ _ _ q72 _ q90) :);
              (Tropic.Lin.finish Mist.kit q14 true q11 true (Tropic.Pack.spot (Nat.pow 9611492967 5)) (@Tropic.spot_intro _ _ 5 _ 9611492967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611492967 0)) (Tropic.Pack.spot (Nat.pow 9611492967 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 9611492967 2))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611492967 3)) (Tropic.Pack.spot (Nat.pow 9611492967 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 9611492967 2)))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611492967 5)) (Tropic.Pack.spot (Nat.pow 9611492967 4)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 6))))) 100000) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9611492967 7)) 1) (Tropic.Pack.swap
                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9611492967 8)) 100000)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9611492967 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                 (Tropic.Pack.spot (Nat.pow 9611492967 10)) 69314))) 69315)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611492967 11))
                 (Tropic.Pack.spot (Nat.pow 9611492967 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 7))))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                 (Nat.pow 9611492967 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9611492967 10)) 69315)))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 9611492967 13)) (Tropic.Pack.spot (Nat.pow 9611492967 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 7)))) 69314) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 9611492967 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 8)))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611492967 14)) (Tropic.Pack.spot
                 (Nat.pow 9611492967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 6)))) 100000))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 3))) 100000)) (Tropic.Pack.plus
                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9611492967 11)) 69315) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611492967 13))) 69314) (Tropic.Pack.times (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 9611492967 14))) 100000)))) q91 99999 (@Tropic.checked _ q14 _ 9611492967 rfl rfl) (Mist.Rule.bridge_s q10 q7 false q78 q94) :)
            exact Classical.byContradiction q96)
  | @fin p e =>
    by_cases ne : p.val ≠ 2
    · have h : (World.fin e).v 2 = 1 := by
        exact_mod_cast (World.v_nat_unit e 2).mpr
          (mt (Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp ne)
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 := DFunLike.coe (World.v (World.fin e)) 2
       let q4 := slack E (World.fin e)
       let q5 := Real.log q4
       let q6 := Tropic.Op.add Mist.kit (Real.log q3) q5
       let q7 := Tropic.Op.mul Mist.kit q3 q4
       let q8 := Real.log q7
       let q9 := Tropic.Op.sub Mist.kit q6 q8
       let q10 := Tropic.Step.one Mist.kit
       let q11 := Tropic.Op.sub Mist.kit (Real.log q10) q8
       let q12 : (Tropic.Basis Mist.kit) := { base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 2 (fun h => q6) fun h => q9))
                                                (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q8) fun h => q11) (Tropic.fork Mist.kit 6 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q10) q5)) }
       have q13 := Tropic.spot_intro Mist.kit q12 0 (Real.log q3) 19 rfl rfl
       have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 2 q6 19 rfl rfl) (@Eq.refl ℝ q6)
       have q15 := Tropic.Lin.radd Mist.kit q12 q9 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro Mist.kit q12 3 q9 19 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro Mist.kit q12 4 q8 19 rfl rfl) q6 (Tropic.Pack.spot
         (Nat.pow 19 2)) (Tropic.spot_intro Mist.kit q12 2 q6 19 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
       have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
       have q17 := Tropic.spot_intro Mist.kit q12 6 (Real.log q10) 19 rfl rfl
       have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 5 q11 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 4 q8 19 rfl rfl) _ _ q17 (Tropic.Op.subRow Mist.kit (Real.log q10) q8)
       have q19 := Tropic.Lin.rzNeg Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) q18
       have q20 := Tropic.Lin.req _ _ _ _ q13 _ _ q17 (Mist.Rule.eq_log _ q10 h)
       have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 7 _ 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 1 q5 19 rfl rfl) _ _ q17 (Tropic.Op.subRow Mist.kit (Real.log q10) q5)
       have q22 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
       have q23 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q22)
       have q30 := fun (q28 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q10 q4 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q10 q4) (@And.left _ _ (@slack_basic E _))) q28 (@Iff.mp _ _ (@Mist.Rule.eq_sign q3 q10 _ h)
         (@And.left _ _ (@Mist.Abs.basic _ _ _ _)))
       have q31 := Tropic.Step.prod_sign _ q3 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q30)
       have q41 := Tropic.Step.of_zero Mist.kit (Real.log q10) false Real.log_one
       have q42 := Tropic.Lin.ofGood Mist.kit q12 true q11 false (Real.log q10) (Tropic.Pack.spot (Nat.pow 19 6)) q17 q41
       have q44 := Tropic.spot_intro Mist.kit q12 7 (Tropic.Op.sub Mist.kit (Real.log q10) q5) 19 rfl rfl
       have q50 := fun (q1 : ¬1 ≤ q3 * q4) => have q27 := (fun (q25 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q7)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q10 q7) q25) :); have q33 := (fun
         (q24 : Tropic.Good Mist.kit false false q3) => have q32 := (@Iff.mp (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ q10 true h) (Tropic.Step.of_zero Mist.kit q3 true q24) :);
         (Mist.Rule.bridge_pn q10 q7 false q27 q31 q32 :) :); have q36 := (fun (q34 : Tropic.Good Mist.kit false false q4) => have q35 := (Mist.Rule.bridge_nn q10 q4 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q10 q4) (@And.left _ _
         (@slack_basic E _))) (Tropic.Step.of_zero Mist.kit q4 true q34) :); (Mist.Rule.bridge_pn q10 q7 false q27 q31 q35 :) :); have q37 := (Tropic.Step.prod_nz Mist.kit q3 q4 q7 rfl q33 q36 :);
         have q38 := (Tropic.Step.of_zero Mist.kit q9 true (Mist.Rule.log_mul _ _ _ rfl q37) :); have q39 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro Mist.kit q12 3 q9 19 rfl rfl) q38 :);
         have q40 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q39 :); have q43 := (Mist.Rule.bridge_lr q10 q4 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q10 q4) (@And.left _ _ (@slack_basic E _)))
         (Mist.Rule.bridge_pn q10 q7 false q27 q31) :); have q45 := (Tropic.Lin.plus Mist.kit q12 true q11 (Tropic.Pack.spot (Nat.pow 19 6)) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))
         (Tropic.Lin.ofGood _ _ true q11 true _ _ q44 q43) :); have q48 := (fun (q46 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit q3 q4 q7 (@Eq.refl ℝ q7) q33 q36 (Tropic.Step.sign_zero _ _ q31 q46) :);
         (Tropic.Lin.finish Mist.kit q12 true q11 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro _ _ 5 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
            (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot
            (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q45) 0 (@Tropic.checked _ q12 _ 19 rfl rfl) (Mist.Rule.bridge_s q10 q7 false q27 q48) :)
       exact Classical.byContradiction q50)
    · have np := not_not.mp ne
      have bad : ¬ E.Good p := fun h ↦ by have := h.1; omega
      have v : (World.fin e).v 2 = (2:ℝ)⁻¹ := by simpa [np] using World.v_p e
      rw [E.slack_fin, if_neg bad]
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 := DFunLike.coe (World.v (World.fin e)) 2
       let q4 : ℝ := Tropic.Op.sup Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast E.Cgeo)
       let q5 : ℝ := Tropic.Op.mul Mist.kit q3 q4
       let q6 := Real.log q5
       let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) q6
       have q8 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log (Mist.Rule.nat 2))) fun h => Real.log
                                                  (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Real.log q4) (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))))
                                                  (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) (Tropic.fork Mist.kit 6 (fun h => q6) fun h => q7))
         (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 9 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) fun h => Tropic.Step.zero Mist.kit))) }) 3 (Real.log q3) 23 rfl rfl
       have q9 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log (Mist.Rule.nat 2))) fun h => Real.log
                                                  (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Real.log q4) (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))))
                                                  (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) (Tropic.fork Mist.kit 6 (fun h => q6) fun h => q7))
         (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 9 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) fun h => Tropic.Step.zero Mist.kit))) }) 2 (Real.log q4) 23 rfl rfl
       have q10 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log (Mist.Rule.nat 2))) fun h => Real.log
                                                   (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Real.log q4) (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))))
                                                   (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) (Tropic.fork Mist.kit 6 (fun h => q6) fun h => q7))
         (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 9 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) fun h => Tropic.Step.zero Mist.kit))) }) 4 (Tropic.Op.add Mist.kit
         (Real.log q3) (Real.log q4)) 23 rfl rfl
       have q11 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))
       have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q11)
       have q13 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log (Mist.Rule.nat 2))) fun h => Real.log
                                                   (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Real.log q4) (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))))
                                                   (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) (Tropic.fork Mist.kit 6 (fun h => q6) fun h => q7))
         (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 9 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) fun h => Tropic.Step.zero Mist.kit))) }) 5 (Tropic.Op.sub Mist.kit
         (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) 23 rfl rfl
       have q14 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log (Mist.Rule.nat 2))) fun h => Real.log
                                                   (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Real.log q4) (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))))
                                                   (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) (Tropic.fork Mist.kit 6 (fun h => q6) fun h => q7))
         (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 9 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) fun h => Tropic.Step.zero Mist.kit))) }) 6 q6 23 rfl rfl
       have q15 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6
       have q16 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q10 q15)
       have q17 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log (Mist.Rule.nat 2))
       have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) _ _ q9 q17
       have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q16
       have q20 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) q6
       have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 q7 23 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro _ _ 8 _ 23 rfl rfl) q20
       have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 _ 23 rfl rfl) (@Mist.Rule.log_inv _)) _
         (@Tropic.Lin.req _ _ _ _ q8 _ _ (@Tropic.spot_intro _ _ 9 _ 23 rfl rfl) (@Mist.Rule.eq_log q3 _ v))
       have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q22
       have q24 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q23)
       have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
       have q26 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log (Mist.Rule.nat 2))) fun h => Real.log
                                                   (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Real.log q4) (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))))
                                                   (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) (Tropic.fork Mist.kit 6 (fun h => q6) fun h => q7))
         (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 9 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) fun h => Tropic.Step.zero Mist.kit))) }) 10
         (Tropic.Step.zero Mist.kit) 23 rfl rfl
       have q27 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q26 q25)
       have q28 := Tropic.Op.maxX ((Mist.kit : Tropic.Kit) :) (((Mist.Rule.nat 2) : ℝ) :) (((Nat.cast E.Cgeo) : ℝ) :)
       have q30 := Tropic.Step.inv_good Mist.kit (Mist.Rule.nat 2) (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)) rfl false false
       have q31 := Mist.Rule.eq_sign _ (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)) false v
       have q32 := @Iff.mp (Tropic.Good Mist.kit true false q3) (Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) q31 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
       have q33 := Tropic.Step.inv_good Mist.kit (Mist.Rule.nat 2) (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)) rfl true true
       have q36 := fun (q29 : Tropic.Good Mist.kit true true (Mist.Rule.nat 2)) => have q34 := (Iff.mp q30 (Tropic.Step.sign_zero _ _ q32 (Iff.mpr q33 q29)) :); have q35 := (Tropic.Step.of_zero Mist.kit (Real.log (Mist.Rule.nat 2)) true
         (Mist.Rule.log_z _ q34) :); (Mist.Rule.log_pos_nat _ q35 :)
       have q37 := Mist.Rule.bridge_l q4 (Mist.Rule.nat 2) false q28 q36
       have q38 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log (Mist.Rule.nat 2))) fun h => Real.log
                                                   (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Real.log q4) (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))))
                                                   (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) (Tropic.fork Mist.kit 6 (fun h => q6) fun h => q7))
         (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 9 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) fun h => Tropic.Step.zero Mist.kit))) }) 0 (Tropic.Op.sub Mist.kit
         (Real.log q4) (Real.log (Mist.Rule.nat 2))) 23 rfl rfl
       have q40 := Mist.Rule.eq_sign _ (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)) true v
       have q44 := fun (q39 : Tropic.Good Mist.kit false false q3) => have q41 := (@Iff.mp (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) q40
         (Tropic.Step.of_zero Mist.kit q3 true q39) :); have q42 := (Mist.Rule.log_z _ (Iff.mp q30 (Tropic.Step.sign_zero _ _ q32 q41)) :); have q43 := (Tropic.Step.of_zero Mist.kit (Real.log (Mist.Rule.nat 2)) true q42 :);
         (Mist.Rule.log_pos_nat _ q43 :)
       have q47 := fun (q45 : Tropic.Good Mist.kit false false q4) => Mist.Rule.bridge_np q4 (Mist.Rule.nat 2) false q28 q36 (Tropic.Step.of_zero Mist.kit q4 true q45)
       have q48 := Tropic.Step.prod_nz Mist.kit q3 q4 q5 rfl q44 q47
       have q49 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) true (Mist.Rule.log_mul _ _ _ rfl q48)
       have q50 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
       have q51 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log (Mist.Rule.nat 2))) fun h => Real.log
                                                   (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Real.log q4) (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))))
                                                   (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) (Tropic.fork Mist.kit 6 (fun h => q6) fun h => q7))
         (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 9 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) fun h => Tropic.Step.zero Mist.kit))) }) 8 (Real.log
         (Tropic.Step.one Mist.kit)) 23 rfl rfl
       have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q13 q49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q51 q50)
       have q53 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Lin.ofGood _ _ true q7 false _ _ q38 q37) _ q52
       have q55 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q5
       have q59 := Tropic.Op.maxY ((Mist.kit : Tropic.Kit) :) (((Mist.Rule.nat 2) : ℝ) :) (((Nat.cast E.Cgeo) : ℝ) :)
       have q60 := Mist.Rule.bridge_nn q4 (Nat.cast E.Cgeo) false q59 (Mist.nnonneg E.Cgeo)
       have q61 := Tropic.Step.prod_sign Mist.kit q3 q4 q5 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q60
       have q63 := fun (q58 : Tropic.Good Mist.kit true true q5) => Tropic.Step.prod_nz Mist.kit q3 q4 q5 rfl q44 q47 (Tropic.Step.sign_zero _ _ q61 q58)
       have q66 := fun (q1 : ¬1 ≤ q3 * max 2 (Nat.cast E.Cgeo)) => have q57 := (fun (q54 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q5)) => have q56 := (@Iff.mpr (1 ≤ q3 * max 2 (Nat.cast E.Cgeo))
         (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q5)) q55 q54 :); (q1 q56 :) :); have q64 := (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) q5 false q57 q63 :);
         (Tropic.Lin.finish Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log (Mist.Rule.nat 2))) fun h => Real.log
                                          (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Real.log q4) (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))))
                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) (Tropic.fork Mist.kit 6 (fun h => q6) fun h => q7))
            (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 9 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) fun h => Tropic.Step.zero Mist.kit))) }) true q7 true
            (Tropic.Pack.spot (Nat.pow 23 7)) (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
            (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
            (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q53) 0 (@Tropic.checked _ _ _ 23 rfl rfl) q64 :)
       exact Classical.byContradiction q66)

section


set_option maxHeartbeats 4000000 in
lemma y_big {P} (h : E.slack w ^ 4 < w.v (E.T.x P)) : 1 ≤ w.v (E.T.y P) := by
  have np : P ≠ 0 := by rintro rfl; rw [Theta.x_zero] at h; (set_option backward.isDefEq.respectTransparency false in
                                                             let q3 := DFunLike.coe (World.v w) 0
                                                             let q4 := Tropic.Op.pow Mist.kit (slack E w) 4
                                                             have q6 := fun (q2 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) => Iff.mp (Tropic.Op.ltNot Mist.kit q4 q3) h (@Iff.mpr _ _ (@Tropic.Op.leSub _ q3 q4) q2)
                                                             have q7 := Tropic.Step.pow_even Mist.kit (slack E w) q4 2 rfl
                                                             have q8 := Mist.Rule.eq_sign _ (Tropic.Step.zero Mist.kit) true (@Mist.Abs.zero ℂ Complex.instField (World.v w))
                                                             have q9 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                             have q10 := @Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true (Tropic.Step.zero Mist.kit)) q8 q9
                                                             have q11 := fun (q1 : ¬False) => Mist.Rule.bridge_pn q3 q4 false q6 q7 q10
                                                             exact Classical.byContradiction q11)
  have e : E.T.x P ^ 3 = E.T.y P ^ 2 - E.b - E.a * E.T.x P := by
    rw [show _ = _ from E.on np]; ring
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := E.T
   let q3 := DFunLike.coe (World.v w) (Theta.y q2 P)
   let q4 := slack E w
   let q5 : ℝ := Tropic.Op.pow Mist.kit q4 4
   let q6 := DFunLike.coe (World.v w) (Theta.x q2 P)
   let q7 := Real.log q6
   let q8 : ℝ := Tropic.Op.sub Mist.kit q7 (Real.log q5)
   let q9 := DFunLike.coe (World.v w) (Theta.x q2 P ^ 3)
   let q10 := Theta.y q2 P ^ 2 - Int.cast E.b
   let q11 := Int.cast E.a * Theta.x q2 P
   let q12 := DFunLike.coe (World.v w) (q10 - q11)
   let q13 := DFunLike.coe (World.v w) (Int.cast E.a)
   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q15 := World.loss w 2
   let q16 : ℝ := Tropic.Op.pow Mist.kit q6 3
   let q17 := DFunLike.coe (World.v w) q10
   let q18 := DFunLike.coe (World.v w) q11
   let q19 : ℝ := Tropic.Op.sup Mist.kit q17 q18
   let q20 := Real.log q19
   let q21 := Real.log q18
   let q22 : ℝ := Tropic.Op.mul Mist.kit q15 q19
   let q23 : ℝ := Tropic.Op.mul Mist.kit q13 q6
   let q24 : ℝ := Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q3)
   let q25 := DFunLike.coe (World.v w) (Theta.y q2 P ^ 2)
   let q26 := DFunLike.coe (World.v w) (Int.cast E.b)
   let q27 : ℝ := Tropic.Op.sup Mist.kit q25 q26
   let q28 := Real.log q27
   let q29 : ℝ := Tropic.Op.mul Mist.kit q15 q27
   let q30 : ℝ := Tropic.Op.pow Mist.kit q3 2
   let q31 := Real.log q26
   let q32 : (Tropic.Basis Mist.kit) := { base := 135, env := Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4)
                                            (Tropic.fork Mist.kit 2 (fun h => q8) fun h => q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q9) fun h => Real.log q12) (Tropic.fork Mist.kit 6 (fun h =>
                                            Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) (Tropic.fork Mist.kit 7 (fun h => Real.log q13) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q4)))))
                                            (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q4))
                                            (Tropic.fork Mist.kit 11 (fun h => Real.log q15) (Tropic.fork Mist.kit 12 (fun h => Real.log q16) fun h => Tropic.Op.sub Mist.kit q20 q21))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14
                                            (fun h => q21) fun h => q20) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q15) q20) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                            (Real.log q15) q20) (Real.log q22)) fun h => Real.log q22))))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q22)) fun h => Tropic.Op.add Mist.kit (Real.log q13) q7) (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) q7) (Real.log q23)) fun h => Real.log q23))
     (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23 (fun h => q24) fun h => Real.log q3) (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit q20 (Real.log q17)) (Tropic.fork Mist.kit 26 (fun h => Real.log q17) fun h =>
     Tropic.Op.sub Mist.kit q28 (Real.log q25))))) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q25) fun h => q28) (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.add Mist.kit
     (Real.log q15) q28) (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) q28) (Real.log q29)) fun h => Real.log q29))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 33 (fun h =>
     Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q29)) fun h => Real.log q30) (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit q28 q31) (Tropic.fork Mist.kit 36 (fun h => q31) fun h => Tropic.Op.sub Mist.kit q31
     (Real.log q4)))))) }
   have q33 := Tropic.spot_intro Mist.kit q32 0 (Real.log q5) 135 rfl rfl
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q32 2 q8 135 rfl rfl) _ _ q33 _ _ (Tropic.spot_intro Mist.kit q32 3 q7 135 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q5))
   have q35 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) 2
   have q36 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q32 _ _ (@Tropic.spot_intro _ q32 4 _ 135 rfl rfl) _ _ (@Tropic.spot_intro _ q32 5 _ 135 rfl rfl) (@Mist.Rule.eq_log q9 q12 (@congrArg _ ℝ _ _ _ e)))
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 135 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 135 rfl rfl) 1 4 (@Mist.Rule.log_pow _ 4)) 2) _
     (Tropic.Lin.rzPlus _ _ _ q35 _ q36)
   have q38 := Tropic.spot_intro Mist.kit q32 1 (Real.log q4) 135 rfl rfl
   have q39 := Tropic.spot_intro Mist.kit q32 6 (Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) 135 rfl rfl
   have q40 := Tropic.spot_intro Mist.kit q32 7 (Real.log q13) 135 rfl rfl
   have q41 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log q4)
   have q42 := Tropic.spot_intro Mist.kit q32 9 (Real.log (Tropic.Step.one Mist.kit)) 135 rfl rfl
   have q43 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q4)
   have q44 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q32 8 _ 135 rfl rfl) _ _ q38 _ _ q42 q43
   have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q39 _ _ q38 _ _ q40 q41) _ (Tropic.Lin.rzTimes _ _ _ q44 6)
   have q46 := Tropic.spot_intro Mist.kit q32 11 (Real.log q15) 135 rfl rfl
   have q47 := Tropic.Op.subRow Mist.kit (Real.log q15) (Real.log q4)
   have q48 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q32 10 _ 135 rfl rfl) _ _ q38 _ _ q46 q47
   have q49 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ q32 12 _ 135 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q32 3 q7 135 rfl rfl) _ _ (Mist.Rule.log_pow q6 3)
   have q50 := Tropic.Lin.rzPlus _ _ _ q45 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q49)
   have q51 := @Mist.Abs.pow ℂ Complex.instField (World.v w) (Theta.x q2 P) 3
   have q52 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q32 4 _ 135 rfl rfl) _ _ (@Tropic.spot_intro _ q32 12 _ 135 rfl rfl) (Mist.Rule.eq_log _ _ q51)
   have q53 := Tropic.spot_intro Mist.kit q32 14 q21 135 rfl rfl
   have q54 := Tropic.spot_intro Mist.kit q32 15 q20 135 rfl rfl
   have q55 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q32 13 _ 135 rfl rfl) _ _ q53 _ _ q54 (Tropic.Op.subRow Mist.kit q20 q21)
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q32 _ _ q46 q20 _ q54 _ _ (@Tropic.spot_intro _ q32 16 _ 135 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q32 _ (@Tropic.Lin.radd _ q32 _ _ (@Tropic.spot_intro _ q32 17 _ 135 rfl rfl) _ _
     (@Tropic.spot_intro _ q32 18 _ 135 rfl rfl) _ _ (@Tropic.spot_intro _ q32 16 _ 135 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q52 _ q55) _ q56
   have q58 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q32 q21 _ q53 _ _ (@Tropic.spot_intro _ q32 22 _ 135 rfl rfl) (@Mist.Rule.eq_log q18 q23 (@Mist.Abs.mul _ _ _ _ _)))
   have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q32 _ (@Tropic.Lin.radd _ q32 _ _ (@Tropic.spot_intro _ q32 21 _ 135 rfl rfl) _ _ (@Tropic.spot_intro _ q32 22 _ 135 rfl rfl) _ _ (@Tropic.spot_intro _ q32 20 _ 135 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q58
   have q60 := Tropic.spot_intro Mist.kit q32 19 (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q22)) 135 rfl rfl
   have q61 := Tropic.spot_intro Mist.kit q32 18 (Real.log q22) 135 rfl rfl
   have q62 := Tropic.spot_intro Mist.kit q32 5 (Real.log q12) 135 rfl rfl
   have q63 := Tropic.Op.subRow Mist.kit (Real.log q12) (Real.log q22)
   have q64 := Tropic.Lin.radd _ _ _ _ q40 _ _ (Tropic.spot_intro Mist.kit q32 3 q7 135 rfl rfl) _ _ (@Tropic.spot_intro _ q32 20 _ 135 rfl rfl) rfl
   have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q60 _ _ q61 _ _ q62 q63) _ q64
   have q66 := Tropic.Lin.rzPlus _ _ _ q57 _ (Tropic.Lin.rzPlus _ _ _ q65 _ q59)
   have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q37 _ q50) _ q66
   have q68 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
   have q69 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 135 9)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q42 q68) 6
   have q70 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q67) _ q69
   have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q32 _ (@Tropic.Lin.rscale _ q32 _ _ q33 _ _ q38 1 4 (@Mist.Rule.log_pow q4 4)) 3) _ (@Tropic.Lin.rzTimes _ q32 _ (Tropic.Lin.rzNeg _ _ _ q34) 3)
   have q73 := Tropic.Lin.rzPlus _ _ _ q72 _ (@Tropic.Lin.rzPlus _ q32 _ q36 _ (@Tropic.Lin.rzPlus _ q32 _ (@Tropic.Lin.rzTimes _ q32 _ q44 11) _ q48))
   have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q32 _ (@Tropic.Lin.radd _ q32 _ _ (@Tropic.spot_intro _ q32 17 _ 135 rfl rfl) _ _ q61 _ _ (@Tropic.spot_intro _ q32 16 _ 135 rfl rfl) (@Tropic.Op.subRow _ _ _))) _
     (Tropic.Lin.radd _ _ _ _ q60 _ _ q61 _ _ q62 q63)
   have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q32 _ _ q46 q20 _ q54 _ _ (@Tropic.spot_intro _ q32 16 _ 135 rfl rfl) rfl) _ q74
   have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q32 _ q49 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q55)) _ q75
   have q77 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q73 _ q76)
   have q78 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 135 9)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q42 q68) 11
   have q80 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
   have q84 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q4
   have q85 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q4)) q84 (And.left (slack_basic E w))
   let q91 : ℝ := Tropic.Op.sub Mist.kit q6 q5
   have q93 := fun (q90 : Tropic.Good Mist.kit true true q91) => have q92 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q91) (Tropic.Op.leSub Mist.kit q6 q5) q90 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q5 q6) h q92 :)
   have q94 := Mist.Rule.eq_sign _ _ true (@congrArg _ ℝ _ _ (DFunLike.coe (World.v w)) e)
   have q95 := Mist.Rule.bridge_nn q19 q18 false (Tropic.Op.maxY Mist.kit q17 q18) (@And.left _ _ (@Mist.Abs.basic _ _ _ q11))
   have q97 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q22)) (Tropic.Op.leSub Mist.kit q12 q22) (World.v_sub w q10 q11)
   have q102 := fun (q89 : Tropic.Good Mist.kit true true q15) => have q96 := (Tropic.Step.prod_sign Mist.kit q15 q19 q22 (@Eq.refl ℝ q22) true false q89 q95 :); have q98 := (@Iff.mpr (Tropic.Good Mist.kit true true q9)
     (Tropic.Good Mist.kit true true q12) q94 (Mist.Rule.bridge_nn q12 q22 true q97 q96) :); have q99 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true q51) q98 :);
     have q100 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q6 q16 1 rfl true) q99 :); (Mist.Rule.bridge_pn q6 q5 false q93 (Tropic.Step.pow_even Mist.kit q4 q5 2 rfl) q100 :)
   have q103 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q4)) (Tropic.Op.leSub Mist.kit q15 q4) (And.right (slack_basic E w))
   have q104 := Tropic.Lin.ofGood _ _ true q8 true _ _ (@Tropic.spot_intro _ q32 10 _ 135 rfl rfl) (Mist.Rule.bridge_lr q15 q4 false q103 q102)
   have q107 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (Int.cast E.a) (Theta.x q2 P)
   have q108 := Mist.Rule.eq_sign _ _ false (@congrArg _ ℝ _ _ (DFunLike.coe (World.v w)) e)
   have q109 := @Iff.mpr (Tropic.Good Mist.kit true false q9) (Tropic.Good Mist.kit true false q12) q108 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q110 := @Iff.mp (Tropic.Good Mist.kit true false q9) (Tropic.Good Mist.kit true false q16) (Mist.Rule.eq_sign _ _ false q51) q109
   have q111 := Iff.mp (Tropic.Step.pow_odd Mist.kit q6 q16 1 rfl false) q110
   have q112 := Mist.Rule.eq_sign _ _ true q107
   have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q32 _ (@Tropic.Lin.rscale _ q32 _ _ q33 _ _ q38 1 4 (@Mist.Rule.log_pow q4 4)) 3) _ (@Tropic.Lin.rzPlus _ q32 _ (@Tropic.Lin.rzTimes _ q32 _
     (Tropic.Lin.rzNeg _ _ _ q34) 3) _ q36)
   have q119 := Tropic.spot_intro Mist.kit q32 36 q31 135 rfl rfl
   have q120 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q32 37 _ 135 rfl rfl) _ _ q38 _ _ q119 (Tropic.Op.subRow Mist.kit q31 (Real.log q4))
   have q121 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q120 10) _ (Tropic.Lin.rzTimes _ _ _ q48 2)
   have q122 := Tropic.Lin.rzPlus _ _ _ q121 _ (@Tropic.Lin.rzPlus _ q32 _ q49 _ q52)
   have q123 := Tropic.spot_intro Mist.kit q32 25 (Tropic.Op.sub Mist.kit q20 (Real.log q17)) 135 rfl rfl
   have q124 := Tropic.spot_intro Mist.kit q32 26 (Real.log q17) 135 rfl rfl
   have q125 := Tropic.Lin.radd _ _ _ _ q123 _ _ q124 _ _ q54 (Tropic.Op.subRow Mist.kit q20 (Real.log q17))
   have q126 := Tropic.Lin.radd _ _ _ _ q46 _ _ q54 _ _ (@Tropic.spot_intro _ q32 16 _ 135 rfl rfl) rfl
   have q127 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q125 _ q126) _ q74
   have q128 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q32 _ _ (@Tropic.spot_intro _ q32 31 _ 135 rfl rfl) _ _ (@Tropic.spot_intro _ q32 32 _ 135 rfl rfl) _ _ (@Tropic.spot_intro _ q32 30 _ 135 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q129 := Tropic.spot_intro Mist.kit q32 33 (Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q29)) 135 rfl rfl
   have q130 := Tropic.spot_intro Mist.kit q32 32 (Real.log q29) 135 rfl rfl
   have q131 := Tropic.Op.subRow Mist.kit (Real.log q17) (Real.log q29)
   have q132 := Tropic.Lin.radd _ _ _ _ q129 _ _ q130 _ _ q124 q131
   have q133 := Tropic.spot_intro Mist.kit q32 29 q28 135 rfl rfl
   have q134 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q32 35 _ 135 rfl rfl) _ _ q119 _ _ q133 (Tropic.Op.subRow Mist.kit q28 q31)
   have q135 := Tropic.Lin.radd _ _ _ _ q46 _ _ q133 _ _ (@Tropic.spot_intro _ q32 30 _ 135 rfl rfl) rfl
   have q136 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q134 _ q135) _ (Tropic.Lin.rzPlus _ _ _ q128 _ q132)
   have q137 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q118 _ q122) _ (Tropic.Lin.rzPlus _ _ _ q127 _ q136)
   have q139 := Tropic.Lin.rzPlus _ _ _ q118 _ (@Tropic.Lin.rzPlus _ q32 _ (@Tropic.Lin.rzPlus _ q32 _ (@Tropic.Lin.rzTimes _ q32 _ q44 10) _ (Tropic.Lin.rzTimes _ _ _ q48 2)) _ (@Tropic.Lin.rzPlus _ q32 _ q49 _ q52))
   have q140 := Tropic.Lin.rzPlus _ _ _ q139 _ (Tropic.Lin.rzPlus _ _ _ q127 _ q136)
   have q141 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 135 9)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q42 q68) 10
   have q142 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q140) _ q141
   have q145 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 10))) q104 2
   have q153 := fun (q147 : Tropic.Good Mist.kit false false q15) => have q148 := (Tropic.Step.prod_sign Mist.kit q15 q19 q22 (@Eq.refl ℝ q22) true false (Tropic.Step.of_zero Mist.kit q15 true q147) q95 :); have q149 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q12) q94 (Mist.Rule.bridge_nn q12 q22 true q97 q148) :); have q150 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q16)
     (Mist.Rule.eq_sign _ _ true q51) q149 :); have q151 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q6 q16 1 rfl true) q150 :); (Mist.Rule.bridge_pn q6 q5 false q93 (Tropic.Step.pow_even Mist.kit q4 q5 2 rfl) q151 :)
   have q161 := fun (q155 : ¬Tropic.Good Mist.kit true false q15) => have q156 := (Tropic.Step.prod_sign Mist.kit q15 q19 q22 rfl true false (Tropic.Step.sign_cover _ _ q155) q95 :); have q157 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q12) q94 (Mist.Rule.bridge_nn q12 q22 true q97 q156) :); have q158 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q16)
     (Mist.Rule.eq_sign _ _ true q51) q157 :); have q159 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q6 q16 1 rfl true) q158 :); (Mist.Rule.bridge_pn q6 q5 false q93 (Tropic.Step.pow_even Mist.kit q4 q5 2 rfl) q159 :)
   have q167 := fun (q154 : Tropic.Good Mist.kit false false q19) => have q162 := (Tropic.Step.prod_sign _ _ _ q22 rfl _ _ (Classical.byContradiction q161) (Tropic.Step.of_zero Mist.kit q19 true q154) :); have q163 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q12) q94 (Mist.Rule.bridge_nn q12 q22 true q97 q162) :); have q164 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q16)
     (Mist.Rule.eq_sign _ _ true q51) q163 :); have q165 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q6 q16 1 rfl true) q164 :); (Mist.Rule.bridge_pn q6 q5 false q93 (Tropic.Step.pow_even Mist.kit q4 q5 2 rfl) q165 :)
   have q168 := Tropic.Step.prod_nz Mist.kit q15 q19 q22 rfl q153 q167
   have q169 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) q20) (Real.log q22)) false (Mist.Rule.log_mul _ _ _ rfl q168)
   have q170 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro _ q32 17 _ 135 rfl rfl) q169
   have q173 := fun (q171 : Tropic.Good Mist.kit true true q12) => Mist.Rule.bridge_pn q6 q5 false q93 (Tropic.Step.pow_even Mist.kit q4 q5 2 rfl) (@Iff.mp _ _ (Tropic.Step.pow_odd Mist.kit q6 q16 1 rfl true) (@Iff.mp _ _
     (Mist.Rule.eq_sign _ _ true q51) (@Iff.mpr _ _ q94 q171)))
   have q174 := Tropic.Lin.ofGood _ _ true q8 true _ _ q60 (Mist.Rule.bridge_lr q12 q22 false q97 q173)
   have q175 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 135 17)) q170 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 19))) q174
   have q179 := Tropic.spot_intro Mist.kit q32 23 q24 135 rfl rfl
   have q180 := Tropic.spot_intro Mist.kit q32 24 (Real.log q3) 135 rfl rfl
   have q181 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q3)
   have q182 := Tropic.Lin.radd _ _ _ _ q179 _ _ q180 _ _ q42 q181
   have q183 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q182) 2
   have q184 := Tropic.Lin.rzPlus _ _ _ q183 _ (@Tropic.Lin.rzTimes _ q32 _ (@Tropic.Lin.rscale _ q32 _ _ q33 _ _ q38 1 4 (@Mist.Rule.log_pow q4 4)) 3)
   have q185 := Tropic.Lin.rzPlus _ _ _ q184 _ (@Tropic.Lin.rzPlus _ q32 _ (@Tropic.Lin.rzTimes _ q32 _ (Tropic.Lin.rzNeg _ _ _ q34) 3) _ q36)
   have q186 := Tropic.Lin.rzPlus _ _ _ q185 _ (@Tropic.Lin.rzPlus _ q32 _ (@Tropic.Lin.rzPlus _ q32 _ (@Tropic.Lin.rzTimes _ q32 _ q44 10) _ (Tropic.Lin.rzTimes _ _ _ q48 2)) _ (@Tropic.Lin.rzPlus _ q32 _ q49 _
     (@Tropic.Lin.rzPlus _ q32 _ q52 _ q125)))
   have q187 := Tropic.spot_intro Mist.kit q32 27 (Tropic.Op.sub Mist.kit q28 (Real.log q25)) 135 rfl rfl
   have q188 := Tropic.spot_intro Mist.kit q32 28 (Real.log q25) 135 rfl rfl
   have q189 := Tropic.Lin.radd _ _ _ _ q187 _ _ q188 _ _ q133 (Tropic.Op.subRow Mist.kit q28 (Real.log q25))
   have q190 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q60 _ _ q61 _ _ q62 q63) _ q189
   have q191 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q32 _ _ q188 _ _ (@Tropic.spot_intro _ q32 34 _ 135 rfl rfl) (@Mist.Rule.eq_log q25 q30 (@Mist.Abs.pow _ _ _ _ _)))
   have q192 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q32 _ (@Tropic.Lin.rscale _ q32 _ _ (@Tropic.spot_intro _ q32 34 _ 135 rfl rfl) _ _ q180 1 2 (@Mist.Rule.log_pow q3 2))) _ q191
   have q193 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q32 _ q135 _ q128) _ (Tropic.Lin.rzPlus _ _ _ q132 _ q192)
   have q194 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q56 _ q190) _ q193
   have q195 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzPlus _ _ _ q186 _ q194)
   have q196 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 135 9)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q42 q68) 8
   have q199 := fun (q197 : ¬Tropic.Good Mist.kit true false q91) => have q198 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q91) (Tropic.Op.leSub Mist.kit q6 q5) (Tropic.Step.sign_cover _ _ q197) :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q5 q6) h q198 :)
   have q209 := fun (q200 : Tropic.Good Mist.kit true true q5) => have q201 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit q4 q5 2 rfl) q200 :); have q202 := (@Iff.mp (Tropic.Good Mist.kit false false q5)
     (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q5 3 rfl) q201 :); have q203 := (Mist.Rule.bridge_nn q15 q4 true q103 (Tropic.Step.of_zero Mist.kit q4 true q202) :);
     have q204 := (Tropic.Step.prod_sign Mist.kit q15 q19 q22 rfl true false q203 q95 :); have q205 := (@Iff.mpr (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q12) q94 (Mist.Rule.bridge_nn q12 q22 true q97 q204) :);
     have q206 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true q51) q205 :); have q207 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q6 q16 1 rfl true) q206 :);
     (Mist.Rule.bridge_pn q6 q5 false q93 (Tropic.Step.pow_even Mist.kit q4 q5 2 rfl) q207 :)
   have q210 := Mist.Rule.bridge_l q6 q5 false (Classical.byContradiction q199) q209
   have q211 := Tropic.Lin.ofGood _ _ true q24 false _ _ (Tropic.spot_intro Mist.kit q32 2 q8 135 rfl rfl) q210
   have q212 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 135 2)) q211 3
   have q215 := Tropic.Lin.ofGood _ _ true q24 true _ _ (@Tropic.spot_intro _ q32 10 _ 135 rfl rfl) (Mist.Rule.bridge_lr q15 q4 false q103 q102)
   have q216 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 10))) q215 2
   have q219 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro _ q32 17 _ 135 rfl rfl) q169
   have q220 := Tropic.Lin.ofGood _ _ true q24 true _ _ q60 (Mist.Rule.bridge_lr q12 q22 false q97 q173)
   have q221 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 135 17)) q219 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 19))) q220
   have q225 := World.v_sub w (Theta.y q2 P ^ 2 :) (Int.cast E.b)
   have q226 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q17 q29)) (Tropic.Op.leSub Mist.kit q17 q29) q225
   have q251 := @Mist.Abs.pow ℂ Complex.instField (World.v w) (Theta.y q2 P) 2
   have q287 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q26 q4)) (Tropic.Op.leSub Mist.kit q26 q4) (@And.right _ _ (@v_coeff E w))
   have q302 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q4)) (Tropic.Op.leSub Mist.kit q13 q4) (@And.left _ _ (@v_coeff E w))
   have q308 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q11
   have q321 := fun (q317 : Tropic.Good Mist.kit false false q6) => have q318 := (@Iff.mpr (Tropic.Good Mist.kit false false q16) (Tropic.Good Mist.kit false false q6) (Tropic.Step.pow_zero_link Mist.kit q6 q16 2 rfl) q317 :);
     have q319 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q6 q16 1 rfl true) (Tropic.Step.of_zero Mist.kit q16 true q318) :); (Mist.Rule.bridge_pn q6 q5 false q93 (Tropic.Step.pow_even Mist.kit q4 q5 2 rfl) q319 :)
   have q329 := fun (q1 : ¬1 ≤ q3) => have q82 := (fun (q79 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3)) => have q81 := (@Iff.mpr (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit
     (Tropic.Step.one Mist.kit) q3)) q80 q79 :); (q1 q81 :) :); have q83 := (Mist.Rule.bridge_pn (Tropic.Step.one Mist.kit) q3 false q82 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q86 := (Mist.Rule.bridge_lr
     (Tropic.Step.one Mist.kit) q4 false q85 q83 :); have q87 := (Tropic.Lin.ofGood _ _ true q8 true _ _ (@Tropic.spot_intro _ q32 8 _ 135 rfl rfl) q86 :); have q88 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 135 8))) q87 11 :); have q105 := (Tropic.Lin.plus _ _ _ _ _ q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 10))) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q77 _ q78) _ q105 :);
     have q144 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 8))) q87 10 :); have q213 := (Tropic.Lin.ofGood _ _ true q24 true _ _ (@Tropic.spot_intro _ q32 8 _ 135 rfl rfl) q86 :);
     have q214 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 8))) q213 10 :); have q217 := (Tropic.Lin.plus _ _ _ _ _ q212 _ (Tropic.Lin.plus _ _ _ _ _ q214 _ q216) :); have q218 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q195 _ q196) _ q217 :); have q294 := (fun (q117 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q19 q17)) => have q176 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q20
     (Real.log q17)) true (Mist.Rule.bridge_eq _ _ q117) :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 25))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q123 q176) _ q175 :);
     have q222 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 25))) (@Tropic.Lin.ofGood _ q32 _ q24 _ _ _ q123 q176) _ q221 :); have q233 := (fun (q223 : Tropic.Good Mist.kit false false q27) =>
     have q224 := (Tropic.Step.prod_sign _ _ _ q29 rfl _ _ (Classical.byContradiction q161) (Tropic.Step.of_zero Mist.kit q27 true q223) :); have q227 := (Mist.Rule.bridge_nn q19 q17 true (Tropic.Step.of_zero _ _ true q117)
     (Mist.Rule.bridge_nn q17 q29 true q226 q224) :); have q228 := (Tropic.Step.prod_sign Mist.kit q15 q19 q22 (@Eq.refl ℝ q22) false true (Classical.byContradiction q161) q227 :); have q229 := (@Iff.mpr (Tropic.Good Mist.kit true true q9)
     (Tropic.Good Mist.kit true true q12) q94 (Mist.Rule.bridge_nn q12 q22 true q97 q228) :); have q230 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true q51) q229 :);
     have q231 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q6 q16 1 rfl true) q230 :); (Mist.Rule.bridge_pn q6 q5 false q93 (Tropic.Step.pow_even Mist.kit q4 q5 2 rfl) q231 :) :);
     have q234 := (Tropic.Step.prod_nz Mist.kit q15 q27 q29 rfl q153 q233 :); have q235 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) q28) (Real.log q29)) false
     (Mist.Rule.log_mul _ _ _ rfl q234) :); have q236 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro _ q32 31 _ 135 rfl rfl) q235 :); have q244 := (fun (q237 : Tropic.Good Mist.kit true true q17) =>
     have q238 := (Mist.Rule.bridge_nn q19 q17 true (Tropic.Step.of_zero _ _ true q117) q237 :); have q239 := (Tropic.Step.prod_sign Mist.kit q15 q19 q22 (@Eq.refl ℝ q22) false true (Classical.byContradiction q161) q238 :);
     have q240 := (@Iff.mpr (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q12) q94 (Mist.Rule.bridge_nn q12 q22 true q97 q239) :); have q241 := (@Iff.mp (Tropic.Good Mist.kit true true q9)
     (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true q51) q240 :); have q242 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q6 q16 1 rfl true) q241 :); (Mist.Rule.bridge_pn q6 q5 false q93
     (Tropic.Step.pow_even Mist.kit q4 q5 2 rfl) q242 :) :); have q245 := (Tropic.Lin.ofGood _ _ true q24 true _ _ q129 (Mist.Rule.bridge_lr q17 q29 false q226 q244) :); have q246 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 135 31)) q236 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 33))) q245 :); have q266 := (fun (q178 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q27 q25)) => have q247 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit q28 (Real.log q25)) true (Mist.Rule.bridge_eq _ _ q178) :); have q248 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 27))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q187 q247) _ q246 :);
     have q249 := (Tropic.Lin.plus _ _ _ _ _ q218 _ (Tropic.Lin.plus _ _ _ _ _ q222 _ q248) :); have q263 := (fun (q250 : Tropic.Good Mist.kit true true q3) => have q252 := (Tropic.Step.sign_zero Mist.kit q3 (@And.left _ _
     (@Mist.Abs.basic _ _ _ _)) q250 :); have q253 := (@Iff.mpr (Tropic.Good Mist.kit false false q30) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q30 1 rfl) q252 :); have q254 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q30) (Mist.Rule.eq_sign _ _ true q251) (Tropic.Step.of_zero Mist.kit q30 true q253) :); have q255 := (Mist.Rule.bridge_nn q27 q25 true
     (Tropic.Step.of_zero _ _ true q178) q254 :); have q256 := (Tropic.Step.prod_sign Mist.kit q15 q27 q29 (@Eq.refl ℝ q29) false true (Classical.byContradiction q161) q255 :); have q257 := (Mist.Rule.bridge_nn q19 q17 true
     (Tropic.Step.of_zero _ _ true q117) (Mist.Rule.bridge_nn q17 q29 true q226 q256) :); have q258 := (Tropic.Step.prod_sign Mist.kit q15 q19 q22 (@Eq.refl ℝ q22) false true (Classical.byContradiction q161) q257 :); have q259 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q12) q94 (Mist.Rule.bridge_nn q12 q22 true q97 q258) :); have q260 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q16)
     (Mist.Rule.eq_sign _ _ true q51) q259 :); have q261 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q6 q16 1 rfl true) q260 :); (Mist.Rule.bridge_pn q6 q5 false q93 (Tropic.Step.pow_even Mist.kit q4 q5 2 rfl) q261 :) :);
     have q264 := (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) q3 false q82 q263 :); (Tropic.Lin.finish Mist.kit q32 true q24 true (Tropic.Pack.spot (Nat.pow 135 23)) q179 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 23)) (Tropic.Pack.spot (Nat.pow 135 24))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 135 9))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 1)) 4))) 3)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 2)) (Tropic.Pack.spot (Nat.pow 135 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 3))))) 3) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 135 8)) (Tropic.Pack.spot (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 9)))) 10) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 10)) (Tropic.Pack.spot
     (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 11)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 135 3)) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 25))
     (Tropic.Pack.spot (Nat.pow 135 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 15)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 11))
     (Tropic.Pack.spot (Nat.pow 135 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 17)) (Tropic.Pack.spot (Nat.pow 135 18)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 19)) (Tropic.Pack.spot (Nat.pow 135 18))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 135 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 27)) (Tropic.Pack.spot (Nat.pow 135 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 29)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 11)) (Tropic.Pack.spot (Nat.pow 135 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 30)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 135 31)) (Tropic.Pack.spot (Nat.pow 135 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 30)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 33))
     (Tropic.Pack.spot (Nat.pow 135 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 34)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 24)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 34)))))))))) (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 135 9)) 8)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 2)) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 8))) 10) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 135 10))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 17)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 135 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 27))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 31)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 33))))))) q249 1
     (@Tropic.checked _ q32 _ 135 rfl rfl) q264 :) :); have q267 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q25 q26 q266) :); have q268 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q28 q31) true q267 :);
     have q269 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro _ q32 35 _ 135 rfl rfl) q268 :); have q270 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro _ q32 31 _ 135 rfl rfl) q235 :);
     have q271 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q129 (Mist.Rule.bridge_lr q17 q29 false q226 q244) :); have q272 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 135 31)) q270 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 135 33))) q271 :); have q273 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 35))) q269 _ q272 :); have q276 := (fun (q138 : ¬Tropic.Good Mist.kit true false q31) =>
     have q143 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q119 (Tropic.Step.sign_cover _ _ q138) :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 36))) q143 _
     (Tropic.Lin.plus _ _ _ _ _ q144 _ q145) :); have q274 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q142 _ q146) _ (Tropic.Lin.plus _ _ _ _ _ q177 _ q273) :); (Tropic.Lin.finish Mist.kit q32 true q8 true (Tropic.Pack.spot
     (Nat.pow 135 2)) (Tropic.spot_intro Mist.kit q32 2 q8 135 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 135 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 1)) 4))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 135 2)) (Tropic.Pack.spot (Nat.pow 135 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 3))))) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 135 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 8)) (Tropic.Pack.spot (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 135 9)))) 10) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 10)) (Tropic.Pack.spot (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 11)))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 3)) 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 4)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 135 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 25)) (Tropic.Pack.spot (Nat.pow 135 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 135 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 11)) (Tropic.Pack.spot (Nat.pow 135 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 16))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 17)) (Tropic.Pack.spot (Nat.pow 135 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 16))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 135 19)) (Tropic.Pack.spot (Nat.pow 135 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 135 35)) (Tropic.Pack.spot (Nat.pow 135 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 11)) (Tropic.Pack.spot (Nat.pow 135 29)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 30))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 31)) (Tropic.Pack.spot (Nat.pow 135 32))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 135 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 33)) (Tropic.Pack.spot (Nat.pow 135 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 26)))))))) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 135 9)) 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 36))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 8))) 10) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 10))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 17)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 135 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 35))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 31)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 33))))))) q274 2
     (@Tropic.checked _ q32 _ 135 rfl rfl) (Mist.Rule.bridge_s q6 q5 false q93 q209) :) :); have q277 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q119 (Classical.byContradiction q276) :); have q278 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 135 36)) q277 9 :); have q279 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q137) _ q278 :); have q286 := (fun (q280 : Tropic.Good Mist.kit true true q26) => have q281 := (Tropic.Step.sign_zero Mist.kit q26
     (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q280 :); have q282 := (Tropic.Step.of_zero Mist.kit q31 true (Mist.Rule.log_z _ q281) :); have q283 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 36)))
     (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q119 q282) _ (Tropic.Lin.plus _ _ _ _ _ q144 _ q145) :); have q284 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q142 _ q283) _ (Tropic.Lin.plus _ _ _ _ _ q177 _ q273) :);
     (Tropic.Lin.finish Mist.kit q32 true q8 true (Tropic.Pack.spot (Nat.pow 135 2)) (Tropic.spot_intro Mist.kit q32 2 q8 135 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 1)) 4))) 3) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 2)) (Tropic.Pack.spot (Nat.pow 135 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 3))))) 3) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 135 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 8))
     (Tropic.Pack.spot (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 9)))) 10) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 10)) (Tropic.Pack.spot (Nat.pow 135 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 11)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 3)) 3)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 135 25)) (Tropic.Pack.spot (Nat.pow 135 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 11)) (Tropic.Pack.spot (Nat.pow 135 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 17)) (Tropic.Pack.spot (Nat.pow 135 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 135 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 19)) (Tropic.Pack.spot (Nat.pow 135 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 5)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 35)) (Tropic.Pack.spot (Nat.pow 135 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 29)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 135 11)) (Tropic.Pack.spot (Nat.pow 135 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 30))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 135 31)) (Tropic.Pack.spot (Nat.pow 135 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 33)) (Tropic.Pack.spot (Nat.pow 135 32)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 26)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 9)) 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 36))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 8))) 10) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 10))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 25)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 35))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 135 31)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 33))))))) q284 2 (@Tropic.checked _ q32 _ 135 rfl rfl) (Mist.Rule.bridge_s q6 q5 false q93 q209) :) :); have q288 := (Tropic.Lin.ofGood _ _ true q8 true _ _
     (@Tropic.spot_intro _ q32 37 _ 135 rfl rfl) (Mist.Rule.bridge_lr q26 q4 false q287 q286) :); have q289 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 37))) q288 10 :);
     have q290 := (Tropic.Lin.plus _ _ _ _ _ q145 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 25))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q123 q176) :); have q291 := (Tropic.Lin.plus _ _ _ _ _ q279 _
     (Tropic.Lin.plus _ _ _ _ _ q289 _ q290) :); have q292 := (Tropic.Lin.plus _ _ _ _ _ q291 _ (@Tropic.Lin.plus _ q32 _ q8 _ q175 _ q273) :); (Tropic.Lin.finish Mist.kit q32 true q8 true (Tropic.Pack.spot (Nat.pow 135 2))
     (Tropic.spot_intro Mist.kit q32 2 q8 135 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 135 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 1)) 4))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 2))
     (Tropic.Pack.spot (Nat.pow 135 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 3))))) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 5)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 37)) (Tropic.Pack.spot (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 36)))) 10)
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 10)) (Tropic.Pack.spot (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 11)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 3)) 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 135 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 25)) (Tropic.Pack.spot (Nat.pow 135 26))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 135 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 11)) (Tropic.Pack.spot (Nat.pow 135 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 16))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 17)) (Tropic.Pack.spot (Nat.pow 135 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 135 19)) (Tropic.Pack.spot (Nat.pow 135 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 35))
     (Tropic.Pack.spot (Nat.pow 135 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 11)) (Tropic.Pack.spot (Nat.pow 135 29))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 135 30))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 31)) (Tropic.Pack.spot (Nat.pow 135 32))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 135 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 33)) (Tropic.Pack.spot (Nat.pow 135 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 26)))))))) (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 135 36)) 9)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 37))) 10) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 10))) 2) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 135 25)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 135 35))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 31)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 33))))))) q292 2 (@Tropic.checked _ q32 _ 135 rfl rfl) (Mist.Rule.bridge_s q6 q5 false q93 q209) :) :);
     have q295 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q17 q18 q294) :); have q296 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q20 q21) true q295 :); have q297 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
     (@Tropic.spot_intro _ q32 13 _ 135 rfl rfl) q296 :); have q301 := (fun (q71 : Tropic.Good Mist.kit true true q13) => have q113 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ _ q71 q111 :); have q114 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q18) (Tropic.Good Mist.kit true true q23) q112 q113 :); have q115 := (Tropic.Step.sign_zero Mist.kit q18 (@And.left _ _ (@Mist.Abs.basic _ _ _ q11)) q114 :);
     have q116 := (Tropic.Step.of_zero Mist.kit q21 true (Mist.Rule.log_z _ q115) :); have q298 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 14))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q53 q116) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 135 13))) q297 :); have q299 := (Tropic.Lin.plus _ _ _ _ _ q106 _ (Tropic.Lin.plus _ _ _ _ _ q298 _ q175) :); (Tropic.Lin.finish Mist.kit q32 true q8 true (Tropic.Pack.spot (Nat.pow 135 2))
     (Tropic.spot_intro Mist.kit q32 2 q8 135 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 135 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 1)) 4))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 2)) (Tropic.Pack.spot
     (Nat.pow 135 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 3))))) 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 5)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 8)) (Tropic.Pack.spot (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 9)))) 11) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 10)) (Tropic.Pack.spot (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 135 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 3)) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 135 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 13)) (Tropic.Pack.spot (Nat.pow 135 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 11)) (Tropic.Pack.spot (Nat.pow 135 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 135 17)) (Tropic.Pack.spot (Nat.pow 135 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 19)) (Tropic.Pack.spot
     (Nat.pow 135 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 5)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 9)) 11)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 8))) 11)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 13)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 135 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 19)))))) q299 2 (@Tropic.checked _ q32 _ 135 rfl rfl) (Mist.Rule.bridge_s q6 q5 false q93 q209) :) :);
     have q303 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q39 (Mist.Rule.bridge_lr q13 q4 false q302 q301) :); have q304 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 8))) q87 6 :);
     have q305 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 6))) q303 _ q304 :); have q306 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 10))) q104 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 135 13))) q297 :); have q316 := (fun (q307 : Tropic.Good Mist.kit false false q13) => have q309 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ _ (Tropic.Step.of_zero Mist.kit q13 true q307) q111 :);
     have q310 := (@Iff.mpr (Tropic.Good Mist.kit true true q18) (Tropic.Good Mist.kit true true q23) q112 q309 :); have q311 := (Tropic.Step.sign_zero Mist.kit q18 (And.left q308) q310 :);
     have q312 := (Tropic.Step.of_zero Mist.kit q21 true (Mist.Rule.log_z _ q311) :); have q313 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 14))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q53 q312) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 135 13))) q297 :); have q314 := (Tropic.Lin.plus _ _ _ _ _ q106 _ (Tropic.Lin.plus _ _ _ _ _ q313 _ q175) :); (Tropic.Lin.finish Mist.kit q32 true q8 true (Tropic.Pack.spot (Nat.pow 135 2))
     (Tropic.spot_intro Mist.kit q32 2 q8 135 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 135 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 1)) 4))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 2)) (Tropic.Pack.spot
     (Nat.pow 135 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 3))))) 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 5)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 8)) (Tropic.Pack.spot (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 9)))) 11) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 10)) (Tropic.Pack.spot (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 135 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 3)) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 135 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 13)) (Tropic.Pack.spot (Nat.pow 135 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 11)) (Tropic.Pack.spot (Nat.pow 135 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 135 17)) (Tropic.Pack.spot (Nat.pow 135 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 19)) (Tropic.Pack.spot
     (Nat.pow 135 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 5)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 9)) 11)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 8))) 11)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 13)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 135 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 19)))))) q314 2 (@Tropic.checked _ q32 _ 135 rfl rfl) (Mist.Rule.bridge_s q6 q5 false q93 q209) :) :);
     have q322 := (Tropic.Step.prod_nz Mist.kit q13 q6 q23 rfl q316 q321 :); have q323 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) q7) (Real.log q23)) false
     (Mist.Rule.log_mul _ _ _ rfl q322) :); have q324 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro _ q32 21 _ 135 rfl rfl) q323 :); have q325 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 135 19))) q174 (Tropic.Pack.spot (Nat.pow 135 21)) q324 :); have q326 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 135 17)) q170 _ q325 :); have q327 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q70 _ q305) _ (Tropic.Lin.plus _ _ _ _ _ q306 _ q326) :); (Tropic.Lin.finish Mist.kit q32 true q8 true (Tropic.Pack.spot (Nat.pow 135 2)) (@Tropic.spot_intro _ _ 2 _ 135 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                                                                             (Tropic.Pack.spot (Nat.pow 135 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 1)) 4))) 2) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 2)) (Tropic.Pack.spot (Nat.pow 135 0)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 3))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 4)) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 135 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 6))
                                                                                             (Tropic.Pack.spot (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 7)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 135 8)) (Tropic.Pack.spot (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 9)))) 6)) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 10)) (Tropic.Pack.spot (Nat.pow 135 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 135 11)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                             (Tropic.Pack.spot (Nat.pow 135 3)) 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 135 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 13))
                                                                                             (Tropic.Pack.spot (Nat.pow 135 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 135 11)) (Tropic.Pack.spot (Nat.pow 135 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 16)))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 17)) (Tropic.Pack.spot (Nat.pow 135 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 135 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 19))
                                                                                             (Tropic.Pack.spot (Nat.pow 135 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 135 7)) (Tropic.Pack.spot (Nat.pow 135 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 20))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 21)) (Tropic.Pack.spot (Nat.pow 135 22))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 135 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 135 14)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 135 22))))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 135 9)) 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 135 6))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 8))) 6))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 13)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 135 17)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 135 19))) (Tropic.Pack.spot (Nat.pow 135 21)))))) q327 1
                                                                                             (@Tropic.checked _ q32 _ 135 rfl rfl) (Mist.Rule.bridge_s q6 q5 false q93 q209) :)
   exact Classical.byContradiction q329)

end

variable (c : Weight d → ℂ)

def probeSum (P) := ∑ i, c i * E.T.mono i P

def partSet (d k : ℕ) : Finset (Weight d) :=
  Finset.univ.filter (fun i ↦ ypow i = k)

def part (k : ℕ) (x : ℂ) := ∑ i ∈ partSet d k, c i * x ^ xpow i

lemma probe_decomp (P) :
    E.probeSum c P = part c 0 (E.T.x P) + part c 1 (E.T.x P) * E.T.y P := by
  unfold probeSum part
  rw [Finset.sum_mul]
  simp only [partSet, Finset.sum_filter,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : ypow i = 0 ∨ ypow i = 1 := by unfold ypow; omega
  rcases h with h|h <;> simp [Theta.mono,h,mul_assoc]

set_option maxHeartbeats 4000000 in
lemma part_bound (x : ℂ) (hx : E.slack w ^ 4 < w.v x) {A : ℝ}
    (h : ∀ P, E.T.x P = x → w.v (E.probeSum c P) ≤ A) (k : ℕ) (hk : k ≤ 1) :
    w.v (part c k x) ≤ E.slack w ^ 2 * A := by
  obtain ⟨P,_,rfl⟩ := E.T.x_surj x
  have a := E.probe_decomp c P
  have b := E.probe_decomp c (-P)
  rw [Theta.x_neg,Theta.y_neg] at b
  have p := h P rfl; have q := h (-P) (by simp)
  interval_cases k
  · have e : 2 * part c 0 (E.T.x P) = E.probeSum c P + E.probeSum c (-P) := by rw [a,b]; ring
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := DFunLike.coe (World.v w) (part c 0 (Theta.x E.T P))
     let qq3 := slack E w
     let qq4 : ℝ := Tropic.Op.pow Mist.kit qq3 2
     let qq5 : ℝ := Tropic.Op.mul Mist.kit qq4 A
     let qq6 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq4) (Real.log A)) (Real.log qq5)
     let qq7 : ℝ := Tropic.Op.sub Mist.kit (Real.log qq2) (Real.log qq5)
     let qq8 := DFunLike.coe (World.v w) (probeSum E c P)
     have qq9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq10 := DFunLike.coe (World.v w) (2 * part c 0 (Theta.x E.T P))
     let qq11 := DFunLike.coe (World.v w) (probeSum E c P + probeSum E c (-P))
     let qq12 := DFunLike.coe (World.v w) (probeSum E c (-P))
     let qq13 : ℝ := Tropic.Op.sup Mist.kit qq8 qq12
     let qq14 := World.loss w 2
     let qq15 : ℝ := Tropic.Op.mul Mist.kit qq14 qq13
     let qq16 := DFunLike.coe (World.v w) 2
     let qq17 : ℝ := Tropic.Op.mul Mist.kit qq16 qq3
     let qq18 : ℝ := Tropic.Op.mul Mist.kit qq16 qq2
     let qq19 : (Tropic.Basis Mist.kit) := { base := 61, env := Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log qq4) fun h => Real.log qq3)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log A) fun h => Tropic.Op.add Mist.kit (Real.log qq4) (Real.log A))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => qq6) fun h => Real.log qq5)
                                               (Tropic.fork Mist.kit 6 (fun h => qq7) fun h => Real.log qq2))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Real.log qq8)
                                               (Real.log A)) fun h => Real.log qq8) (Tropic.fork Mist.kit 10 (fun h => Real.log qq10) fun h => Real.log qq11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log qq13) (Real.log qq8)) fun h => Real.log qq13) (Tropic.fork Mist.kit 14 (fun h => Real.log qq14) fun h => Tropic.Op.add Mist.kit (Real.log qq14)
                                               (Real.log qq13))))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq14)
       (Real.log qq13)) (Real.log qq15)) fun h => Real.log qq15) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log qq11) (Real.log qq15)) fun h => Real.log qq16)) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
       Tropic.Op.add Mist.kit (Real.log qq16) (Real.log qq3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq16) (Real.log qq3)) (Real.log qq17)) (Tropic.fork Mist.kit 22 (fun h => Real.log qq17) fun h =>
       Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log qq17)))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
       (Real.log qq14) (Real.log qq3)) (Tropic.fork Mist.kit 26 (fun h => Tropic.Op.add Mist.kit (Real.log qq16) (Real.log qq2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq16) (Real.log qq2)) (Real.log qq18)))
       (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log qq18) fun h => Tropic.Op.sub Mist.kit (Real.log qq12) (Real.log A)) (Tropic.fork Mist.kit 30 (fun h => Real.log qq12) fun h => Tropic.Op.sub Mist.kit
       (Real.log qq13) (Real.log qq12))))) }
     have qq20 := Tropic.spot_intro Mist.kit qq19 0 (Real.log qq4) 61 rfl rfl
     have qq21 := Tropic.spot_intro Mist.kit qq19 1 (Real.log qq3) 61 rfl rfl
     have qq22 := Tropic.Lin.rscale _ _ _ _ qq20 _ _ qq21 _ _ (Mist.Rule.log_pow qq3 2)
     have qq23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ qq19 _ _ qq20 _ _ (@Tropic.spot_intro _ qq19 2 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ qq19 3 _ 61 rfl rfl) rfl)
     have qq24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq19 4 qq6 61 rfl rfl) _ _ (@Tropic.spot_intro _ qq19 5 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ qq19 3 _ 61 rfl rfl) (@Tropic.Op.subRow _ _ _)
     have qq25 := Tropic.spot_intro Mist.kit qq19 5 (Real.log qq5) 61 rfl rfl
     have qq26 := Tropic.spot_intro Mist.kit qq19 7 (Real.log qq2) 61 rfl rfl
     have qq27 := Tropic.Op.subRow Mist.kit (Real.log qq2) (Real.log qq5)
     have qq28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq19 6 qq7 61 rfl rfl) _ _ qq25 _ _ qq26 qq27
     have qq29 := Tropic.Lin.rzPlus _ _ _ qq24 _ (Tropic.Lin.rzNeg _ _ _ qq28)
     have qq30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq22 _ qq23) _ qq29
     have qq31 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ qq19 _ _ (@Tropic.spot_intro _ qq19 10 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ qq19 11 _ 61 rfl rfl) (@Mist.Rule.eq_log qq10 qq11 (@congrArg _ ℝ _ _ _ e)))
     have qq32 := Tropic.spot_intro Mist.kit qq19 2 (Real.log A) 61 rfl rfl
     have qq33 := Tropic.spot_intro Mist.kit qq19 9 (Real.log qq8) 61 rfl rfl
     have qq34 := Tropic.Op.subRow Mist.kit (Real.log qq8) (Real.log A)
     have qq35 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ qq19 8 _ 61 rfl rfl) _ _ qq32 _ _ qq33 qq34
     have qq36 := Tropic.spot_intro Mist.kit qq19 12 (Tropic.Op.sub Mist.kit (Real.log qq13) (Real.log qq8)) 61 rfl rfl
     have qq37 := Tropic.spot_intro Mist.kit qq19 13 (Real.log qq13) 61 rfl rfl
     have qq38 := Tropic.Op.subRow Mist.kit (Real.log qq13) (Real.log qq8)
     have qq39 := Tropic.Lin.radd _ _ _ _ qq36 _ _ qq33 _ _ qq37 qq38
     have qq40 := Tropic.spot_intro Mist.kit qq19 14 (Real.log qq14) 61 rfl rfl
     have qq41 := Tropic.Lin.radd _ _ _ _ qq40 _ _ qq37 _ _ (@Tropic.spot_intro _ qq19 15 _ 61 rfl rfl) rfl
     have qq42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq35 _ qq31) _ (Tropic.Lin.rzPlus _ _ _ qq39 _ qq41)
     have qq43 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ qq19 _ _ (@Tropic.spot_intro _ qq19 16 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ qq19 17 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ qq19 15 _ 61 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have qq44 := Tropic.spot_intro Mist.kit qq19 18 (Tropic.Op.sub Mist.kit (Real.log qq11) (Real.log qq15)) 61 rfl rfl
     have qq45 := Tropic.spot_intro Mist.kit qq19 17 (Real.log qq15) 61 rfl rfl
     have qq46 := Tropic.spot_intro Mist.kit qq19 11 (Real.log qq11) 61 rfl rfl
     have qq47 := Tropic.Op.subRow Mist.kit (Real.log qq11) (Real.log qq15)
     have qq48 := Tropic.Lin.radd _ _ _ _ qq44 _ _ qq45 _ _ qq46 qq47
     have qq49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ qq19 _ _ (@Tropic.spot_intro _ qq19 19 _ 61 rfl rfl) _ _ qq21 _ _ (@Tropic.spot_intro _ qq19 20 _ 61 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ qq19 _ (@Tropic.Lin.radd _ qq19 _ _
       (@Tropic.spot_intro _ qq19 21 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ qq19 22 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ qq19 20 _ 61 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have qq50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq43 _ qq48) _ qq49
     have qq51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ qq19 _ _ (@Tropic.spot_intro _ qq19 27 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ qq19 28 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ qq19 26 _ 61 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
       (@Tropic.Lin.req _ qq19 _ _ (@Tropic.spot_intro _ qq19 10 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ qq19 28 _ 61 rfl rfl) (@Mist.Rule.eq_log qq10 qq18 (@Mist.Abs.mul _ _ _ _ _)))
     have qq52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq19 _ (@Tropic.Lin.radd _ qq19 _ _ (@Tropic.spot_intro _ qq19 19 _ 61 rfl rfl) _ _ qq26 _ _ (@Tropic.spot_intro _ qq19 26 _ 61 rfl rfl) rfl)) _ qq51
     have qq53 := Tropic.spot_intro Mist.kit qq19 24 (Real.log (Tropic.Step.one Mist.kit)) 61 rfl rfl
     have qq54 := Tropic.spot_intro Mist.kit qq19 23 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log qq17)) 61 rfl rfl
     have qq55 := Tropic.spot_intro Mist.kit qq19 22 (Real.log qq17) 61 rfl rfl
     have qq56 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log qq17)
     have qq57 := Tropic.Lin.radd _ _ _ _ qq54 _ _ qq55 _ _ qq53 qq56
     have qq58 := Tropic.Op.subRow Mist.kit (Real.log qq14) (Real.log qq3)
     have qq59 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ qq19 25 _ 61 rfl rfl) _ _ qq21 _ _ qq40 qq58
     have qq60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq57 _ qq59) _ qq52
     have qq61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq30 _ qq42) _ (Tropic.Lin.rzPlus _ _ _ qq50 _ qq60)
     have qq65 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) qq17
     have qq66 := @Iff.mp (1 ≤ qq16 * qq3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) qq17)) qq65 (v_two E w)
     have qq68 := fun (qq62 : Tropic.Good Mist.kit false false qq4) => have qq63 := (@Iff.mp (Tropic.Good Mist.kit false false qq4) (Tropic.Good Mist.kit false false qq3) (Tropic.Step.pow_zero_link Mist.kit qq3 qq4 1 rfl) qq62 :);
       have qq64 := (Tropic.Step.prod_sign _ qq16 _ qq17 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit qq3 true qq63) :); have qq67 := (Mist.Rule.bridge_nn
       (Tropic.Step.one Mist.kit) qq17 true qq66 qq64 :); (Tropic.Step.pos_one _ qq67 :)
     have qq74 := fun (qq71 : ¬Tropic.Good Mist.kit true false qq3) => have qq72 := (Tropic.Step.prod_sign Mist.kit qq16 qq3 qq17 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ qq71) :);
       have qq73 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq17 true qq66 qq72 :); (Tropic.Step.pos_one _ qq73 :)
     have qq77 := fun (qq70 : Tropic.Good Mist.kit false false qq16) => have qq75 := (Tropic.Step.prod_sign _ _ _ qq17 rfl _ _ (Tropic.Step.of_zero Mist.kit qq16 true qq70) (Classical.byContradiction qq74) :);
       have qq76 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq17 true qq66 qq75 :); (Tropic.Step.pos_one _ qq76 :)
     have qq83 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq12 A)) (Tropic.Op.leSub Mist.kit qq12 A) q
     have qq84 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (probeSum E c (-P))
     have qq86 := fun (qq82 : ¬Tropic.Good Mist.kit true false A) => Mist.Rule.bridge_np qq12 A true qq83 qq82 (And.left qq84)
     have qq87 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit qq3 qq4 1 rfl) (Classical.byContradiction qq86)
     have qq90 := @Mist.Abs.mul ℂ Complex.instField (World.v w) 2 (part c 0 (Theta.x E.T P))
     have qq91 := Mist.Rule.eq_sign _ _ false (@congrArg _ ℝ _ _ (DFunLike.coe (World.v w)) e)
     have qq92 := @Iff.mpr (Tropic.Good Mist.kit true false qq10) (Tropic.Good Mist.kit true false qq11) qq91 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have qq93 := @Iff.mp (Tropic.Good Mist.kit true false qq10) (Tropic.Good Mist.kit true false qq18) (Mist.Rule.eq_sign _ _ false qq90) qq92
     have qq94 := Mist.Rule.eq_sign _ _ true (@congrArg _ ℝ _ _ (DFunLike.coe (World.v w)) e)
     have qq96 := Mist.Rule.bridge_nn qq13 qq12 false (Tropic.Op.maxY Mist.kit qq8 qq12) (And.left qq84)
     have qq98 := World.v_add w (probeSum E c P) (probeSum E c (-P))
     have qq99 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq11 qq15)) (Tropic.Op.leSub Mist.kit qq11 qq15) qq98
     have qq105 := Tropic.spot_intro Mist.kit qq19 29 (Tropic.Op.sub Mist.kit (Real.log qq12) (Real.log A)) 61 rfl rfl
     have qq106 := Tropic.spot_intro Mist.kit qq19 30 (Real.log qq12) 61 rfl rfl
     have qq107 := Tropic.Op.subRow Mist.kit (Real.log qq12) (Real.log A)
     have qq108 := Tropic.Lin.radd _ _ _ _ qq105 _ _ qq32 _ _ qq106 qq107
     have qq109 := Tropic.spot_intro Mist.kit qq19 31 (Tropic.Op.sub Mist.kit (Real.log qq13) (Real.log qq12)) 61 rfl rfl
     have qq110 := Tropic.Op.subRow Mist.kit (Real.log qq13) (Real.log qq12)
     have qq111 := Tropic.Lin.radd _ _ _ _ qq109 _ _ qq106 _ _ qq37 qq110
     have qq112 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq108 _ qq31) _ (Tropic.Lin.rzPlus _ _ _ qq111 _ qq41)
     have qq113 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq30 _ qq112) _ (Tropic.Lin.rzPlus _ _ _ qq50 _ qq60)
     have qq160 := fun (qq157 : Tropic.Good Mist.kit false false qq3) => have qq158 := (Tropic.Step.prod_sign _ qq16 _ qq17 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit qq3 true qq157) :);
       have qq159 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq17 true qq66 qq158 :); (Tropic.Step.pos_one _ qq159 :)
     have qq161 := Tropic.Step.prod_nz Mist.kit qq16 qq3 qq17 rfl qq77 qq160
     have qq162 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq16) (Real.log qq3)) (Real.log qq17)) false (Mist.Rule.log_mul _ _ _ rfl qq161)
     have qq163 := Tropic.Lin.ofGood _ _ _ qq7 _ _ _ (@Tropic.spot_intro _ qq19 21 _ 61 rfl rfl) qq162
     have qq164 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
     have qq165 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 61 21)) qq163 (Tropic.Pack.spot (Nat.pow 61 24)) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq53 qq164)
     have qq173 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq14 qq3)) (Tropic.Op.leSub Mist.kit qq14 qq3) (And.right (slack_basic E w))
     have qq175 := Tropic.spot_intro Mist.kit qq19 27 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq16) (Real.log qq2)) (Real.log qq18)) 61 rfl rfl
     have qq179 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) qq17 false qq66 (Tropic.Step.pos_one Mist.kit)
     have qq180 := Tropic.Lin.ofGood _ _ true qq7 true _ _ qq54 qq179
     have qq189 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq8 A)) (Tropic.Op.leSub Mist.kit qq8 A) p
     have qq216 := fun (qq1 : (¬qq2 ≤ qq3 ^ 2 * A :)) => have qq81 := (fun (qq79 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq2 qq5)) => have qq80 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
       (Tropic.Op.sub Mist.kit qq2 qq5)) (Tropic.Op.leSub Mist.kit qq2 qq5) qq79 :); (qq1 qq80 :) :); have qq89 := (fun (qq78 : Tropic.Good Mist.kit false false qq2) => Mist.Rule.bridge_pn qq2 qq5 false qq81 qq87
       (Tropic.Step.of_zero Mist.kit qq2 true qq78) :); have qq103 := (fun (qq95 : ¬Tropic.Good Mist.kit true false qq14) => have qq97 := (Tropic.Step.prod_sign Mist.kit qq14 qq13 qq15 rfl true false
       (Tropic.Step.sign_cover _ _ qq95) qq96 :); have qq100 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq11) qq94 (Mist.Rule.bridge_nn qq11 qq15 true qq99 qq97) :); have qq101 := (@Iff.mp
       (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq18) (Mist.Rule.eq_sign _ _ true qq90) qq100 :); (Tropic.Step.prod_nz Mist.kit qq16 qq2 qq18 rfl qq77 qq89 (Tropic.Step.sign_zero _ _ qq93 qq101) :) :);
       have qq138 := (fun (qq133 : Tropic.Good Mist.kit false false qq14) => have qq134 := (Tropic.Step.prod_sign Mist.kit qq14 qq13 qq15 (@Eq.refl ℝ qq15) true false (Tropic.Step.of_zero Mist.kit qq14 true qq133) qq96 :);
       have qq135 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq11) qq94 (Mist.Rule.bridge_nn qq11 qq15 true qq99 qq134) :); have qq136 := (@Iff.mp (Tropic.Good Mist.kit true true qq10)
       (Tropic.Good Mist.kit true true qq18) (Mist.Rule.eq_sign _ _ true qq90) qq135 :); (Tropic.Step.prod_nz Mist.kit qq16 qq2 qq18 rfl qq77 qq89 (Tropic.Step.sign_zero _ _ qq93 qq136) :) :); have qq144 := (fun
       (qq139 : Tropic.Good Mist.kit false false qq13) => have qq140 := (Tropic.Step.prod_sign _ _ _ qq15 rfl _ _ (Classical.byContradiction qq103) (Tropic.Step.of_zero Mist.kit qq13 true qq139) :); have qq141 := (@Iff.mpr
       (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq11) qq94 (Mist.Rule.bridge_nn qq11 qq15 true qq99 qq140) :); have qq142 := (@Iff.mp (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq18)
       (Mist.Rule.eq_sign _ _ true qq90) qq141 :); (Tropic.Step.prod_nz Mist.kit qq16 qq2 qq18 rfl qq77 qq89 (Tropic.Step.sign_zero _ _ qq93 qq142) :) :); have qq145 := (Tropic.Step.prod_nz Mist.kit qq14 qq13 qq15 rfl qq138 qq144 :);
       have qq146 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq14) (Real.log qq13)) (Real.log qq15)) false (Mist.Rule.log_mul _ _ _ rfl qq145) :);
       have qq147 := (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ (@Tropic.spot_intro _ qq19 16 _ 61 rfl rfl) qq146 :); have qq155 := (fun (qq152 : Tropic.Good Mist.kit true true qq11) => have qq153 := (Tropic.Step.sign_zero _ _ qq93 (@Iff.mp _ _
       (Mist.Rule.eq_sign _ _ true qq90) (@Iff.mpr _ _ qq94 qq152)) :); (Tropic.Step.prod_nz Mist.kit qq16 qq2 qq18 rfl qq77 qq89 qq153 :) :); have qq156 := (Tropic.Lin.ofGood _ _ true qq7 true _ _ qq44
       (Mist.Rule.bridge_lr qq11 qq15 false qq99 qq155) :); have qq166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 18))) qq156 _ qq165 :); have qq172 := (fun (qq167 : Tropic.Good Mist.kit true true qq14) =>
       have qq168 := (Tropic.Step.prod_sign Mist.kit qq14 qq13 qq15 (@Eq.refl ℝ qq15) true false qq167 qq96 :); have qq169 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq11) qq94
       (Mist.Rule.bridge_nn qq11 qq15 true qq99 qq168) :); have qq170 := (@Iff.mp (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq18) (Mist.Rule.eq_sign _ _ true qq90) qq169 :);
       (Tropic.Step.prod_nz Mist.kit qq16 qq2 qq18 rfl qq77 qq89 (Tropic.Step.sign_zero _ _ qq93 qq170) :) :); have qq174 := (Tropic.Lin.ofGood _ _ true qq7 true _ _ (@Tropic.spot_intro _ qq19 25 _ 61 rfl rfl)
       (Mist.Rule.bridge_lr qq14 qq3 false qq173 qq172) :); have qq176 := (Tropic.Step.prod_nz Mist.kit qq16 qq2 qq18 rfl qq77 qq89 :); have qq177 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log qq16) (Real.log qq2)) (Real.log qq18)) true (Mist.Rule.log_mul _ _ _ rfl qq176) :); have qq178 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 25))) qq174 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 61 27))) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq175 qq177) :); have qq181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 23))) qq180 _ qq178 :); have qq187 := (fun
       (qq104 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit qq13 qq8)) => have qq116 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit qq8 qq12 qq104) :); have qq121 := (fun
       (qq114 : Tropic.Good Mist.kit false false A) => have qq115 := (Mist.Rule.bridge_nn qq12 A true qq83 (Tropic.Step.of_zero Mist.kit A true qq114) :); have qq117 := (Tropic.Step.prod_sign Mist.kit qq14 qq13 qq15
       (@Eq.refl ℝ qq15) false true (Classical.byContradiction qq103) (Mist.Rule.bridge_nn qq13 qq12 true qq116 qq115) :); have qq118 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq11) qq94
       (Mist.Rule.bridge_nn qq11 qq15 true qq99 qq117) :); have qq119 := (@Iff.mp (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq18) (Mist.Rule.eq_sign _ _ true qq90) qq118 :);
       (Tropic.Step.prod_nz Mist.kit qq16 qq2 qq18 rfl qq77 qq89 (Tropic.Step.sign_zero _ _ qq93 qq119) :) :); have qq122 := (Tropic.Step.prod_nz Mist.kit qq4 A qq5 (@Eq.refl ℝ qq5) qq68 qq121 :);
       have qq123 := (Tropic.Step.of_zero Mist.kit qq6 true (Mist.Rule.log_mul _ _ _ rfl qq122) :); have qq124 := (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ (Tropic.spot_intro Mist.kit qq19 4 qq6 61 rfl rfl) qq123 :);
       have qq125 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq7 _ qq113) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 4))) qq124 :); have qq131 := (fun (qq126 : Tropic.Good Mist.kit true true qq12) =>
       have qq127 := (Tropic.Step.prod_sign Mist.kit qq14 qq13 qq15 (@Eq.refl ℝ qq15) false true (Classical.byContradiction qq103) (Mist.Rule.bridge_nn qq13 qq12 true qq116 qq126) :); have qq128 := (@Iff.mpr
       (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq11) qq94 (Mist.Rule.bridge_nn qq11 qq15 true qq99 qq127) :); have qq129 := (@Iff.mp (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq18)
       (Mist.Rule.eq_sign _ _ true qq90) qq128 :); (Tropic.Step.prod_nz Mist.kit qq16 qq2 qq18 rfl qq77 qq89 (Tropic.Step.sign_zero _ _ qq93 qq129) :) :); have qq132 := (Tropic.Lin.ofGood _ _ true qq7 true _ _ qq105
       (Mist.Rule.bridge_lr qq12 A false qq83 qq131) :); have qq148 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit qq8 qq12 qq104) :); have qq149 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log qq13)
       (Real.log qq12)) true qq148 :); have qq150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 31))) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq109 qq149) (Tropic.Pack.spot (Nat.pow 61 16)) qq147 :);
       have qq151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 29))) qq132 _ qq150 :); have qq182 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq125 _ qq151) _
       (Tropic.Lin.plus _ _ _ _ _ qq166 _ qq181) :); have qq185 := (fun (qq183 : Tropic.Good Mist.kit true true qq5) => Tropic.Step.prod_nz Mist.kit qq4 A qq5 (@Eq.refl ℝ qq5) qq68 qq121 (Tropic.Step.sign_zero _ _ qq87 qq183) :);
       (Tropic.Lin.finish Mist.kit qq19 true qq7 true (Tropic.Pack.spot (Nat.pow 61 6)) (Tropic.spot_intro Mist.kit qq19 6 qq7 61 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 0)) (Tropic.Pack.spot (Nat.pow 61 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 4))
       (Tropic.Pack.spot (Nat.pow 61 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 6)) (Tropic.Pack.spot (Nat.pow 61 5))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 61 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 29)) (Tropic.Pack.spot (Nat.pow 61 2))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 61 30)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 61 31)) (Tropic.Pack.spot (Nat.pow 61 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 14)) (Tropic.Pack.spot (Nat.pow 61 13))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 61 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 16)) (Tropic.Pack.spot (Nat.pow 61 17)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 18)) (Tropic.Pack.spot (Nat.pow 61 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 11)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 19)) (Tropic.Pack.spot (Nat.pow 61 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 61 21)) (Tropic.Pack.spot (Nat.pow 61 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 20))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 61 23)) (Tropic.Pack.spot (Nat.pow 61 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 25)) (Tropic.Pack.spot (Nat.pow 61 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 61 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 19)) (Tropic.Pack.spot (Nat.pow 61 7))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 61 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 27)) (Tropic.Pack.spot (Nat.pow 61 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 26)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 61 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 28))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 29)))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 31))) (Tropic.Pack.spot (Nat.pow 61 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 18))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 61 21)) (Tropic.Pack.spot (Nat.pow 61 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 23))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 25))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 61 27))))))) qq182 0 (@Tropic.checked _ qq19 _ 61 rfl rfl) (Mist.Rule.bridge_s qq2 qq5 false qq81 qq185) :) :); have qq188 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq187) :);
       have qq195 := (fun (qq69 : Tropic.Good Mist.kit false false A) => have qq190 := (Mist.Rule.bridge_nn qq8 A true qq189 (Tropic.Step.of_zero Mist.kit A true qq69) :); have qq191 := (Tropic.Step.prod_sign Mist.kit qq14 qq13 qq15
       (@Eq.refl ℝ qq15) false true (Classical.byContradiction qq103) (Mist.Rule.bridge_nn qq13 qq8 true qq188 qq190) :); have qq192 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq11) qq94
       (Mist.Rule.bridge_nn qq11 qq15 true qq99 qq191) :); have qq193 := (@Iff.mp (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq18) (Mist.Rule.eq_sign _ _ true qq90) qq192 :);
       (Tropic.Step.prod_nz Mist.kit qq16 qq2 qq18 rfl qq77 qq89 (Tropic.Step.sign_zero _ _ qq93 qq193) :) :); have qq196 := (Tropic.Step.prod_nz Mist.kit qq4 A qq5 (@Eq.refl ℝ qq5) qq68 qq195 :);
       have qq197 := (Tropic.Step.of_zero Mist.kit qq6 true (Mist.Rule.log_mul _ _ _ rfl qq196) :); have qq198 := (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ (Tropic.spot_intro Mist.kit qq19 4 qq6 61 rfl rfl) qq197 :);
       have qq199 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq7 _ qq61) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 4))) qq198 :); have qq205 := (fun (qq200 : Tropic.Good Mist.kit true true qq8) =>
       have qq201 := (Tropic.Step.prod_sign Mist.kit qq14 qq13 qq15 (@Eq.refl ℝ qq15) false true (Classical.byContradiction qq103) (Mist.Rule.bridge_nn qq13 qq8 true qq188 qq200) :); have qq202 := (@Iff.mpr
       (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq11) qq94 (Mist.Rule.bridge_nn qq11 qq15 true qq99 qq201) :); have qq203 := (@Iff.mp (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq18)
       (Mist.Rule.eq_sign _ _ true qq90) qq202 :); (Tropic.Step.prod_nz Mist.kit qq16 qq2 qq18 rfl qq77 qq89 (Tropic.Step.sign_zero _ _ qq93 qq203) :) :); have qq206 := (Tropic.Lin.ofGood _ _ true qq7 true _ _
       (@Tropic.spot_intro _ qq19 8 _ 61 rfl rfl) (Mist.Rule.bridge_lr qq8 A false qq189 qq205) :); have qq207 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction qq187) :); have qq208 := (Tropic.Step.of_zero Mist.kit
       (Tropic.Op.sub Mist.kit (Real.log qq13) (Real.log qq8)) true qq207 :); have qq209 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 12))) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq36 qq208) (Tropic.Pack.spot
       (Nat.pow 61 16)) qq147 :); have qq210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 8))) qq206 _ qq209 :); have qq211 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq199 _ qq210) _
       (Tropic.Lin.plus _ _ _ _ _ qq166 _ qq181) :); have qq214 := (fun (qq212 : Tropic.Good Mist.kit true true qq5) => Tropic.Step.prod_nz Mist.kit qq4 A qq5 (@Eq.refl ℝ qq5) qq68 qq195 (Tropic.Step.sign_zero _ _ qq87 qq212) :);
       (Tropic.Lin.finish Mist.kit qq19 true qq7 true (Tropic.Pack.spot (Nat.pow 61 6)) (@Tropic.spot_intro _ _ 6 _ 61 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 61 0)) (Tropic.Pack.spot (Nat.pow 61 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 4)) (Tropic.Pack.spot
          (Nat.pow 61 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 6)) (Tropic.Pack.spot (Nat.pow 61 5))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 61 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 8)) (Tropic.Pack.spot (Nat.pow 61 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 9))))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 12))
          (Tropic.Pack.spot (Nat.pow 61 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 14)) (Tropic.Pack.spot (Nat.pow 61 13))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 61 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 16)) (Tropic.Pack.spot (Nat.pow 61 17)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 18)) (Tropic.Pack.spot (Nat.pow 61 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 11)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 19)) (Tropic.Pack.spot (Nat.pow 61 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 20)))) (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 21)) (Tropic.Pack.spot (Nat.pow 61 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 20))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 61 23)) (Tropic.Pack.spot (Nat.pow 61 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 25)) (Tropic.Pack.spot
          (Nat.pow 61 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 19)) (Tropic.Pack.spot (Nat.pow 61 7)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 27)) (Tropic.Pack.spot (Nat.pow 61 28))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 61 26)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 28))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 61 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 12))) (Tropic.Pack.spot (Nat.pow 61 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 61 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 21)) (Tropic.Pack.spot (Nat.pow 61 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 23))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 61 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 27))))))) qq211 0 (@Tropic.checked _ qq19 _ 61 rfl rfl) (Mist.Rule.bridge_s qq2 qq5 false qq81 qq214) :)
     exact Classical.byContradiction qq216)
  · have e : 2 * part c 1 (E.T.x P) * E.T.y P = E.probeSum c P - E.probeSum c (-P) := by
      rw [a,b]; ring

    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := part c 1 (Theta.x E.T P)
     let qq3 := DFunLike.coe (World.v w) qq2
     let qq4 := slack E w
     let qq5 : ℝ := Tropic.Op.pow Mist.kit qq4 2
     let qq6 : ℝ := Tropic.Op.add Mist.kit (Real.log qq5) (Real.log A)
     let qq7 : ℝ := Tropic.Op.mul Mist.kit qq5 A
     let qq8 := Real.log qq7
     let qq9 : ℝ := Tropic.Op.sub Mist.kit qq6 qq8
     let qq10 := Real.log qq3
     let qq11 : ℝ := Tropic.Op.sub Mist.kit qq10 qq8
     let qq12 := DFunLike.coe (World.v w) (probeSum E c P)
     let qq13 := Real.log qq12
     have qq14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq15 := 2 * qq2
     let qq16 := DFunLike.coe (World.v w) (qq15 * Theta.y E.T P)
     let qq17 := probeSum E c (-P)
     let qq18 := DFunLike.coe (World.v w) (probeSum E c P - qq17)
     let qq19 := Real.log qq18
     let qq20 := DFunLike.coe (World.v w) qq17
     let qq21 : ℝ := Tropic.Op.sup Mist.kit qq12 qq20
     let qq22 := Real.log qq21
     let qq23 : ℝ := Tropic.Op.sub Mist.kit qq22 qq13
     let qq24 := World.loss w 2
     let qq25 := Real.log qq24
     let qq26 : ℝ := Tropic.Op.add Mist.kit qq25 qq22
     let qq27 : ℝ := Tropic.Op.mul Mist.kit qq24 qq21
     let qq28 := Real.log qq27
     let qq29 : ℝ := Tropic.Op.sub Mist.kit qq26 qq28
     let qq30 := DFunLike.coe (World.v w) 2
     let qq31 := Real.log qq30
     let qq32 : ℝ := Tropic.Op.add Mist.kit qq31 (Real.log qq4)
     let qq33 : ℝ := Tropic.Op.mul Mist.kit qq30 qq4
     let qq34 := Real.log qq33
     let qq35 : ℝ := Tropic.Op.sub Mist.kit qq32 qq34
     let qq36 : ℝ := Tropic.Step.one Mist.kit
     let qq37 := DFunLike.coe (World.v w) (Theta.y E.T P)
     let qq38 := Real.log qq37
     let qq39 := DFunLike.coe (World.v w) qq15
     let qq40 : ℝ := Tropic.Op.mul Mist.kit qq39 qq37
     let qq41 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq39) qq38) (Real.log qq40)
     let qq42 : ℝ := Tropic.Op.mul Mist.kit qq30 qq3
     let qq43 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq31 qq10) (Real.log qq42)
     let qq44 := Real.log qq20
     let qq45 : ℝ := Tropic.Op.sub Mist.kit qq22 qq44
     let qq46 : (Tropic.Basis Mist.kit) := { base := 75, env := Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log qq5) fun h => Real.log qq4)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log A) fun h => qq6)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => qq9) fun h => qq8) (Tropic.fork Mist.kit 6 (fun h => qq11)
                                               (Tropic.fork Mist.kit 7 (fun h => qq10) fun h => Tropic.Op.sub Mist.kit qq13 (Real.log A))))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => qq13) fun h =>
                                               Real.log qq16) (Tropic.fork Mist.kit 11 (fun h => qq19) (Tropic.fork Mist.kit 12 (fun h => qq23) fun h => qq22))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => qq25) fun h =>
                                               qq26) (Tropic.fork Mist.kit 16 (fun h => qq29) (Tropic.fork Mist.kit 17 (fun h => qq28) fun h => Tropic.Op.sub Mist.kit qq19 qq28))))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 22
       (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 19 (fun h => qq31) fun h => qq32) (Tropic.fork Mist.kit 21 (fun h => qq35) fun h => qq34)) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit
       (Real.log qq36) qq34) fun h => Real.log qq36) (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log qq36) qq38) (Tropic.fork Mist.kit 26 (fun h => qq38) fun h => Tropic.Op.sub Mist.kit qq25 (Real.log qq4)))))
       (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log qq39) fun h => Tropic.Op.add Mist.kit (Real.log qq39) qq38) (Tropic.fork Mist.kit 30 (fun h => qq41) (Tropic.fork Mist.kit 31 (fun h =>
       Real.log qq40) fun h => Tropic.Op.add Mist.kit qq31 qq10))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 33 (fun h => qq43) fun h => Real.log qq42) (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit qq44 (Real.log A))
       (Tropic.fork Mist.kit 36 (fun h => qq44) fun h => qq45))))) }
     have qq47 := Tropic.spot_intro Mist.kit qq46 0 (Real.log qq5) 75 rfl rfl
     have qq48 := Tropic.spot_intro Mist.kit qq46 1 (Real.log qq4) 75 rfl rfl
     have qq49 := Tropic.Lin.rscale _ _ _ _ qq47 _ _ qq48 _ _ (Mist.Rule.log_pow qq4 2)
     have qq50 := Tropic.spot_intro Mist.kit qq46 2 (Real.log A) 75 rfl rfl
     have qq51 := Tropic.Lin.radd _ _ _ _ qq47 _ _ qq50 _ _ (Tropic.spot_intro Mist.kit qq46 3 qq6 75 rfl rfl) rfl
     have qq52 := Tropic.Lin.rzPlus _ _ _ qq49 _ (Tropic.Lin.rzNeg _ _ _ qq51)
     have qq53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq46 4 qq9 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit qq46 5 qq8 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit qq46 3 qq6 75 rfl rfl) (Tropic.Op.subRow Mist.kit qq6 qq8)
     have qq54 := Tropic.spot_intro Mist.kit qq46 6 qq11 75 rfl rfl
     have qq55 := Tropic.spot_intro Mist.kit qq46 7 qq10 75 rfl rfl
     have qq56 := Tropic.Lin.radd Mist.kit qq46 qq11 (Tropic.Pack.spot (Nat.pow 75 6)) qq54 qq8 (Tropic.Pack.spot (Nat.pow 75 5)) (Tropic.spot_intro Mist.kit qq46 5 qq8 75 rfl rfl) qq10 (Tropic.Pack.spot (Nat.pow 75 7)) qq55
       (Tropic.Op.subRow Mist.kit qq10 qq8)
     have qq57 := Tropic.Lin.rzNeg Mist.kit qq46 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 6)) (Tropic.Pack.spot (Nat.pow 75 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 7)))) qq56
     have qq58 := Tropic.spot_intro Mist.kit qq46 9 qq13 75 rfl rfl
     have qq59 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ qq46 8 _ 75 rfl rfl) _ _ qq50 _ _ qq58 (Tropic.Op.subRow Mist.kit qq13 (Real.log A))
     have qq60 := Tropic.Lin.rzPlus _ _ _ qq53 _ (Tropic.Lin.rzPlus _ _ _ qq57 _ qq59)
     have qq61 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ qq46 _ _ (@Tropic.spot_intro _ qq46 10 _ 75 rfl rfl) qq19 _ (@Tropic.spot_intro _ qq46 11 qq19 75 rfl rfl) (@Mist.Rule.eq_log qq16 qq18 (@congrArg _ ℝ _ _ _ e)))
     have qq62 := Tropic.spot_intro Mist.kit qq46 12 qq23 75 rfl rfl
     have qq63 := Tropic.spot_intro Mist.kit qq46 13 qq22 75 rfl rfl
     have qq64 := Tropic.Lin.radd Mist.kit qq46 qq23 (Tropic.Pack.spot (Nat.pow 75 12)) qq62 qq13 (Tropic.Pack.spot (Nat.pow 75 9)) qq58 qq22 (Tropic.Pack.spot (Nat.pow 75 13)) qq63 (Tropic.Op.subRow Mist.kit qq22 qq13)
     have qq65 := Tropic.Lin.rzPlus Mist.kit qq46 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))))) qq61 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 75 12)) (Tropic.Pack.spot (Nat.pow 75 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 13)))) qq64
     have qq66 := Tropic.spot_intro Mist.kit qq46 14 qq25 75 rfl rfl
     have qq67 := Tropic.spot_intro Mist.kit qq46 15 qq26 75 rfl rfl
     have qq68 := Tropic.Lin.radd _ _ _ _ qq66 _ _ qq63 _ _ qq67 rfl
     have qq69 := Tropic.spot_intro Mist.kit qq46 16 qq29 75 rfl rfl
     have qq70 := Tropic.spot_intro Mist.kit qq46 17 qq28 75 rfl rfl
     have qq71 := Tropic.Lin.radd _ _ _ _ qq69 _ _ qq70 _ _ qq67 (Tropic.Op.subRow Mist.kit qq26 qq28)
     have qq72 := Tropic.spot_intro Mist.kit qq46 11 qq19 75 rfl rfl
     have qq73 := Tropic.spot_intro Mist.kit qq46 18 (Tropic.Op.sub Mist.kit qq19 qq28) 75 rfl rfl
     have qq74 := Tropic.Lin.radd _ _ _ _ qq73 _ _ qq70 _ _ qq72 (Tropic.Op.subRow Mist.kit qq19 qq28)
     have qq75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq71) _ qq74
     have qq76 := Tropic.Lin.rzPlus _ _ _ qq65 _ (Tropic.Lin.rzPlus _ _ _ qq68 _ qq75)
     have qq77 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq52 _ qq60) _ qq76
     have qq78 := Tropic.spot_intro Mist.kit qq46 19 qq31 75 rfl rfl
     have qq79 := Tropic.spot_intro Mist.kit qq46 20 qq32 75 rfl rfl
     have qq80 := Tropic.Lin.radd _ _ _ _ qq78 _ _ qq48 _ _ qq79 rfl
     have qq81 := Tropic.spot_intro Mist.kit qq46 21 qq35 75 rfl rfl
     have qq82 := Tropic.spot_intro Mist.kit qq46 22 qq34 75 rfl rfl
     have qq83 := Tropic.Lin.radd _ _ _ _ qq81 _ _ qq82 _ _ qq79 (Tropic.Op.subRow Mist.kit qq32 qq34)
     have qq84 := Tropic.Lin.rzPlus _ _ _ qq80 _ (Tropic.Lin.rzNeg _ _ _ qq83)
     have qq85 := Tropic.spot_intro Mist.kit qq46 24 (Real.log qq36) 75 rfl rfl
     have qq86 := Tropic.spot_intro Mist.kit qq46 23 (Tropic.Op.sub Mist.kit (Real.log qq36) qq34) 75 rfl rfl
     have qq87 := Tropic.Lin.radd _ _ _ _ qq86 _ _ qq82 _ _ qq85 (Tropic.Op.subRow Mist.kit (Real.log qq36) qq34)
     have qq88 := Tropic.spot_intro Mist.kit qq46 26 qq38 75 rfl rfl
     have qq89 := Tropic.spot_intro Mist.kit qq46 25 (Tropic.Op.sub Mist.kit (Real.log qq36) qq38) 75 rfl rfl
     have qq90 := Tropic.Lin.radd _ _ _ _ qq89 _ _ qq88 _ _ qq85 (Tropic.Op.subRow Mist.kit (Real.log qq36) qq38)
     have qq91 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ qq46 27 _ 75 rfl rfl) _ _ qq48 _ _ qq66 (Tropic.Op.subRow Mist.kit qq25 (Real.log qq4))
     have qq92 := Tropic.Lin.rzPlus _ _ _ qq87 _ (Tropic.Lin.rzPlus _ _ _ qq90 _ qq91)
     have qq93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ qq46 qq41 _ (@Tropic.spot_intro _ qq46 30 qq41 75 rfl rfl) _ _ (@Tropic.spot_intro _ qq46 31 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ qq46 29 _ 75 rfl rfl)
       (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ qq46 _ _ (@Tropic.spot_intro _ qq46 10 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ qq46 31 _ 75 rfl rfl) (@Mist.Rule.eq_log qq16 qq40 (@Mist.Abs.mul _ _ _ qq15 _)))
     have qq94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq46 _ (@Tropic.Lin.radd _ qq46 _ _ (@Tropic.spot_intro _ qq46 28 _ 75 rfl rfl) qq38 _ qq88 _ _ (@Tropic.spot_intro _ qq46 29 _ 75 rfl rfl) rfl)) _ qq93
     have qq95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ qq46 qq43 _ (@Tropic.spot_intro _ qq46 33 qq43 75 rfl rfl) _ _ (@Tropic.spot_intro _ qq46 34 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ qq46 32 _ 75 rfl rfl)
       (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ qq46 _ _ (@Tropic.spot_intro _ qq46 28 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ qq46 34 _ 75 rfl rfl) (@Mist.Rule.eq_log qq39 qq42 (@Mist.Abs.mul _ _ _ _ qq2)))
     have qq96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq46 _ (@Tropic.Lin.radd _ qq46 qq31 _ qq78 qq10 _ qq55 _ _ (@Tropic.spot_intro _ qq46 32 _ 75 rfl rfl) rfl)) _ qq95
     have qq97 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq84 _ qq92) _ (Tropic.Lin.rzPlus _ _ _ qq94 _ qq96)
     have qq98 := Tropic.Lin.ofZero _ _ true qq11 _ (Tropic.Lin.rzPlus _ _ _ qq77 _ qq97)
     have qq102 := @Iff.mp (1 ≤ qq30 * qq4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq36 qq33)) (Tropic.Op.leSub Mist.kit qq36 qq33) (v_two E w)
     have qq104 := fun (qq99 : Tropic.Good Mist.kit false false qq5) => have qq100 := (@Iff.mp (Tropic.Good Mist.kit false false qq5) (Tropic.Good Mist.kit false false qq4) (Tropic.Step.pow_zero_link Mist.kit qq4 qq5 1 rfl) qq99 :);
       have qq101 := (Tropic.Step.prod_sign _ qq30 _ qq33 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit qq4 true qq100) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq36 qq33 true qq102 qq101) :)
     have qq111 := fun (qq108 : ¬Tropic.Good Mist.kit true false qq4) => have qq109 := (Tropic.Step.prod_sign Mist.kit qq30 qq4 qq33 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ qq108) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq36 qq33 true qq102 qq109) :)
     have qq114 := fun (qq107 : Tropic.Good Mist.kit false false qq30) => have qq112 := (Tropic.Step.prod_sign _ _ _ qq33 rfl _ _ (Tropic.Step.of_zero Mist.kit qq30 true qq107) (Classical.byContradiction qq111) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq36 qq33 true qq102 qq112) :)
     let qq117 : ℝ := Tropic.Op.sub Mist.kit qq3 qq7
     have qq121 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq20 A)) (Tropic.Op.leSub Mist.kit qq20 A) q
     have qq122 := @Mist.Abs.basic ℂ Complex.instField (World.v w) qq17
     have qq124 := fun (qq120 : ¬Tropic.Good Mist.kit true false A) => Mist.Rule.bridge_np qq20 A true qq121 qq120 (And.left qq122)
     have qq125 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit qq4 qq5 1 rfl) (Classical.byContradiction qq124)
     have qq128 := @Mist.Abs.mul ℂ Complex.instField (World.v w) 2 qq2
     have qq129 := @Mist.Abs.basic ℂ Complex.instField (World.v w) qq15
     have qq130 := @Iff.mp (Tropic.Good Mist.kit true false qq39) (Tropic.Good Mist.kit true false qq42) (Mist.Rule.eq_sign qq39 qq42 false qq128) (And.left qq129)
     have qq135 := @Iff.mp (1 ≤ qq37) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq36 qq37)) (Tropic.Op.leSub Mist.kit qq36 qq37) (y_big _ _ hx)
     have qq137 := fun (qq134 : Tropic.Good Mist.kit false false qq37) => have qq136 := (Mist.Rule.bridge_nn qq36 qq37 true qq135 (Tropic.Step.of_zero Mist.kit qq37 true qq134) :); (Tropic.Step.pos_one _ qq136 :)
     have qq138 := Tropic.Step.prod_sign Mist.kit qq39 qq37 qq40 rfl false false (And.left qq129) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have qq139 := @Mist.Abs.mul ℂ Complex.instField (World.v w) qq15 (Theta.y E.T P)
     have qq140 := Mist.Rule.eq_sign _ _ true (@congrArg _ ℝ _ _ (DFunLike.coe (World.v w)) e)
     have qq142 := Mist.Rule.bridge_nn qq21 qq20 false (Tropic.Op.maxY Mist.kit qq12 qq20) (And.left qq122)
     have qq144 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq18 qq27)) (Tropic.Op.leSub Mist.kit qq18 qq27) (World.v_sub w (probeSum E c P) qq17)
     have qq150 := Tropic.spot_intro Mist.kit qq46 36 qq44 75 rfl rfl
     have qq151 := Tropic.spot_intro Mist.kit qq46 35 (Tropic.Op.sub Mist.kit qq44 (Real.log A)) 75 rfl rfl
     have qq152 := Tropic.Lin.radd _ _ _ _ qq151 _ _ qq50 _ _ qq150 (Tropic.Op.subRow Mist.kit qq44 (Real.log A))
     have qq153 := Tropic.Lin.rzPlus _ _ _ qq53 _ (Tropic.Lin.rzPlus _ _ _ qq57 _ qq152)
     have qq154 := Tropic.spot_intro Mist.kit qq46 37 qq45 75 rfl rfl
     have qq155 := Tropic.Lin.radd Mist.kit qq46 qq45 (Tropic.Pack.spot (Nat.pow 75 37)) qq154 qq44 (Tropic.Pack.spot (Nat.pow 75 36)) qq150 qq22 (Tropic.Pack.spot (Nat.pow 75 13)) qq63 (Tropic.Op.subRow Mist.kit qq22 qq44)
     have qq156 := Tropic.Lin.rzPlus Mist.kit qq46 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))))) qq61 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 75 37)) (Tropic.Pack.spot (Nat.pow 75 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 13)))) qq155
     have qq157 := Tropic.Lin.rzPlus _ _ _ qq156 _ (Tropic.Lin.rzPlus _ _ _ qq68 _ qq75)
     have qq158 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq52 _ qq153) _ qq157
     have qq159 := Tropic.Lin.ofZero _ _ true qq11 _ (Tropic.Lin.rzPlus _ _ _ qq158 _ qq97)
     have qq206 := fun (qq203 : Tropic.Good Mist.kit false false qq4) => have qq204 := (Tropic.Step.prod_sign _ qq30 _ qq33 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit qq4 true qq203) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq36 qq33 true qq102 qq204) :)
     have qq207 := Tropic.Step.prod_nz Mist.kit qq30 qq4 qq33 rfl qq114 qq206
     have qq208 := Tropic.Step.of_zero Mist.kit qq35 false (Mist.Rule.log_mul _ _ _ rfl qq207)
     have qq209 := Tropic.Step.of_zero Mist.kit (Real.log qq36) false Real.log_one
     have qq210 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 24)) (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq85 qq209) 2
     have qq211 := Mist.Rule.bridge_lr qq36 qq33 false qq102 (Tropic.Step.pos_one Mist.kit)
     have qq212 := Tropic.Lin.ofGood _ _ true qq11 true _ _ qq86 qq211
     have qq213 := Tropic.Lin.plus _ _ _ _ _ qq210 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 23))) qq212
     have qq214 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq81 qq208) _ qq213
     have qq221 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq24 qq4)) (Tropic.Op.leSub Mist.kit qq24 qq4) (And.right (slack_basic E w))
     have qq223 := Mist.Rule.bridge_lr qq36 qq37 false qq135 (Tropic.Step.pos_one Mist.kit)
     have qq224 := Tropic.Lin.ofGood _ _ true qq11 true _ _ qq89 qq223
     have qq226 := Tropic.spot_intro Mist.kit qq46 30 qq41 75 rfl rfl
     have qq230 := Tropic.spot_intro Mist.kit qq46 33 qq43 75 rfl rfl
     have qq242 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq12 A)) (Tropic.Op.leSub Mist.kit qq12 A) p
     have qq268 := fun (qq1 : (¬qq3 ≤ qq4 ^ 2 * A :)) => have qq119 := (fun (qq116 : Tropic.Good Mist.kit true true qq117) => have qq118 := (@Iff.mpr _ (Tropic.Good Mist.kit true true qq117) (Tropic.Op.leSub Mist.kit qq3 qq7) qq116 :);
       (qq1 qq118 :) :); have qq127 := (fun (qq115 : Tropic.Good Mist.kit false false qq3) => Mist.Rule.bridge_pn qq3 qq7 false qq119 qq125 (Tropic.Step.of_zero Mist.kit qq3 true qq115) :); have qq133 := (fun
       (qq106 : Tropic.Good Mist.kit false false qq39) => have qq131 := (@Iff.mp (Tropic.Good Mist.kit true true qq39) (Tropic.Good Mist.kit true true qq42) (Mist.Rule.eq_sign _ _ true qq128)
       (Tropic.Step.of_zero Mist.kit qq39 true qq106) :); (Tropic.Step.prod_nz Mist.kit qq30 qq3 qq42 (@Eq.refl ℝ qq42) qq114 qq127 (Tropic.Step.sign_zero _ _ qq130 qq131) :) :); have qq148 := (fun
       (qq141 : ¬Tropic.Good Mist.kit true false qq24) => have qq143 := (Tropic.Step.prod_sign Mist.kit qq24 qq21 qq27 rfl true false (Tropic.Step.sign_cover _ _ qq141) qq142 :); have qq145 := (@Iff.mpr (Tropic.Good Mist.kit true true qq16)
       (Tropic.Good Mist.kit true true qq18) qq140 (Mist.Rule.bridge_nn qq18 qq27 true qq144 qq143) :); have qq146 := (@Iff.mp (Tropic.Good Mist.kit true true qq16) (Tropic.Good Mist.kit true true qq40)
       (Mist.Rule.eq_sign _ _ true qq139) qq145 :); (Tropic.Step.prod_nz Mist.kit qq39 qq37 qq40 rfl qq133 qq137 (Tropic.Step.sign_zero _ _ qq138 qq146) :) :); have qq186 := (fun (qq181 : Tropic.Good Mist.kit false false qq24) =>
       have qq182 := (Tropic.Step.prod_sign Mist.kit qq24 qq21 qq27 (@Eq.refl ℝ qq27) true false (Tropic.Step.of_zero Mist.kit qq24 true qq181) qq142 :); have qq183 := (@Iff.mpr (Tropic.Good Mist.kit true true qq16)
       (Tropic.Good Mist.kit true true qq18) qq140 (Mist.Rule.bridge_nn qq18 qq27 true qq144 qq182) :); have qq184 := (@Iff.mp (Tropic.Good Mist.kit true true qq16) (Tropic.Good Mist.kit true true qq40)
       (Mist.Rule.eq_sign _ _ true qq139) qq183 :); (Tropic.Step.prod_nz Mist.kit qq39 qq37 qq40 rfl qq133 qq137 (Tropic.Step.sign_zero _ _ qq138 qq184) :) :); have qq192 := (fun (qq187 : Tropic.Good Mist.kit false false qq21) =>
       have qq188 := (Tropic.Step.prod_sign _ _ _ qq27 rfl _ _ (Classical.byContradiction qq148) (Tropic.Step.of_zero Mist.kit qq21 true qq187) :); have qq189 := (@Iff.mpr (Tropic.Good Mist.kit true true qq16)
       (Tropic.Good Mist.kit true true qq18) qq140 (Mist.Rule.bridge_nn qq18 qq27 true qq144 qq188) :); have qq190 := (@Iff.mp (Tropic.Good Mist.kit true true qq16) (Tropic.Good Mist.kit true true qq40)
       (Mist.Rule.eq_sign _ _ true qq139) qq189 :); (Tropic.Step.prod_nz Mist.kit qq39 qq37 qq40 rfl qq133 qq137 (Tropic.Step.sign_zero _ _ qq138 qq190) :) :); have qq193 := (Tropic.Step.prod_nz Mist.kit qq24 qq21 qq27 rfl qq186 qq192 :);
       have qq194 := (Tropic.Step.of_zero Mist.kit qq29 false (Mist.Rule.log_mul _ _ _ rfl qq193) :); have qq198 := (fun (qq195 : Tropic.Good Mist.kit true true qq18) => have qq196 := (Tropic.Step.sign_zero _ _ qq138 (@Iff.mp _ _
       (Mist.Rule.eq_sign _ _ true qq139) (@Iff.mpr _ _ qq140 qq195)) :); (Tropic.Step.prod_nz Mist.kit qq39 qq37 qq40 rfl qq133 qq137 qq196 :) :); have qq199 := (Tropic.Lin.ofGood _ _ true qq11 true _ _ qq73
       (Mist.Rule.bridge_lr qq18 qq27 false qq144 qq198) :); have qq200 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq69 qq194) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 75 18))) qq199 :); have qq220 := (fun (qq215 : Tropic.Good Mist.kit true true qq24) => have qq216 := (Tropic.Step.prod_sign Mist.kit qq24 qq21 qq27 (@Eq.refl ℝ qq27) true false qq215 qq142 :); have qq217 := (@Iff.mpr
       (Tropic.Good Mist.kit true true qq16) (Tropic.Good Mist.kit true true qq18) qq140 (Mist.Rule.bridge_nn qq18 qq27 true qq144 qq216) :); have qq218 := (@Iff.mp (Tropic.Good Mist.kit true true qq16) (Tropic.Good Mist.kit true true qq40)
       (Mist.Rule.eq_sign _ _ true qq139) qq217 :); (Tropic.Step.prod_nz Mist.kit qq39 qq37 qq40 rfl qq133 qq137 (Tropic.Step.sign_zero _ _ qq138 qq218) :) :); have qq222 := (Tropic.Lin.ofGood _ _ true qq11 true _ _
       (@Tropic.spot_intro _ qq46 27 _ 75 rfl rfl) (Mist.Rule.bridge_lr qq24 qq4 false qq221 qq220) :); have qq225 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 25))) qq224 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 75 27))) qq222 :); have qq227 := (Tropic.Step.prod_nz Mist.kit qq39 qq37 qq40 rfl qq133 qq137 :); have qq228 := (Tropic.Step.of_zero Mist.kit qq41 true (Mist.Rule.log_mul _ _ _ rfl qq227) :);
       have qq229 := (Tropic.Lin.ofGood Mist.kit qq46 true qq11 true qq41 (Tropic.Pack.spot (Nat.pow 75 30)) qq226 qq228 :); have qq231 := (Tropic.Step.prod_nz Mist.kit qq30 qq3 qq42 rfl qq114 qq127 :);
       have qq232 := (@Tropic.Step.of_zero.{0} Mist.kit qq43 true (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ qq42) qq231) :); have qq233 := (Tropic.Lin.ofGood Mist.kit qq46 true qq11 true qq43 (Tropic.Pack.spot (Nat.pow 75 33)) qq230 qq232 :);
       have qq234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 30))) qq229 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 33))) qq233 :); have qq235 := (Tropic.Lin.plus _ _ _ _ _ qq214 _
       (Tropic.Lin.plus _ _ _ _ _ qq225 _ qq234) :); have qq240 := (fun (qq149 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit qq21 qq12)) => have qq162 := (Tropic.Step.of_zero _ _ true
       (Tropic.Op.maxComp Mist.kit qq12 qq20 qq149) :); have qq167 := (fun (qq160 : Tropic.Good Mist.kit false false A) => have qq161 := (Mist.Rule.bridge_nn qq20 A true qq121 (Tropic.Step.of_zero Mist.kit A true qq160) :);
       have qq163 := (Tropic.Step.prod_sign Mist.kit qq24 qq21 qq27 (@Eq.refl ℝ qq27) false true (Classical.byContradiction qq148) (Mist.Rule.bridge_nn qq21 qq20 true qq162 qq161) :); have qq164 := (@Iff.mpr
       (Tropic.Good Mist.kit true true qq16) (Tropic.Good Mist.kit true true qq18) qq140 (Mist.Rule.bridge_nn qq18 qq27 true qq144 qq163) :); have qq165 := (@Iff.mp (Tropic.Good Mist.kit true true qq16) (Tropic.Good Mist.kit true true qq40)
       (Mist.Rule.eq_sign _ _ true qq139) qq164 :); (Tropic.Step.prod_nz Mist.kit qq39 qq37 qq40 rfl qq133 qq137 (Tropic.Step.sign_zero _ _ qq138 qq165) :) :); have qq168 := (Tropic.Step.prod_nz Mist.kit qq5 A qq7
       (@Eq.refl ℝ qq7) qq104 qq167 :); have qq169 := (Tropic.Step.of_zero Mist.kit qq9 true (Mist.Rule.log_mul _ _ _ rfl qq168) :); have qq170 := (Tropic.Lin.ofGood _ _ _ qq11 _ _ _
       (Tropic.spot_intro Mist.kit qq46 4 qq9 75 rfl rfl) qq169 :); have qq176 := (fun (qq171 : Tropic.Good Mist.kit true true qq20) => have qq172 := (Tropic.Step.prod_sign Mist.kit qq24 qq21 qq27 (@Eq.refl ℝ qq27) false true
       (Classical.byContradiction qq148) (Mist.Rule.bridge_nn qq21 qq20 true qq162 qq171) :); have qq173 := (@Iff.mpr (Tropic.Good Mist.kit true true qq16) (Tropic.Good Mist.kit true true qq18) qq140
       (Mist.Rule.bridge_nn qq18 qq27 true qq144 qq172) :); have qq174 := (@Iff.mp (Tropic.Good Mist.kit true true qq16) (Tropic.Good Mist.kit true true qq40) (Mist.Rule.eq_sign _ _ true qq139) qq173 :);
       (Tropic.Step.prod_nz Mist.kit qq39 qq37 qq40 rfl qq133 qq137 (Tropic.Step.sign_zero _ _ qq138 qq174) :) :); have qq177 := (Tropic.Lin.ofGood _ _ true qq11 true _ _ qq151 (Mist.Rule.bridge_lr qq20 A false qq121 qq176) :);
       have qq178 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 4))) qq170 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 35))) qq177 :); have qq179 := (Mist.Rule.bridge_eq _ _
       (Tropic.Op.maxComp Mist.kit qq12 qq20 qq149) :); have qq180 := (Tropic.Lin.ofGood Mist.kit qq46 true qq11 true qq45 (Tropic.Pack.spot (Nat.pow 75 37)) qq154 (Tropic.Step.of_zero Mist.kit qq45 true qq179) :);
       have qq201 := (Tropic.Lin.plus Mist.kit qq46 true qq11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 37))) qq180 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 18)))) qq200 :);
       have qq202 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq159 _ qq178) _ qq201 :); have qq238 := (fun (qq236 : Tropic.Good Mist.kit true true qq7) => Tropic.Step.prod_nz Mist.kit qq5 A qq7 (@Eq.refl ℝ qq7) qq104 qq167
       (Tropic.Step.sign_zero _ _ qq125 qq236) :); (Tropic.Lin.finish Mist.kit qq46 true qq11 true (Tropic.Pack.spot (Nat.pow 75 6)) qq54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.spot (Nat.pow 75 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 4))
       (Tropic.Pack.spot (Nat.pow 75 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 6)) (Tropic.Pack.spot (Nat.pow 75 5)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 35)) (Tropic.Pack.spot (Nat.pow 75 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 36)))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 37))
       (Tropic.Pack.spot (Nat.pow 75 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 14)) (Tropic.Pack.spot (Nat.pow 75 13)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.spot (Nat.pow 75 17))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 75 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 18)) (Tropic.Pack.spot (Nat.pow 75 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.Pack.spot (Nat.pow 75 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 23))
       (Tropic.Pack.spot (Nat.pow 75 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 25)) (Tropic.Pack.spot (Nat.pow 75 26))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 75 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 27)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 14))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 28)) (Tropic.Pack.spot (Nat.pow 75 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 29))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 30)) (Tropic.Pack.spot (Nat.pow 75 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 29)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 75 31)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.Pack.spot (Nat.pow 75 7))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 75 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 33)) (Tropic.Pack.spot (Nat.pow 75 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 32)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 75 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 34))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 35)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 37))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 24)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 75 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 33)))))))
       (Tropic.Lin.plus _ _ _ _ _ qq202 _ qq235) 0 (@Tropic.checked _ qq46 _ 75 rfl rfl) (Mist.Rule.bridge_s qq3 qq7 false qq119 qq238) :) :); have qq241 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq240) :);
       have qq248 := (fun (qq105 : Tropic.Good Mist.kit false false A) => have qq243 := (Mist.Rule.bridge_nn qq12 A true qq242 (Tropic.Step.of_zero Mist.kit A true qq105) :); have qq244 := (Tropic.Step.prod_sign Mist.kit qq24 qq21 qq27
       (@Eq.refl ℝ qq27) false true (Classical.byContradiction qq148) (Mist.Rule.bridge_nn qq21 qq12 true qq241 qq243) :); have qq245 := (@Iff.mpr (Tropic.Good Mist.kit true true qq16) (Tropic.Good Mist.kit true true qq18) qq140
       (Mist.Rule.bridge_nn qq18 qq27 true qq144 qq244) :); have qq246 := (@Iff.mp (Tropic.Good Mist.kit true true qq16) (Tropic.Good Mist.kit true true qq40) (Mist.Rule.eq_sign _ _ true qq139) qq245 :);
       (Tropic.Step.prod_nz Mist.kit qq39 qq37 qq40 rfl qq133 qq137 (Tropic.Step.sign_zero _ _ qq138 qq246) :) :); have qq249 := (Tropic.Step.prod_nz Mist.kit qq5 A qq7 (@Eq.refl ℝ qq7) qq104 qq248 :);
       have qq250 := (Tropic.Step.of_zero Mist.kit qq9 true (Mist.Rule.log_mul _ _ _ rfl qq249) :); have qq251 := (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro Mist.kit qq46 4 qq9 75 rfl rfl) qq250 :); have qq257 := (fun
       (qq252 : Tropic.Good Mist.kit true true qq12) => have qq253 := (Tropic.Step.prod_sign Mist.kit qq24 qq21 qq27 (@Eq.refl ℝ qq27) false true (Classical.byContradiction qq148) (Mist.Rule.bridge_nn qq21 qq12 true qq241 qq252) :);
       have qq254 := (@Iff.mpr (Tropic.Good Mist.kit true true qq16) (Tropic.Good Mist.kit true true qq18) qq140 (Mist.Rule.bridge_nn qq18 qq27 true qq144 qq253) :); have qq255 := (@Iff.mp (Tropic.Good Mist.kit true true qq16)
       (Tropic.Good Mist.kit true true qq40) (Mist.Rule.eq_sign _ _ true qq139) qq254 :); (Tropic.Step.prod_nz Mist.kit qq39 qq37 qq40 rfl qq133 qq137 (Tropic.Step.sign_zero _ _ qq138 qq255) :) :);
       have qq258 := (Tropic.Lin.ofGood _ _ true qq11 true _ _ (@Tropic.spot_intro _ qq46 8 _ 75 rfl rfl) (Mist.Rule.bridge_lr qq12 A false qq242 qq257) :); have qq259 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 75 4))) qq251 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 8))) qq258 :); have qq260 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction qq240) :); have qq261 := (Tropic.Lin.ofGood Mist.kit qq46 true qq11 true qq23
       (Tropic.Pack.spot (Nat.pow 75 12)) qq62 (Tropic.Step.of_zero Mist.kit qq23 true qq260) :); have qq262 := (Tropic.Lin.plus Mist.kit qq46 true qq11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 12))) qq261 (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 18)))) qq200 :); have qq263 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq98 _ qq259) _ qq262 :); have qq266 := (fun
       (qq264 : Tropic.Good Mist.kit true true qq7) => Tropic.Step.prod_nz Mist.kit qq5 A qq7 (@Eq.refl ℝ qq7) qq104 qq248 (Tropic.Step.sign_zero _ _ qq125 qq264) :);
       (Tropic.Lin.finish Mist.kit qq46 true qq11 true (Tropic.Pack.spot (Nat.pow 75 6)) (@Tropic.spot_intro _ _ 6 _ 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.spot (Nat.pow 75 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 4)) (Tropic.Pack.spot
          (Nat.pow 75 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 6)) (Tropic.Pack.spot (Nat.pow 75 5))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 75 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 8)) (Tropic.Pack.spot (Nat.pow 75 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 9))))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 12))
          (Tropic.Pack.spot (Nat.pow 75 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 14)) (Tropic.Pack.spot (Nat.pow 75 13)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.spot (Nat.pow 75 17))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 75 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 18)) (Tropic.Pack.spot (Nat.pow 75 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11)))))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 20)))) (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.Pack.spot (Nat.pow 75 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 75 23)) (Tropic.Pack.spot (Nat.pow 75 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 25))
          (Tropic.Pack.spot (Nat.pow 75 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 27)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 75 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 28)) (Tropic.Pack.spot (Nat.pow 75 26))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 75 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 30)) (Tropic.Pack.spot (Nat.pow 75 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 29))))
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 31)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 19))
          (Tropic.Pack.spot (Nat.pow 75 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 33)) (Tropic.Pack.spot (Nat.pow 75 34)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 32)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 34))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 75 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 24)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 75 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 75 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 33))))))) (Tropic.Lin.plus _ _ _ _ _ qq263 _ qq235) 0 (@Tropic.checked _ qq46 _ 75 rfl rfl) (Mist.Rule.bridge_s qq3 qq7 false qq119 qq266) :)
     exact Classical.byContradiction qq268)

open Filter Topology

lemma cauchy_delta {A : ℝ}
    (h : ∀ P, P ≠ 0 → w.v (E.probeSum c P) * (E.delta w P)^d ≤ A)
    (i : Weight d) : w.v (c i) ≤ E.slack w ^ 2 * (A * (E.slack w ^ 4)^d) := by
  let S := E.slack w ^ 4
  have sp : 0 < S := by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := slack E w
                         let q3 := Tropic.Op.pow Mist.kit q2 4
                         have q9 := fun (q1 : ¬0 < S) => have q5 := (fun (q4 : ¬Tropic.Good Mist.kit true true q3) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ _ q3) q4) :); have q6 := (Tropic.Step.sign_zero _ _
                           (Tropic.Step.pow_even Mist.kit q2 q3 2 rfl) (Classical.byContradiction q5) :); have q7 := (@Iff.mp (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false q2)
                           (Tropic.Step.pow_zero_link Mist.kit q2 q3 3 rfl) q6 :); have q8 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q2 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@And.left _ _ (@slack_basic E w)))
                           (Tropic.Step.of_zero Mist.kit q2 true q7) :); (Tropic.Step.pos_one _ q8 :)
                         exact Classical.byContradiction q9)
  apply ge_of_tendsto ((continuous_const.mul
    (continuous_const.mul (continuous_id'.pow d))).continuousWithinAt (s := Set.Ioi S))
  filter_upwards [self_mem_nhdsWithin] with R hr
  change S < R at hr
  change _ ≤ E.slack w ^ 2 * (A * R^d)
  obtain ⟨x,l,u⟩ := w.exists_between sp hr
  have bound P (hp : w.v (E.T.x P) = w.v x) : w.v (E.probeSum c P) ≤ A * R ^ d := by
    have ne : P ≠ 0 := by rintro rfl; rw [Theta.x_zero] at hp; (set_option backward.isDefEq.respectTransparency false in
                                                                let q3 := DFunLike.coe (World.v w) x
                                                                let q4 := Tropic.Op.pow Mist.kit (slack E w) 4
                                                                have q6 := fun (q2 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) => Iff.mp (Tropic.Op.ltNot Mist.kit q4 q3) l (@Iff.mpr _ _ (@Tropic.Op.leSub _ q3 q4) q2)
                                                                have q7 := Tropic.Step.pow_even Mist.kit (slack E w) q4 2 rfl
                                                                have q8 := Mist.Rule.eq_sign _ (Tropic.Step.zero Mist.kit) true (@Mist.Abs.zero ℂ Complex.instField (World.v w))
                                                                have q9 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                                have q10 := @Iff.mpr (Tropic.Good Mist.kit true true (DFunLike.coe (World.v w) 0)) (Tropic.Good Mist.kit true true (Tropic.Step.zero Mist.kit)) q8 q9
                                                                have q11 := @Iff.mp (Tropic.Good Mist.kit true true (DFunLike.coe (World.v w) 0)) (Tropic.Good Mist.kit true true q3) (Mist.Rule.eq_sign _ _ true hp) q10
                                                                have q12 := fun (q1 : ¬False) => Mist.Rule.bridge_pn q3 q4 false q6 q7 q11
                                                                exact Classical.byContradiction q12)
    have low : 1 ≤ E.delta w P * R := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := E.delta w P
                                          let q3 := Tropic.Op.add Mist.kit (Real.log q2) (Real.log R)
                                          let q4 := Tropic.Op.mul Mist.kit q2 R
                                          let q5 := Real.log q4
                                          let q6 := Tropic.Step.one Mist.kit
                                          let q7 := Tropic.Op.sub Mist.kit (Real.log q6) q5
                                          let q8 := slack E w
                                          let q9 := Tropic.Op.pow Mist.kit q8 4
                                          let q10 := DFunLike.coe (World.v w) x
                                          let q11 := Real.log q10
                                          let q12 := Tropic.Op.pow Mist.kit q2 2
                                          let q13 := DFunLike.coe (World.v w) (Theta.x E.T P)
                                          let q14 := Tropic.Op.sup Mist.kit q6 q13
                                          let q15 := Real.log q14
                                          let q16 := Tropic.Op.add Mist.kit (Real.log q12) q15
                                          let q17 := Tropic.Op.mul Mist.kit q12 q14
                                          let q18 := Real.log q17
                                          let q19 := Tropic.Op.sub Mist.kit q16 q18
                                          let q20 := Tropic.Op.mul Mist.kit q8 q17
                                          let q21 := Real.log q20
                                          let q22 := Real.log q13
                                          let q23 : (Tropic.Basis Mist.kit) := { base := 269, env := Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2)
                                                                                   (Tropic.fork Mist.kit 1 (fun h => Real.log R) fun h => q3)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit q3 q5) (Tropic.fork Mist.kit 4 (fun h =>
                                                                                   q5) fun h => q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h =>
                                                                                   Real.log q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit q11 (Real.log q9)) (Tropic.fork Mist.kit 10 (fun h => q11) fun h =>
                                                                                   Tropic.Op.sub Mist.kit (Real.log R) q11)))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12 (fun h => Real.log q12)
                                            (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit q15 (Real.log q6)) fun h => q15)) (Tropic.fork Mist.kit 15 (fun h => q16) (Tropic.fork Mist.kit 16 (fun h => q19) fun h => q18)))
                                            (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit q18 (Real.log q8)) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.add Mist.kit (Real.log q8) q18) fun h =>
                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q18) q21)) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => q21) fun h => Tropic.Op.sub Mist.kit (Real.log q6) q21)
                                            (Tropic.fork Mist.kit 23 (fun h => q22) fun h => Tropic.Op.sub Mist.kit q15 q22)))) }
                                          have q24 := Tropic.spot_intro Mist.kit q23 0 (Real.log q2) 269 rfl rfl
                                          have q25 := Tropic.spot_intro Mist.kit q23 1 (Real.log R) 269 rfl rfl
                                          have q26 := Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ (Tropic.spot_intro Mist.kit q23 2 q3 269 rfl rfl) (@Eq.refl ℝ q3)
                                          have q27 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) 4
                                          have q28 := Tropic.spot_intro Mist.kit q23 6 (Real.log q6) 269 rfl rfl
                                          have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q23 5 q7 269 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q23 4 q5 269 rfl rfl) _ _ q28 (Tropic.Op.subRow Mist.kit (Real.log q6) q5)
                                          have q30 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) 4
                                          have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q23 _ (@Tropic.Lin.radd _ q23 _ _ (@Tropic.spot_intro _ q23 3 _ 269 rfl rfl) q5 _ (@Tropic.spot_intro _ q23 4 q5 269 rfl rfl) q3 _
                                            (Tropic.spot_intro Mist.kit q23 2 q3 269 rfl rfl) (@Tropic.Op.subRow _ q3 q5)) 4) _ q30
                                          have q32 := Tropic.spot_intro Mist.kit q23 7 (Real.log q9) 269 rfl rfl
                                          have q33 := Tropic.spot_intro Mist.kit q23 10 q11 269 rfl rfl
                                          have q34 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q23 9 _ 269 rfl rfl) _ _ q32 _ _ q33 (Tropic.Op.subRow Mist.kit q11 (Real.log q9))
                                          have q35 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) 4
                                          have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q23 _ (@Tropic.Lin.rscale _ q23 _ _ (@Tropic.spot_intro _ q23 7 _ 269 rfl rfl) _ _ (@Tropic.spot_intro _ q23 8 _ 269 rfl rfl) 1 4
                                            (@Mist.Rule.log_pow q8 4)) 4) _ q35
                                          have q37 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q23 11 _ 269 rfl rfl) _ _ q33 _ _ q25 (Tropic.Op.subRow Mist.kit (Real.log R) q11)
                                          have q38 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q37) 4
                                          have q39 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q23 _ (@Tropic.Lin.rscale _ q23 _ _ (@Tropic.spot_intro _ q23 12 _ 269 rfl rfl) _ _ q24 1 2 (@Mist.Rule.log_pow q2 2))) 2
                                          have q40 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q39)
                                          have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q31) _ q40
                                          have q42 := Tropic.spot_intro Mist.kit q23 16 q19 269 rfl rfl
                                          have q43 := Tropic.spot_intro Mist.kit q23 17 q18 269 rfl rfl
                                          have q44 := Tropic.spot_intro Mist.kit q23 15 q16 269 rfl rfl
                                          have q45 := Tropic.Lin.radd Mist.kit q23 q19 (Tropic.Pack.spot (Nat.pow 269 16)) q42 q18 (Tropic.Pack.spot (Nat.pow 269 17)) q43 q16 (Tropic.Pack.spot (Nat.pow 269 15)) q44
                                            (Tropic.Op.subRow Mist.kit q16 q18)
                                          have q46 := Tropic.Lin.rzNeg Mist.kit q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 16)) (Tropic.Pack.spot (Nat.pow 269 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 269 15)))) q45
                                          have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q23 _ (@Tropic.Lin.radd _ q23 _ _ (@Tropic.spot_intro _ q23 12 _ 269 rfl rfl) q15 _ (@Tropic.spot_intro _ q23 14 q15 269 rfl rfl) q16 _
                                            (@Tropic.spot_intro _ q23 15 q16 269 rfl rfl) rfl) 2) _ (Tropic.Lin.rzTimes _ _ _ q46 2)
                                          have q48 := Tropic.spot_intro Mist.kit q23 14 q15 269 rfl rfl
                                          have q49 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q23 13 _ 269 rfl rfl) _ _ q28 _ _ q48 (Tropic.Op.subRow Mist.kit q15 (Real.log q6))
                                          have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q49 2) _ q47
                                          have q51 := Tropic.spot_intro Mist.kit q23 8 (Real.log q8) 269 rfl rfl
                                          have q52 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q23 18 _ 269 rfl rfl) _ _ q51 _ _ q43 (Tropic.Op.subRow Mist.kit q18 (Real.log q8))
                                          have q53 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ q23 _ _ q51 q18 _ q43 _ _ (@Tropic.spot_intro _ q23 19 _ 269 rfl rfl) rfl) 9
                                          have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q52 7) _ q53
                                          have q55 := Tropic.spot_intro Mist.kit q23 21 q21 269 rfl rfl
                                          have q56 := Tropic.spot_intro Mist.kit q23 20 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q18) q21) 269 rfl rfl
                                          have q57 := Tropic.spot_intro Mist.kit q23 19 (Tropic.Op.add Mist.kit (Real.log q8) q18) 269 rfl rfl
                                          have q58 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q18) q21
                                          have q59 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q56 _ _ q55 _ _ q57 q58)
                                          have q60 := Tropic.spot_intro Mist.kit q23 22 (Tropic.Op.sub Mist.kit (Real.log q6) q21) 269 rfl rfl
                                          have q61 := Tropic.Lin.radd _ _ _ _ q60 _ _ q55 _ _ q28 (Tropic.Op.subRow Mist.kit (Real.log q6) q21)
                                          have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q59 9) _ (Tropic.Lin.rzTimes _ _ _ q61 9)
                                          have q63 := Tropic.Lin.rzPlus _ _ _ q50 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q62)
                                          have q64 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q63)
                                          let q68 := Model.rho E.toModel w P
                                          have q69 := @Iff.mp (q68 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q68 q6)) (Tropic.Op.leSub Mist.kit q68 q6) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
                                          have q71 := fun (q67 : ¬Tropic.Good Mist.kit true false q6) => Mist.Rule.bridge_np q68 q6 true q69 q67 (@And.left _ _ (@Model.rho_basic _ w P))
                                          have q73 := fun (q66 : ¬Tropic.Good Mist.kit true false q8) => Mist.Rule.bridge_np q6 q8 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q8) (@And.left _ _ (@slack_basic E w))) q66
                                            (Classical.byContradiction q71)
                                          have q75 := Mist.Rule.bridge_nn q14 q13 false (Tropic.Op.maxY Mist.kit q6 q13) (@Iff.mpr _ _ (@Mist.Rule.eq_sign q13 q10 _ hp) (@And.left _ _ (@Mist.Abs.basic _ _ _ x)))
                                          have q79 := fun (q65 : Tropic.Good Mist.kit false false q2) => have q74 := (@Iff.mpr (Tropic.Good Mist.kit false false q12) (Tropic.Good Mist.kit false false q2)
                                            (Tropic.Step.pow_zero_link Mist.kit q2 q12 1 rfl) q65 :); have q76 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q74) q75 :);
                                            have q77 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ true (Classical.byContradiction q73) q76 :); have q78 := (Mist.Rule.bridge_nn q6 q20 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q20)
                                            (@And.right _ _ (@delta_x E w P ne))) q77 :); (Tropic.Step.pos_one _ q78 :)
                                          let q82 := Tropic.Op.sub Mist.kit R q10
                                          have q84 := fun (q81 : Tropic.Good Mist.kit true true q82) => have q83 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q82) (Tropic.Op.leSub Mist.kit R q10) q81 :);
                                            (Iff.mp (Tropic.Op.ltNot Mist.kit q10 R) u q83 :)
                                          have q86 := fun (q80 : Tropic.Good Mist.kit false false R) => Mist.Rule.bridge_pn R q10 false q84 (@And.left _ _ (@Mist.Abs.basic _ _ _ x)) (Tropic.Step.of_zero Mist.kit R true q80)
                                          have q87 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q2 R q4 rfl q79 q86)
                                          have q88 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q3 q5) true q87
                                          have q89 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro _ q23 3 _ 269 rfl rfl) q88
                                          have q90 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 3))) q89 4
                                          have q91 := Tropic.Step.of_zero Mist.kit (Real.log q6) false Real.log_one
                                          have q92 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 269 6)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q28 q91) 3
                                          let q94 := Tropic.Op.sub Mist.kit q10 q9
                                          have q96 := fun (q93 : ¬Tropic.Good Mist.kit true false q94) => Iff.mp (Tropic.Op.ltNot Mist.kit q9 q10) l (@Iff.mpr _ _ (@Tropic.Op.leSub _ q10 q9) (@Tropic.Step.sign_cover _ q94 q93))
                                          have q102 := fun (q97 : Tropic.Good Mist.kit true true q9) => have q98 := (Tropic.Step.of_zero Mist.kit q8 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ q8 q9 3 rfl) (@Tropic.Step.sign_zero _ q9
                                            (@Tropic.Step.pow_even _ q8 q9 2 rfl) q97)) :); have q99 := (Mist.Rule.bridge_nn q17 q8 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q8) (@And.left _ _ (@delta_x E w P ne))) q98 :);
                                            have q100 := (Tropic.Step.prod_sign _ _ q17 q20 rfl _ true (Classical.byContradiction q73) q99 :); have q101 := (Mist.Rule.bridge_nn q6 q20 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q20)
                                            (@And.right _ _ (@delta_x E w P ne))) q100 :); (Tropic.Step.pos_one _ q101 :)
                                          have q103 := Mist.Rule.bridge_l q10 q9 false (Classical.byContradiction q96) q102
                                          have q104 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro _ q23 9 _ 269 rfl rfl) q103
                                          have q105 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 269 9)) q104 4
                                          have q108 := fun (q106 : ¬Tropic.Good Mist.kit true false q82) => Iff.mp (Tropic.Op.ltNot Mist.kit q10 R) u (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit R q10) (@Tropic.Step.sign_cover _ q82 q106))
                                          have q111 := fun (q109 : Tropic.Good Mist.kit true true q94) => Iff.mp (Tropic.Op.ltNot Mist.kit q9 q10) l (@Iff.mpr _ _ (@Tropic.Op.leSub _ q10 q9) q109)
                                          have q112 := Mist.Rule.bridge_pn q10 q9 false q111 (Tropic.Step.pow_even Mist.kit q8 q9 2 rfl)
                                          have q113 := Mist.Rule.bridge_l R q10 false (Classical.byContradiction q108) q112
                                          have q114 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro _ q23 11 _ 269 rfl rfl) q113
                                          have q115 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 269 11)) q114 4
                                          have q116 := Tropic.Lin.plus _ _ _ _ _ q92 _ (Tropic.Lin.plus _ _ _ _ _ q105 _ q115)
                                          have q117 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q64 _ q90) _ q116
                                          have q119 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q23 _ (@Tropic.Lin.radd _ q23 _ _ (@Tropic.spot_intro _ q23 3 _ 269 rfl rfl) q5 _ (Tropic.spot_intro Mist.kit q23 4 q5 269 rfl rfl) q3 _
                                            (Tropic.spot_intro Mist.kit q23 2 q3 269 rfl rfl) (@Tropic.Op.subRow _ q3 q5)) 8) _ (@Tropic.Lin.rzTimes _ q23 _ (Tropic.Lin.rzNeg _ _ _ q29) 8)
                                          have q120 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q23 _ (Tropic.Lin.rzNeg _ _ _ q26) 8) _ q119
                                          have q121 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q23 _ (@Tropic.Lin.req _ q23 q22 _ (@Tropic.spot_intro _ q23 23 q22 269 rfl rfl) q11 _ q33 (@Mist.Rule.eq_log q13 q10 hp))) 7
                                          have q122 := Tropic.Lin.rscale _ _ _ _ q32 _ _ q51 _ _ (Mist.Rule.log_pow q8 4)
                                          have q123 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q121 _ q122) _ (@Tropic.Lin.rzPlus _ q23 _ (Tropic.Lin.rzNeg _ _ _ q34) _ (@Tropic.Lin.rzTimes _ q23 _ (Tropic.Lin.rzNeg _ _ _ q37) 8))
                                          have q124 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q23 _ (@Tropic.Lin.rscale _ q23 _ _ (@Tropic.spot_intro _ q23 12 _ 269 rfl rfl) _ _ q24 1 2 (@Mist.Rule.log_pow q2 2))) 4
                                          have q125 := Tropic.Lin.rzPlus _ _ _ q124 _ (@Tropic.Lin.rzTimes _ q23 _ (@Tropic.Lin.rzNeg _ q23 _ q49) 3)
                                          have q126 := Tropic.spot_intro Mist.kit q23 23 q22 269 rfl rfl
                                          have q127 := Tropic.spot_intro Mist.kit q23 24 (Tropic.Op.sub Mist.kit q15 q22) 269 rfl rfl
                                          have q128 := Tropic.Lin.radd _ _ _ _ q127 _ _ q126 _ _ q48 (Tropic.Op.subRow Mist.kit q15 q22)
                                          have q129 := Tropic.spot_intro Mist.kit q23 12 (Real.log q12) 269 rfl rfl
                                          have q130 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q129 _ _ q48 _ _ q44 rfl) 4
                                          have q131 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q128 7) _ q130
                                          have q132 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q23 _ (@Tropic.Lin.rzTimes _ q23 _ q46 4) _ (@Tropic.Lin.rzTimes _ q23 _ (@Tropic.Lin.radd _ q23 _ _ q51 q18 _ q43 _ _ q57 rfl) 4)) _
                                            (@Tropic.Lin.rzPlus _ q23 _ (@Tropic.Lin.rzTimes _ q23 _ q59 4) _ (@Tropic.Lin.rzTimes _ q23 _ q61 4))
                                          have q133 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q125 _ q131) _ q132
                                          have q134 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q120 _ q123) _ q133
                                          have q135 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 3))) q89 8
                                          have q136 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q134) _ q135
                                          have q137 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
                                          have q138 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 269 11)) q114 8
                                          have q139 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 269 9)) q104 _ q138
                                          have q140 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q28 q137) _ q139
                                          have q141 := Mist.Rule.bridge_l q14 q6 false (Tropic.Op.maxX Mist.kit q6 q13) (Tropic.Step.pos_one Mist.kit)
                                          have q142 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro _ q23 13 _ 269 rfl rfl) q141
                                          have q143 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 269 13)) q142 3
                                          have q146 := fun (q144 : Tropic.Good Mist.kit true true q13) => Mist.Rule.bridge_pn q10 q9 false q111 (Tropic.Step.pow_even Mist.kit q8 q9 2 rfl) (@Iff.mp _ _ (@Mist.Rule.eq_sign q13 q10 _ hp) q144)
                                          have q147 := Mist.Rule.bridge_np q14 q13 false (Tropic.Op.maxY Mist.kit q6 q13) q146
                                          have q155 := fun (q151 : Tropic.Good Mist.kit false false q12) => have q152 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q151) q75 :);
                                            have q153 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ true (Classical.byContradiction q73) q152 :); have q154 := (Mist.Rule.bridge_nn q6 q20 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q20)
                                            (@And.right _ _ (@delta_x E w P ne))) q153 :); (Tropic.Step.pos_one _ q154 :)
                                          have q158 := fun (q156 : Tropic.Good Mist.kit false false q14) => Mist.Rule.bridge_np q14 q13 false (Tropic.Op.maxY Mist.kit q6 q13) q146 (Tropic.Step.of_zero _ _ true q156)
                                          have q159 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q155 q158)
                                          have q160 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q42 (Tropic.Step.of_zero Mist.kit q19 false q159)
                                          have q161 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 269 16)) q160 4
                                          have q166 := fun (q162 : Tropic.Good Mist.kit false false q8) => have q163 := (Mist.Rule.bridge_nn q17 q8 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q8) (@And.left _ _ (@delta_x E w P ne)))
                                            (Tropic.Step.of_zero Mist.kit q8 true q162) :); have q164 := (Tropic.Step.prod_sign _ _ q17 q20 rfl _ true (Classical.byContradiction q73) q163 :); have q165 := (Mist.Rule.bridge_nn q6 q20 true
                                            (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q20) (@And.right _ _ (@delta_x E w P ne))) q164 :); (Tropic.Step.pos_one _ q165 :)
                                          have q167 := Tropic.Step.prod_nz Mist.kit q8 q17 q20 (@Eq.refl ℝ q20) q166 (Tropic.Step.prod_nz _ _ _ _ rfl q155 q158)
                                          have q168 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q18) q21) false (Mist.Rule.log_mul _ _ _ rfl q167)
                                          have q169 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 269 20)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q56 q168) 4
                                          have q170 := Mist.Rule.bridge_lr q6 q20 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q20) (@And.right _ _ (@delta_x E w P ne))) (Tropic.Step.pos_one Mist.kit)
                                          have q171 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 22))) (Tropic.Lin.ofGood _ _ true q7 true _ _ q60 q170) 4
                                          have q172 := Tropic.Lin.plus _ _ _ _ _ q161 _ (Tropic.Lin.plus _ _ _ _ _ q169 _ q171)
                                          let q181 := Tropic.Op.mul Mist.kit q8 q2
                                          have q183 := fun (q180 : ¬Tropic.Good Mist.kit true false q181) => Mist.Rule.bridge_np q68 q181 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q68 q181) (@And.right _ _ (@delta_compare E w P))) q180
                                            (@And.left _ _ (@Model.rho_basic _ w P))
                                          have q187 := fun (q179 : ¬Tropic.Good Mist.kit true false q2) => have q184 := (Tropic.Step.prod_sign _ _ q2 q181 rfl _ true (Classical.byContradiction q73) (Tropic.Step.sign_cover _ _ q179) :);
                                            have q185 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q183) q184 :); (Tropic.Step.prod_nz Mist.kit q8 q2 q181 (@Eq.refl ℝ q181) q166 q79 q185 :)
                                          have q190 := fun (q188 : ¬Tropic.Good Mist.kit true false R) => Mist.Rule.bridge_pn R q10 false q84 (@And.left _ _ (@Mist.Abs.basic _ _ _ x)) (Tropic.Step.sign_cover _ _ q188)
                                          have q191 := Tropic.Step.prod_sign _ _ _ q4 rfl _ _ (Classical.byContradiction q187) (Classical.byContradiction q190)
                                          have q193 := fun (q178 : Tropic.Good Mist.kit true true q4) => Tropic.Step.prod_nz Mist.kit q2 R q4 (@Eq.refl ℝ q4) q79 q86 (Tropic.Step.sign_zero _ _ q191 q178)
                                          have q200 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 269 16)) q160 2
                                          have q204 := fun (q201 : Tropic.Good Mist.kit true true q17) => have q202 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ _ (Classical.byContradiction q73) q201 :);
                                            have q203 := (Mist.Rule.bridge_nn q6 q20 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q20) (@And.right _ _ (@delta_x E w P ne))) q202 :); (Tropic.Step.pos_one _ q203 :)
                                          have q205 := Mist.Rule.bridge_lr q17 q8 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q8) (@And.left _ _ (@delta_x E w P ne))) q204
                                          have q206 := Tropic.Lin.ofGood _ _ true q7 true _ _ (@Tropic.spot_intro _ q23 18 _ 269 rfl rfl) q205
                                          have q207 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 18))) q206 7
                                          have q208 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 269 20)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q56 q168) 9
                                          have q209 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 22))) (Tropic.Lin.ofGood _ _ true q7 true _ _ q60 q170) 9
                                          have q210 := Tropic.Lin.plus _ _ _ _ _ q207 _ (Tropic.Lin.plus _ _ _ _ _ q208 _ q209)
                                          have q213 := fun (q1 : ¬1 ≤ q2 * R) => have q177 := (fun (q175 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q4) q175) :);
                                            have q195 := (fun (q118 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q14 q6)) => have q148 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp _ _ _ q118) :);
                                            have q149 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q127 (Mist.Rule.bridge_lr q14 q13 false q148 q147) :); have q150 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 269 24))) q149 7 :); have q173 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q143 _ q150) _ q172 :); have q174 := (Tropic.Lin.plus _ _ _ _ _
                                            (Tropic.Lin.plus _ _ _ _ _ q136 _ q140) _ q173 :); (Tropic.Lin.finish Mist.kit q23 true q7 true (Tropic.Pack.spot (Nat.pow 269 5)) (Tropic.spot_intro Mist.kit q23 5 q7 269 rfl rfl)
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 269 0)) (Tropic.Pack.spot (Nat.pow 269 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 2))))) 8) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 3)) (Tropic.Pack.spot (Nat.pow 269 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 2)))) 8) (Tropic.Pack.times (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 5)) (Tropic.Pack.spot (Nat.pow 269 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 6))))) 8))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 10))))) 7) (Tropic.Pack.plus
                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 269 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 269 8)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 9)) (Tropic.Pack.spot (Nat.pow 269 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 10))))) (Tropic.Pack.times (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 11)) (Tropic.Pack.spot (Nat.pow 269 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 1))))) 8)))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 269 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                            (Tropic.Pack.spot (Nat.pow 269 0)) 2)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 13)) (Tropic.Pack.spot (Nat.pow 269 6)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 14))))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 24)) (Tropic.Pack.spot
                                            (Nat.pow 269 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 14)))) 7) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 12)) (Tropic.Pack.spot
                                            (Nat.pow 269 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 15)))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 269 16)) (Tropic.Pack.spot (Nat.pow 269 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 15))))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 269 8)) (Tropic.Pack.spot (Nat.pow 269 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 19)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 20)) (Tropic.Pack.spot (Nat.pow 269 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 19))))) 4) (Tropic.Pack.times
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 22)) (Tropic.Pack.spot (Nat.pow 269 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 6)))) 4))))) (Tropic.Pack.times
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 3))) 8)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 9))
                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 269 11)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 269 13)) 3) (Tropic.Pack.times (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 269 24))) 7)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 269 16)) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 269 20)) 4)
                                            (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 22))) 4))))) q174 7 (@Tropic.checked _ q23 _ 269 rfl rfl) (Mist.Rule.bridge_s q6 q4 false q177 q193) :) :);
                                            have q196 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q195) :); have q197 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q15 (Real.log q6)) true q196 :);
                                            have q198 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro _ q23 13 _ 269 rfl rfl) q197 :); have q199 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 269 13))) q198 2 :); have q211 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q199 _ q200) _ q210 :);
                                            (Tropic.Lin.finish Mist.kit q23 true q7 true (Tropic.Pack.spot (Nat.pow 269 5)) (@Tropic.spot_intro _ _ 5 _ 269 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 0)) (Tropic.Pack.spot (Nat.pow 269 1)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 2))))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 3)) (Tropic.Pack.spot
                                               (Nat.pow 269 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 2)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 5))
                                               (Tropic.Pack.spot (Nat.pow 269 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 6))))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                               (Tropic.Pack.spot (Nat.pow 269 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 269 8)) 4))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 269 9)) (Tropic.Pack.spot (Nat.pow 269 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 10))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 11)) (Tropic.Pack.spot (Nat.pow 269 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 1))))) 4) (Tropic.Pack.times
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 269 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 269 0)) 2)))) 2))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 13)) (Tropic.Pack.spot (Nat.pow 269 6))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 269 14)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 12)) (Tropic.Pack.spot (Nat.pow 269 14)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 15)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 16)) (Tropic.Pack.spot
                                               (Nat.pow 269 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 15))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 269 18)) (Tropic.Pack.spot (Nat.pow 269 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 17)))) 7) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 269 8)) (Tropic.Pack.spot (Nat.pow 269 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 19)))) 9)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 20)) (Tropic.Pack.spot (Nat.pow 269 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 19))))) 9) (Tropic.Pack.times (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 269 22)) (Tropic.Pack.spot (Nat.pow 269 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 6)))) 9))))) (Tropic.Pack.times (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 269 3))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 269 6)) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 269 9)) 4)
                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 269 11)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 13))) 2) (Tropic.Pack.times
                                               (Tropic.Pack.spot (Nat.pow 269 16)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 18))) 7) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                               (Nat.pow 269 20)) 9) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 269 22))) 9))))) (Tropic.Lin.plus _ _ _ _ _ q117 _ q211) 3 (@Tropic.checked _ q23 _ 269 rfl rfl)
                                               (Mist.Rule.bridge_s q6 q4 false q177 q193) :)
                                          exact Classical.byContradiction q213)
    calc
      _ ≤ w.v (E.probeSum c P) * (E.delta w P * R)^d :=
        le_mul_of_one_le_right (w.v.nonneg _) (one_le_pow₀ low)
      _ ≤ _ := by
        rw [mul_pow,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (h P ne) (pow_nonneg (sp.trans hr).le _)

  calc
    _ ≤ w.v (c i * x ^ xpow i) := by
      rw [map_mul,map_pow]
      exact le_mul_of_one_le_right (w.v.nonneg _) (one_le_pow₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := DFunLike.coe (World.v w) x
                                                                    let q3 := Tropic.Step.one Mist.kit
                                                                    let q4 := Real.log q2
                                                                    let q5 := Tropic.Op.sub Mist.kit (Real.log q3) q4
                                                                    let q6 := slack E w
                                                                    let q7 := Tropic.Op.pow Mist.kit q6 4
                                                                    let q8 := Real.log q7
                                                                    let q9 : (Tropic.Basis Mist.kit) := { base := 33, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q4) fun h =>
                                                                                                            Real.log q3)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q8) fun h => Real.log q6) (Tropic.fork Mist.kit 5 (fun h =>
                                                                      Tropic.Op.sub Mist.kit q4 q8) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q6))) }
                                                                    have q10 := Tropic.spot_intro Mist.kit q9 2 (Real.log q3) 33 rfl rfl
                                                                    have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 0 q5 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q9 1 q4 33 rfl rfl) _ _ q10 (Tropic.Op.subRow Mist.kit
                                                                      (Real.log q3) q4)
                                                                    have q12 := Tropic.spot_intro Mist.kit q9 4 (Real.log q6) 33 rfl rfl
                                                                    have q13 := Tropic.Lin.rscale Mist.kit q9 q8 (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro Mist.kit q9 3 q8 33 rfl rfl) (Real.log q6) (Tropic.Pack.spot
                                                                      (Nat.pow 33 4)) q12 1 4 (Mist.Rule.log_pow q6 4)
                                                                    have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q13
                                                                    have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 5 _ 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q9 3 q8 33 rfl rfl) _ _
                                                                      (Tropic.spot_intro Mist.kit q9 1 q4 33 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q8)
                                                                    have q16 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q6)
                                                                    have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 6 _ 33 rfl rfl) _ _ q12 _ _ q10 q16
                                                                    have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzTimes _ _ _ q17 4)
                                                                    have q19 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q18)
                                                                    have q20 := Tropic.Step.of_zero Mist.kit (Real.log q3) false Real.log_one
                                                                    have q21 := Tropic.Lin.times Mist.kit q9 true q5 (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q10 q20) 3
                                                                    have q22 := Tropic.Lin.plus Mist.kit q9 true q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
                                                                      (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 1)
                                                                      (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 4)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 4))) q19 (Tropic.Pack.times (Tropic.Pack.spot
                                                                      (Nat.pow 33 2)) 3) q21
                                                                    let q24 := Tropic.Op.sub Mist.kit q2 q7
                                                                    have q26 := fun (q23 : ¬Tropic.Good Mist.kit true false q24) => Iff.mp (Tropic.Op.ltNot Mist.kit q7 q2) l (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q7)
                                                                      (@Tropic.Step.sign_cover _ q24 q23))
                                                                    have q35 := Tropic.spot_intro Mist.kit q9 5 (Tropic.Op.sub Mist.kit q4 q8) 33 rfl rfl
                                                                    have q38 := Tropic.spot_intro Mist.kit q9 6 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q6)) 33 rfl rfl
                                                                    have q43 := fun (q41 : Tropic.Good Mist.kit true true q24) => Iff.mp (Tropic.Op.ltNot Mist.kit q7 q2) l (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q7) q41)
                                                                    have q44 := Mist.Rule.bridge_pn q2 q7 false q43 (Tropic.Step.pow_even Mist.kit q6 q7 2 rfl)
                                                                    have q46 := fun (q1 : ¬1 ≤ q2) => have q29 := (fun (q28 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q2)) => q1 (@Iff.mpr _ _
                                                                      (@Tropic.Op.leSub _ q3 q2) q28) :); have q33 := (fun (q27 : Tropic.Good Mist.kit true true q7) => have q30 := (Tropic.Step.of_zero Mist.kit q6 true (@Iff.mp _ _
                                                                      (@Tropic.Step.pow_zero_link _ q6 q7 3 rfl) (@Tropic.Step.sign_zero _ q7 (@Tropic.Step.pow_even _ q6 q7 2 rfl) q27)) :); have q31 := (Mist.Rule.bridge_nn q3 q6 true
                                                                      (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q6) (@And.left _ _ (@slack_basic E w))) q30 :); (Mist.Rule.bridge_pn q3 q2 false q29 (@And.left _ _
                                                                      (@Mist.Abs.basic _ _ _ x)) q31 :) :); have q34 := (Mist.Rule.bridge_l q2 q7 false (Classical.byContradiction q26) q33 :); have q36 := (Mist.Rule.bridge_pn q3 q2 false q29
                                                                      (@And.left _ _ (@Mist.Abs.basic _ _ _ x)) :); have q37 := (Mist.Rule.bridge_lr q3 q6 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q6) (@And.left _ _
                                                                      (@slack_basic E w))) q36 :); have q39 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))
                                                                      (Tropic.Lin.ofGood _ _ true q5 true _ _ q38 q37) 4 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 5))
                                                                      (Tropic.Lin.ofGood _ _ true q5 false _ _ q35 q34) _ q39 :);
                                                                      (Tropic.Lin.finish Mist.kit q9 true q5 true (Tropic.Pack.spot (Nat.pow 33 0)) (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                         (Tropic.Pack.spot (Nat.pow 33 4)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot
                                                                         (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
                                                                         (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 4))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 3))
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) 4)))
                                                                         (Tropic.Lin.plus _ _ _ _ _ q22 _ q40) 0 (@Tropic.checked _ q9 _ 33 rfl rfl) (Mist.Rule.bridge_s q3 q2 false q29 q44) :)
                                                                    exact Classical.byContradiction q46)))
    _ ≤ _ := by
      refine w.cauchy (partSet d (ypow i)) (fun j ↦ xpow j) c ?_ x ?_ (by simp [partSet])
      · intro j hj k hk eq
        change xpow j = xpow k at eq
        simp only [Finset.mem_coe, partSet, Finset.mem_filter] at hj hk
        exact Subtype.ext (by
          rw [← weight_eq (mem_weights.mp j.property).2,←weight_eq (mem_weights.mp k.property).2,
            hj.2,hk.2,eq])
      · intro y hy
        exact E.part_bound w c y (hy.symm ▸ l)
          (fun P h ↦ bound P (by rw [h,hy])) _ (by unfold ypow; omega)

lemma coeff_bound {A : ℝ}
    (h : ∀ x, w.v (∑ i, c i * E.T.mon d i x) / E.weight w d 0 x ≤ A) (i : Weight d) :
    w.v (c i) ≤ E.slack w ^ (4*d+2) * A := by
  rw [pow_add,pow_mul,show _ * E.slack w ^ 2 * A = E.slack w ^ 2 * (A*(E.slack w ^ 4)^d) by ring]
  apply E.cauchy_delta w
  intro P hp
  obtain ⟨x,rfl⟩ := pr_surjective P
  have a := h x
  rw [E.T.sum_mon_of_ne c hp,map_mul,map_pow,metric,mul_pow,
    weight_zero,Int.cast_natCast,Real.exp_nat_mul] at a
  rw [mul_right_comm, mul_div_cancel_right₀ _ (by positivity)] at a
  rwa [mul_comm]

set_option maxHeartbeats 4000000 in
lemma mon_bound {i} (hi : i ∈ weights d) (x) :
    w.v (E.T.mon d i x) ≤ E.slack w ^ (2*d) * E.weight w d 0 x := by
  let B := E.slack w ^ 2 * Real.exp (E.logN w (pr x))
  have a : w.v (E.T.sigma x) ≤ B := by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := DFunLike.coe (World.v w) (Theta.sigma E.T x)
                                        let q3 := slack E w
                                        let q4 := Tropic.Op.pow Mist.kit q3 2
                                        let q5 := Real.exp (E.logN w (DFunLike.coe pr x))
                                        let q6 := Real.log q5
                                        let q7 := Tropic.Op.add Mist.kit (Real.log q4) q6
                                        let q8 := Tropic.Op.mul Mist.kit q4 q5
                                        let q9 := Real.log q8
                                        let q10 := Tropic.Op.sub Mist.kit q7 q9
                                        let q11 := Real.log q2
                                        let q12 := Tropic.Op.sub Mist.kit q11 q9
                                        let q13 := E.delta w (DFunLike.coe pr x)
                                        let q14 := Real.log q13
                                        let q15 := Tropic.Op.add Mist.kit q14 q6
                                        let q16 := Tropic.Op.mul Mist.kit q13 q5
                                        let q17 := Real.log q16
                                        let q18 := Tropic.Op.sub Mist.kit q15 q17
                                        let q19 := Model.rho E.toModel w (DFunLike.coe pr x)
                                        let q20 := Real.log q19
                                        let q21 := Tropic.Op.add Mist.kit (Real.log q3) q20
                                        let q22 := Tropic.Op.mul Mist.kit q3 q19
                                        let q23 := Real.log q22
                                        let q24 := Tropic.Op.sub Mist.kit q21 q23
                                        let q25 := Tropic.Op.mul Mist.kit q3 q13
                                        let q26 := Real.log q25
                                        let q27 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q14) q26
                                        let q28 := Tropic.Step.one Mist.kit
                                        let q29 : (Tropic.Basis Mist.kit) := { base := 101, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q3)
                                                                                 (Tropic.fork Mist.kit 2 (fun h => q6) (Tropic.fork Mist.kit 3 (fun h => q7) fun h => q10))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q9)
                                                                                 (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q11)) (Tropic.fork Mist.kit 8 (fun h => q14) (Tropic.fork Mist.kit 9 (fun h => q15) fun h => q18))))
                                                                                 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 11 (fun h => q17) (Tropic.fork Mist.kit 12 (fun h => q20) fun h => q21))
                                          (Tropic.fork Mist.kit 14 (fun h => q24) (Tropic.fork Mist.kit 15 (fun h => q23) fun h => Tropic.Op.sub Mist.kit q14 q23))) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (fun h =>
                                          Tropic.Op.add Mist.kit (Real.log q3) q14) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q26)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit q20 q26) (Tropic.fork Mist.kit 21 (fun h =>
                                          Tropic.Op.sub Mist.kit q20 (Real.log q28)) fun h => Real.log q28)))) }
                                        have q30 := Tropic.spot_intro Mist.kit q29 0 (Real.log q4) 101 rfl rfl
                                        have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ (Tropic.spot_intro Mist.kit q29 2 q6 101 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q29 3 q7 101 rfl rfl) (@Eq.refl ℝ q7)
                                        have q32 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) 2
                                        have q33 := Tropic.Lin.radd Mist.kit q29 q10 (Tropic.Pack.spot (Nat.pow 101 4)) (Tropic.spot_intro Mist.kit q29 4 q10 101 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 101 5))
                                          (Tropic.spot_intro Mist.kit q29 5 q9 101 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 101 3)) (Tropic.spot_intro Mist.kit q29 3 q7 101 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
                                        have q34 := Tropic.Lin.rzTimes Mist.kit q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 4)) (Tropic.Pack.spot (Nat.pow 101 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 101 3)))) q33 2
                                        have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 101 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 101 rfl rfl) 1 2
                                          (@Mist.Rule.log_pow _ 2)) 2) _ (Tropic.Lin.rzPlus _ _ _ q32 _ q34)
                                        have q36 := Tropic.Lin.radd Mist.kit q29 q12 (Tropic.Pack.spot (Nat.pow 101 6)) (Tropic.spot_intro Mist.kit q29 6 q12 101 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 101 5))
                                          (Tropic.spot_intro Mist.kit q29 5 q9 101 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 101 7)) (Tropic.spot_intro Mist.kit q29 7 q11 101 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q9)
                                        have q37 := Tropic.Lin.rzNeg Mist.kit q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 6)) (Tropic.Pack.spot (Nat.pow 101 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 101 7)))) q36
                                        have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q37 2) _ (@Tropic.Lin.rzTimes _ q29 _ (@Tropic.Lin.radd _ q29 q14 _ (@Tropic.spot_intro _ q29 8 q14 101 rfl rfl) q6 _
                                          (Tropic.spot_intro Mist.kit q29 2 q6 101 rfl rfl) q15 _ (@Tropic.spot_intro _ q29 9 q15 101 rfl rfl) rfl) 2)
                                        have q39 := Tropic.spot_intro Mist.kit q29 10 q18 101 rfl rfl
                                        have q40 := Tropic.spot_intro Mist.kit q29 11 q17 101 rfl rfl
                                        have q41 := Tropic.Lin.radd Mist.kit q29 q18 (Tropic.Pack.spot (Nat.pow 101 10)) q39 q17 (Tropic.Pack.spot (Nat.pow 101 11)) q40 q15 (Tropic.Pack.spot (Nat.pow 101 9))
                                          (Tropic.spot_intro Mist.kit q29 9 q15 101 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q17)
                                        have q42 := Tropic.Lin.rzNeg Mist.kit q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 10)) (Tropic.Pack.spot (Nat.pow 101 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 101 9)))) q41
                                        have q43 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q29 7 q11 101 rfl rfl) _ _ q40 (Mist.Rule.eq_log _ _ (metric E w x))
                                        have q44 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q43) 2
                                        have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q42 2) _ q44
                                        have q46 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q45)
                                        have q47 := Tropic.spot_intro Mist.kit q29 14 q24 101 rfl rfl
                                        have q48 := Tropic.spot_intro Mist.kit q29 15 q23 101 rfl rfl
                                        have q49 := Tropic.spot_intro Mist.kit q29 13 q21 101 rfl rfl
                                        have q50 := Tropic.Lin.radd Mist.kit q29 q24 (Tropic.Pack.spot (Nat.pow 101 14)) q47 q23 (Tropic.Pack.spot (Nat.pow 101 15)) q48 q21 (Tropic.Pack.spot (Nat.pow 101 13)) q49
                                          (Tropic.Op.subRow Mist.kit q21 q23)
                                        have q51 := Tropic.Lin.rzNeg Mist.kit q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 14)) (Tropic.Pack.spot (Nat.pow 101 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 101 13)))) q50
                                        have q52 := Tropic.spot_intro Mist.kit q29 16 (Tropic.Op.sub Mist.kit q14 q23) 101 rfl rfl
                                        have q53 := Tropic.Lin.radd _ _ _ _ q52 _ _ q48 _ _ (Tropic.spot_intro Mist.kit q29 8 q14 101 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q23)
                                        have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q51 3) _ (Tropic.Lin.rzTimes _ _ _ q53 3)
                                        have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q29 _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 1 _ 101 rfl rfl) q20 _ (@Tropic.spot_intro _ q29 12 q20 101 rfl rfl) q21 _
                                          (@Tropic.spot_intro _ q29 13 q21 101 rfl rfl) rfl) 3) _ q54
                                        have q56 := Tropic.spot_intro Mist.kit q29 1 (Real.log q3) 101 rfl rfl
                                        have q57 := Tropic.Lin.radd _ _ _ _ q56 _ _ (Tropic.spot_intro Mist.kit q29 8 q14 101 rfl rfl) _ _ (@Tropic.spot_intro _ q29 17 _ 101 rfl rfl) rfl
                                        have q58 := Tropic.spot_intro Mist.kit q29 18 q27 101 rfl rfl
                                        have q59 := Tropic.spot_intro Mist.kit q29 19 q26 101 rfl rfl
                                        have q60 := Tropic.spot_intro Mist.kit q29 17 (Tropic.Op.add Mist.kit (Real.log q3) q14) 101 rfl rfl
                                        have q61 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q14) q26
                                        have q62 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q58 _ _ q59 _ _ q60 q61)
                                        have q63 := Tropic.spot_intro Mist.kit q29 12 q20 101 rfl rfl
                                        have q64 := Tropic.spot_intro Mist.kit q29 20 (Tropic.Op.sub Mist.kit q20 q26) 101 rfl rfl
                                        have q65 := Tropic.Lin.radd _ _ _ _ q64 _ _ q59 _ _ q63 (Tropic.Op.subRow Mist.kit q20 q26)
                                        have q66 := Tropic.spot_intro Mist.kit q29 22 (Real.log q28) 101 rfl rfl
                                        have q67 := Tropic.spot_intro Mist.kit q29 21 (Tropic.Op.sub Mist.kit q20 (Real.log q28)) 101 rfl rfl
                                        have q68 := Tropic.Lin.radd _ _ _ _ q67 _ _ q66 _ _ q63 (Tropic.Op.subRow Mist.kit q20 (Real.log q28))
                                        have q69 := Tropic.Lin.rzPlus _ _ _ q65 _ (Tropic.Lin.rzTimes _ _ _ q68 2)
                                        have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q57 _ q62) _ q69
                                        have q71 := Tropic.Lin.rzPlus _ _ _ q46 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q70)
                                        have q77 := fun (q75 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q75)
                                        have q78 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q3 q4 1 rfl) (Classical.byContradiction q77)
                                        have q81 := @Iff.mp (q19 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q19 q28)) (Tropic.Op.leSub Mist.kit q19 q28) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                                        have q83 := fun (q80 : ¬Tropic.Good Mist.kit true false q28) => Mist.Rule.bridge_np q19 q28 true q81 q80 (@And.left _ _ (@Model.rho_basic _ w _))
                                        have q84 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q28 q3)) (Tropic.Op.leSub Mist.kit q28 q3) (And.left (slack_basic E w))
                                        have q86 := fun (q79 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q28 q3 true q84 q79 (Classical.byContradiction q83)
                                        have q96 := fun (q94 : Tropic.Good Mist.kit false false q5) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q5 true q94)
                                        have q112 := Tropic.Step.of_zero Mist.kit (Real.log q28) true Real.log_one
                                        have q113 := Tropic.Lin.times Mist.kit q29 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 22))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q66 q112) 2
                                        have q164 := fun (q1 : ¬q2 ≤ B) => have q74 := (fun (q73 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q8)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q8) q73) :); have q93 := (fun
                                          (q72 : Tropic.Good Mist.kit false false q4) => have q87 := (Tropic.Step.prod_left Mist.kit q3 q13 q25 rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ q3 q4 1 rfl) q72) :);
                                          have q88 := (Mist.Rule.bridge_nn q19 q25 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 q25) (@And.right _ _ (@delta_compare E w _))) (Tropic.Step.of_zero _ _ true q87) :);
                                          have q89 := (Tropic.Step.prod_sign Mist.kit q3 q19 q22 (@Eq.refl ℝ q22) false true (Classical.byContradiction q86) q88 :); have q90 := (Mist.Rule.bridge_nn q13 q22 true (@Iff.mp _ _
                                          (@Tropic.Op.leSub _ q13 q22) (@And.left _ _ (@delta_compare E w _))) q89 :); have q91 := (Tropic.Step.prod_sign Mist.kit q13 q5 q16 (@Eq.refl ℝ q16) true false q90
                                          (Classical.byContradiction q77) :); have q92 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true (metric E w x)) q91 :);
                                          (Mist.Rule.bridge_pn q2 q8 false q74 q78 q92 :) :); have q97 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q93 q96) :); have q98 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                                          (Tropic.spot_intro Mist.kit q29 4 q10 101 rfl rfl) (Tropic.Step.of_zero Mist.kit q10 true q97) :); have q99 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 101 4))) q98 2 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q71) _ q99 :); have q108 := (fun (q101 : Tropic.Good Mist.kit false false q13) =>
                                          have q102 := (Tropic.Step.prod_right Mist.kit q3 q13 q25 rfl q101 :); have q103 := (Mist.Rule.bridge_nn q19 q25 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 q25) (@And.right _ _
                                          (@delta_compare E w _))) (Tropic.Step.of_zero _ _ true q102) :); have q104 := (Tropic.Step.prod_sign Mist.kit q3 q19 q22 (@Eq.refl ℝ q22) false true (Classical.byContradiction q86) q103 :);
                                          have q105 := (Mist.Rule.bridge_nn q13 q22 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 q22) (@And.left _ _ (@delta_compare E w _))) q104 :); have q106 := (Tropic.Step.prod_sign Mist.kit q13 q5 q16
                                          (@Eq.refl ℝ q16) true false q105 (Classical.byContradiction q77) :); have q107 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true
                                          (metric E w x)) q106 :); (Mist.Rule.bridge_pn q2 q8 false q74 q78 q107 :) :); have q109 := (Tropic.Step.prod_nz Mist.kit q13 q5 q16 rfl q108 q96 :);
                                          have q110 := (Tropic.Step.of_zero Mist.kit q18 false (Mist.Rule.log_mul _ _ _ rfl q109) :); have q111 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 101 10))
                                          (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q39 q110) 2 :); have q114 := (Tropic.Lin.plus Mist.kit q29 true q12 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 101 10)) 2) q111 (Tropic.Pack.times
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 22))) 2) q113 :); have q122 := (fun (q115 : Tropic.Good Mist.kit false false q3) =>
                                          have q116 := (Tropic.Step.prod_left Mist.kit q3 q13 q25 rfl q115 :); have q117 := (Mist.Rule.bridge_nn q19 q25 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 q25) (@And.right _ _ (@delta_compare E w _)))
                                          (Tropic.Step.of_zero _ _ true q116) :); have q118 := (Tropic.Step.prod_sign Mist.kit q3 q19 q22 (@Eq.refl ℝ q22) false true (Classical.byContradiction q86) q117 :);
                                          have q119 := (Mist.Rule.bridge_nn q13 q22 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 q22) (@And.left _ _ (@delta_compare E w _))) q118 :); have q120 := (Tropic.Step.prod_sign Mist.kit q13 q5 q16
                                          (@Eq.refl ℝ q16) true false q119 (Classical.byContradiction q77) :); have q121 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true
                                          (metric E w x)) q120 :); (Mist.Rule.bridge_pn q2 q8 false q74 q78 q121 :) :); have q128 := (fun (q123 : Tropic.Good Mist.kit false false q19) => have q124 := (Tropic.Step.prod_sign _ _ _ q22 rfl _ _
                                          (Classical.byContradiction q86) (Tropic.Step.of_zero Mist.kit q19 true q123) :); have q125 := (Mist.Rule.bridge_nn q13 q22 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 q22) (@And.left _ _
                                          (@delta_compare E w _))) q124 :); have q126 := (Tropic.Step.prod_sign Mist.kit q13 q5 q16 (@Eq.refl ℝ q16) true false q125 (Classical.byContradiction q77) :); have q127 := (@Iff.mpr
                                          (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true (metric E w x)) q126 :); (Mist.Rule.bridge_pn q2 q8 false q74 q78 q127 :) :);
                                          have q129 := (Tropic.Step.prod_nz Mist.kit q3 q19 q22 rfl q122 q128 :); have q130 := (Tropic.Step.of_zero Mist.kit q24 false (Mist.Rule.log_mul _ _ _ rfl q129) :);
                                          have q131 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 101 14)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q47 q130) 3 :); have q135 := (fun (q132 : Tropic.Good Mist.kit true true q13) =>
                                          have q133 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ q132 (Classical.byContradiction q77) :); have q134 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q16)
                                          (Mist.Rule.eq_sign _ _ true (metric E w x)) q133 :); (Mist.Rule.bridge_pn q2 q8 false q74 q78 q134 :) :); have q136 := (Mist.Rule.bridge_lr q13 q22 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 q22)
                                          (@And.left _ _ (@delta_compare E w _))) q135 :); have q137 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 16)))
                                          (Tropic.Lin.ofGood _ _ true q12 true _ _ q52 q136) 3 :); have q144 := (fun (q138 : Tropic.Good Mist.kit false false q25) => have q139 := (Mist.Rule.bridge_nn q19 q25 true (@Iff.mp _ _
                                          (@Tropic.Op.leSub _ q19 q25) (@And.right _ _ (@delta_compare E w _))) (Tropic.Step.of_zero _ _ true q138) :); have q140 := (Tropic.Step.prod_sign Mist.kit q3 q19 q22 (@Eq.refl ℝ q22) false true
                                          (Classical.byContradiction q86) q139 :); have q141 := (Mist.Rule.bridge_nn q13 q22 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 q22) (@And.left _ _ (@delta_compare E w _))) q140 :);
                                          have q142 := (Tropic.Step.prod_sign Mist.kit q13 q5 q16 (@Eq.refl ℝ q16) true false q141 (Classical.byContradiction q77) :); have q143 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
                                          (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true (metric E w x)) q142 :); (Mist.Rule.bridge_pn q2 q8 false q74 q78 q143 :) :); have q145 := (Tropic.Step.of_zero Mist.kit q27 false
                                          (Mist.Rule.log_mul _ _ _ rfl q144) :); have q146 := (Tropic.Lin.ofGood Mist.kit q29 true q12 false q27 (Tropic.Pack.spot (Nat.pow 101 18)) q58 q145 :); have q152 := (fun
                                          (q147 : Tropic.Good Mist.kit true true q19) => have q148 := (Tropic.Step.prod_sign _ _ _ q22 rfl _ _ (Classical.byContradiction q86) q147 :); have q149 := (Mist.Rule.bridge_nn q13 q22 true
                                          (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 q22) (@And.left _ _ (@delta_compare E w _))) q148 :); have q150 := (Tropic.Step.prod_sign Mist.kit q13 q5 q16 (@Eq.refl ℝ q16) true false q149
                                          (Classical.byContradiction q77) :); have q151 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true (metric E w x)) q150 :);
                                          (Mist.Rule.bridge_pn q2 q8 false q74 q78 q151 :) :); have q153 := (Mist.Rule.bridge_lr q19 q25 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 q25) (@And.right _ _ (@delta_compare E w _))) q152 :);
                                          have q154 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q67 (Mist.Rule.bridge_lr q19 q28 false q81 q152) :); have q155 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 101 21))) q154 2 :); have q156 := (Tropic.Lin.plus Mist.kit q29 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 20))) (Tropic.Lin.ofGood _ _ true q12 true _ _ q64 q153)
                                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 21))) 2) q155 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 101 18)) q146 _ q156 :);
                                          have q158 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q131 _ q137) _ q157 :); have q159 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q100 _ q114) _ q158 :);
                                          have q162 := (fun (q160 : Tropic.Good Mist.kit true true q8) => Tropic.Step.prod_nz _ _ _ _ rfl q93 q96 (Tropic.Step.sign_zero _ _ q78 q160) :);
                                          (Tropic.Lin.finish Mist.kit q29 true q12 true (Tropic.Pack.spot (Nat.pow 101 6)) (@Tropic.spot_intro _ _ 6 _ 101 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 101 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                             (Nat.pow 101 1)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 0)) (Tropic.Pack.spot (Nat.pow 101 2)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 3))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 4)) (Tropic.Pack.spot (Nat.pow 101 5)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 3)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 101 6)) (Tropic.Pack.spot (Nat.pow 101 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 7))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 101 8)) (Tropic.Pack.spot (Nat.pow 101 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 9)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 10)) (Tropic.Pack.spot (Nat.pow 101 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 9))))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 11))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 1)) (Tropic.Pack.spot (Nat.pow 101 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 13)))) 3) (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 14)) (Tropic.Pack.spot (Nat.pow 101 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 13))))) 3)
                                             (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 16)) (Tropic.Pack.spot (Nat.pow 101 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 8)))) 3)))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 1)) (Tropic.Pack.spot (Nat.pow 101 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 101 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 18)) (Tropic.Pack.spot (Nat.pow 101 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 101 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 20)) (Tropic.Pack.spot (Nat.pow 101 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 101 12)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 21)) (Tropic.Pack.spot (Nat.pow 101 22))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 101 12)))) 2))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 4))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 101 10)) 2)
                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 22))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 101 14)) 3) (Tropic.Pack.times
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 16))) 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 101 18)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 20)))
                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 101 21))) 2))))) q159 1 (@Tropic.checked _ q29 _ 101 rfl rfl) (Mist.Rule.bridge_s q2 q8 false q74 q162) :)
                                        exact Classical.byContradiction q164)
  have b : w.v (E.T.X x) ≤ B^2 := by
    have h := E.X_bounds w x
    dsimp only at h
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (Theta.X E.T x)
     let q3 := slack E w
     let q4 : ℝ := Tropic.Op.pow Mist.kit q3 2
     let q5 := E.logN w (DFunLike.coe pr x)
     let q6 := Real.exp q5
     let q7 : ℝ := Tropic.Op.add Mist.kit (Real.log q4) (Real.log q6)
     let q8 : ℝ := Tropic.Op.mul Mist.kit q4 q6
     let q9 : ℝ := Tropic.Op.sub Mist.kit q7 (Real.log q8)
     let q10 : ℝ := Tropic.Op.pow Mist.kit q8 2
     let q11 := Real.log q10
     let q12 := Real.log q2
     let q13 : ℝ := Tropic.Op.sub Mist.kit q12 q11
     let q14 : ℝ := Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q5
     let q15 := Real.exp q14
     let q16 := Real.log q15
     let q17 : ℝ := Tropic.Op.pow Mist.kit (DFunLike.coe (World.v w) (Theta.sigma E.T x)) 2
     let q18 : ℝ := Tropic.Op.sup Mist.kit q17 q2
     let q19 := Real.log q18
     let q20 : ℝ := Tropic.Op.add Mist.kit (Real.log q3) q19
     let q21 : ℝ := Tropic.Op.mul Mist.kit q3 q18
     let q22 := Real.log q21
     let q23 : ℝ := Tropic.Op.sub Mist.kit q20 q22
     let q24 : ℝ := Tropic.Op.add Mist.kit (Real.log q3) q16
     let q25 : ℝ := Tropic.Op.mul Mist.kit q3 q15
     let q26 := Real.log q25
     let q27 : ℝ := Tropic.Op.sub Mist.kit q24 q26
     let q28 : (Tropic.Basis Mist.kit) := { base := 169, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                              Real.log q6) (Tropic.fork Mist.kit 3 (fun h => q5) fun h => q7))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q9) (Tropic.fork Mist.kit 6 (fun h => Real.log q8) fun h => q11))
                                              (Tropic.fork Mist.kit 8 (fun h => q13) (Tropic.fork Mist.kit 9 (fun h => q12) fun h => q16)))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => q14) fun h =>
       Tropic.Op.sub Mist.kit q19 q12) (Tropic.fork Mist.kit 13 (fun h => q19) (Tropic.fork Mist.kit 14 (fun h => q20) fun h => q23))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => q22) (Tropic.fork Mist.kit 17 (fun h =>
       Tropic.Op.sub Mist.kit q16 q22) fun h => q24)) (Tropic.fork Mist.kit 19 (fun h => q27) (Tropic.fork Mist.kit 20 (fun h => q26) fun h => Tropic.Op.sub Mist.kit q19 q26)))) }
     have q29 := Tropic.spot_intro Mist.kit q28 0 (Real.log q4) 169 rfl rfl
     have q30 := Tropic.spot_intro Mist.kit q28 2 (Real.log q6) 169 rfl rfl
     have q31 := Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ (Tropic.spot_intro Mist.kit q28 4 q7 169 rfl rfl) (@Eq.refl ℝ q7)
     have q32 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) 4
     have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 169 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 169 rfl rfl) (@Real.log_exp _)) 4) _ q32
     have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 169 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 169 rfl rfl) 1 2 (@Mist.Rule.log_pow _ 2)) 4) _ q33
     have q35 := Tropic.spot_intro Mist.kit q28 6 (Real.log q8) 169 rfl rfl
     have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q28 5 q9 169 rfl rfl) _ _ q35 _ _ (Tropic.spot_intro Mist.kit q28 4 q7 169 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q8))
     have q37 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ q28 q11 _ (@Tropic.spot_intro _ q28 7 q11 169 rfl rfl) _ _ q35 1 2 (@Mist.Rule.log_pow q8 2)) 2
     have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q36 4) _ q37
     have q39 := Tropic.Lin.radd Mist.kit q28 q13 (Tropic.Pack.spot (Nat.pow 169 8)) (Tropic.spot_intro Mist.kit q28 8 q13 169 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 169 7)) (Tropic.spot_intro Mist.kit q28 7 q11 169 rfl rfl) q12
       (Tropic.Pack.spot (Nat.pow 169 9)) (Tropic.spot_intro Mist.kit q28 9 q12 169 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q11)
     have q40 := Tropic.Lin.rzNeg Mist.kit q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 8)) (Tropic.Pack.spot (Nat.pow 169 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 9)))) q39
     have q41 := Tropic.spot_intro Mist.kit q28 10 q16 169 rfl rfl
     have q42 := Tropic.spot_intro Mist.kit q28 11 q14 169 rfl rfl
     have q43 := Tropic.Lin.req Mist.kit q28 q16 (Tropic.Pack.spot (Nat.pow 169 10)) q41 q14 (Tropic.Pack.spot (Nat.pow 169 11)) q42 (Real.log_exp q14)
     have q44 := Tropic.Lin.rzNeg Mist.kit q28 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 11)))) q43
     have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q40 2) _ (Tropic.Lin.rzTimes _ _ _ q44 2)
     have q46 := Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q45)
     have q47 := Tropic.spot_intro Mist.kit q28 13 q19 169 rfl rfl
     have q48 := Tropic.spot_intro Mist.kit q28 12 (Tropic.Op.sub Mist.kit q19 q12) 169 rfl rfl
     have q49 := Tropic.Lin.radd _ _ _ _ q48 _ _ (Tropic.spot_intro Mist.kit q28 9 q12 169 rfl rfl) _ _ q47 (Tropic.Op.subRow Mist.kit q19 q12)
     have q50 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q49) 2
     have q51 := Tropic.Lin.rzPlus _ _ _ q50 _ (@Tropic.Lin.rzTimes _ q28 _ (@Tropic.Lin.radd _ q28 _ _ (@Tropic.spot_intro _ q28 1 _ 169 rfl rfl) q19 _ q47 q20 _ (@Tropic.spot_intro _ q28 14 q20 169 rfl rfl) rfl) 3)
     have q52 := Tropic.spot_intro Mist.kit q28 15 q23 169 rfl rfl
     have q53 := Tropic.spot_intro Mist.kit q28 16 q22 169 rfl rfl
     have q54 := Tropic.spot_intro Mist.kit q28 14 q20 169 rfl rfl
     have q55 := Tropic.Lin.radd Mist.kit q28 q23 (Tropic.Pack.spot (Nat.pow 169 15)) q52 q22 (Tropic.Pack.spot (Nat.pow 169 16)) q53 q20 (Tropic.Pack.spot (Nat.pow 169 14)) q54 (Tropic.Op.subRow Mist.kit q20 q22)
     have q56 := Tropic.Lin.rzNeg Mist.kit q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 15)) (Tropic.Pack.spot (Nat.pow 169 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 14)))) q55
     have q57 := Tropic.spot_intro Mist.kit q28 17 (Tropic.Op.sub Mist.kit q16 q22) 169 rfl rfl
     have q58 := Tropic.Lin.radd _ _ _ _ q57 _ _ q53 _ _ q41 (Tropic.Op.subRow Mist.kit q16 q22)
     have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q56 3) _ (Tropic.Lin.rzTimes _ _ _ q58 3)
     have q60 := Tropic.spot_intro Mist.kit q28 19 q27 169 rfl rfl
     have q61 := Tropic.spot_intro Mist.kit q28 20 q26 169 rfl rfl
     have q62 := Tropic.spot_intro Mist.kit q28 18 q24 169 rfl rfl
     have q63 := Tropic.Lin.radd Mist.kit q28 q27 (Tropic.Pack.spot (Nat.pow 169 19)) q60 q26 (Tropic.Pack.spot (Nat.pow 169 20)) q61 q24 (Tropic.Pack.spot (Nat.pow 169 18)) q62 (Tropic.Op.subRow Mist.kit q24 q26)
     have q64 := Tropic.Lin.rzNeg Mist.kit q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 19)) (Tropic.Pack.spot (Nat.pow 169 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 18)))) q63
     have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q28 _ (@Tropic.Lin.radd _ q28 _ _ (@Tropic.spot_intro _ q28 1 _ 169 rfl rfl) q16 _ q41 q24 _ (@Tropic.spot_intro _ q28 18 q24 169 rfl rfl) rfl) 5) _
       (Tropic.Lin.rzTimes _ _ _ q64 5)
     have q66 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q28 _ (@Tropic.Lin.rscale _ q28 q14 _ q42 q5 _ (@Tropic.spot_intro _ q28 3 q5 169 rfl rfl) 1 2 (@Mist.Rule.scaleLeft q5 q14 2 rfl))) 2
     have q67 := Tropic.spot_intro Mist.kit q28 21 (Tropic.Op.sub Mist.kit q19 q26) 169 rfl rfl
     have q68 := Tropic.Lin.radd _ _ _ _ q67 _ _ q61 _ _ q47 (Tropic.Op.subRow Mist.kit q19 q26)
     have q69 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q68 5) _ q66
     have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q51 _ q59) _ (Tropic.Lin.rzPlus _ _ _ q65 _ q69)
     have q71 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q70)
     have q74 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.X E.T x)
     have q75 := Mist.Rule.bridge_nn q18 q2 false (Tropic.Op.maxY Mist.kit q17 q2) (And.left q74)
     have q77 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q78 := Real.exp (2 * q5)
     let q79 := max (DFunLike.coe (World.v w) (Theta.sigma E.T x) ^ 2) q2
     have q80 := @Iff.mp (q78 ≤ q3 * q79) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q21)) (Tropic.Op.leSub Mist.kit q15 q21) (@And.left _ _ h)
     have q82 := fun (q73 : ¬Tropic.Good Mist.kit true false q3) => have q76 := (Tropic.Step.prod_sign Mist.kit q3 q18 q21 rfl true false (Tropic.Step.sign_cover _ _ q73) q75 :);
       (Mist.Rule.exp_pos _ (Mist.Rule.bridge_nn q15 q21 true q80 q76) :)
     have q85 := @Iff.mp (q79 ≤ q3 * q78) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q18 q25)) (Tropic.Op.leSub Mist.kit q18 q25) (@And.right _ _ h)
     have q89 := fun (q72 : Tropic.Good Mist.kit false false q4) => have q83 := (@Iff.mp (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q4 1 rfl) q72 :);
       have q84 := (Tropic.Step.prod_left Mist.kit q3 q15 q25 (@Eq.refl ℝ q25) q83 :); have q86 := (Mist.Rule.bridge_nn q18 q25 true q85 (Tropic.Step.of_zero Mist.kit q25 true q84) :); have q87 := (Tropic.Step.prod_sign Mist.kit q3 q18 q21
       (@Eq.refl ℝ q21) false true (Classical.byContradiction q82) q86 :); (Mist.Rule.exp_pos _ (Mist.Rule.bridge_nn q15 q21 true q80 q87) :)
     have q92 := fun (q90 : Tropic.Good Mist.kit false false q6) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q6 true q90)
     have q93 := Tropic.Step.prod_nz Mist.kit q4 q6 q8 (@Eq.refl ℝ q8) q89 q92
     have q94 := Tropic.Step.of_zero Mist.kit q9 true (Mist.Rule.log_mul _ _ _ rfl q93)
     have q95 := Tropic.Lin.ofGood Mist.kit q28 true q13 true q9 (Tropic.Pack.spot (Nat.pow 169 5)) (Tropic.spot_intro Mist.kit q28 5 q9 169 rfl rfl) q94
     have q96 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 5))) q95 4
     let q98 : ℝ := Tropic.Op.sub Mist.kit q2 q10
     have q111 := fun (q106 : Tropic.Good Mist.kit false false q3) => have q107 := (Tropic.Step.prod_left Mist.kit q3 q15 q25 rfl q106 :); have q108 := (Mist.Rule.bridge_nn q18 q25 true q85 (Tropic.Step.of_zero Mist.kit q25 true q107) :);
       have q109 := (Tropic.Step.prod_sign Mist.kit q3 q18 q21 (@Eq.refl ℝ q21) false true (Classical.byContradiction q82) q108 :); (Mist.Rule.exp_pos _ (Mist.Rule.bridge_nn q15 q21 true q80 q109) :)
     have q115 := fun (q112 : Tropic.Good Mist.kit false false q18) => have q113 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (Classical.byContradiction q82) (Tropic.Step.of_zero Mist.kit q18 true q112) :);
       (Mist.Rule.exp_pos _ (Mist.Rule.bridge_nn q15 q21 true q80 q113) :)
     have q116 := Tropic.Step.prod_nz Mist.kit q3 q18 q21 rfl q111 q115
     have q117 := Tropic.Step.of_zero Mist.kit q23 false (Mist.Rule.log_mul _ _ _ rfl q116)
     have q118 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 169 15)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q52 q117) 3
     have q119 := Mist.Rule.bridge_lr q15 q21 false q80 (Mist.Rule.exp_pos q14)
     have q120 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 17))) (Tropic.Lin.ofGood _ _ true q13 true _ _ q57 q119) 3
     have q125 := fun (q121 : Tropic.Good Mist.kit false false q25) => have q122 := (Mist.Rule.bridge_nn q18 q25 true q85 (Tropic.Step.of_zero Mist.kit q25 true q121) :); have q123 := (Tropic.Step.prod_sign Mist.kit q3 q18 q21
       (@Eq.refl ℝ q21) false true (Classical.byContradiction q82) q122 :); (Mist.Rule.exp_pos _ (Mist.Rule.bridge_nn q15 q21 true q80 q123) :)
     have q126 := Tropic.Step.of_zero Mist.kit q27 false (Mist.Rule.log_mul _ _ _ rfl q125)
     have q127 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 169 19)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q60 q126) 5
     have q131 := fun (q128 : Tropic.Good Mist.kit true true q18) => have q129 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (Classical.byContradiction q82) q128 :); (Mist.Rule.exp_pos _ (Mist.Rule.bridge_nn q15 q21 true q80 q129) :)
     have q132 := Tropic.Lin.ofGood _ _ true q13 true _ _ q67 (Mist.Rule.bridge_lr q18 q25 false q85 q131)
     have q133 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 21))) q132 5
     have q134 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q118 _ q120) _ (Tropic.Lin.plus _ _ _ _ _ q127 _ q133)
     have q136 := Tropic.Step.pow_zero_link Mist.kit q8 q10 1 (@Eq.refl ℝ q10)
     have q140 := fun (q135 : Tropic.Good Mist.kit true true q10) => have q137 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit q8 q10 1 rfl) q135 :); have q138 := (@Iff.mp (Tropic.Good Mist.kit false false q10)
       (Tropic.Good Mist.kit false false q8) q136 q137 :); (Tropic.Step.prod_nz Mist.kit q4 q6 q8 (@Eq.refl ℝ q8) q89 q92 q138 :)
     have q142 := fun (q1 : (¬q2 ≤ B ^ 2 :)) => have q100 := (fun (q97 : Tropic.Good Mist.kit true true q98) => have q99 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q98) (Tropic.Op.leSub Mist.kit q2 q10) q97 :); (q1 q99 :) :);
       have q101 := (Mist.Rule.bridge_pn q2 q10 false q100 (Tropic.Step.pow_even Mist.kit q8 q10 1 rfl) :); have q102 := (Mist.Rule.bridge_l q18 q2 false (Tropic.Op.maxY Mist.kit q17 q2) q101 :);
       have q103 := (Tropic.Lin.ofGood _ _ true q13 false _ _ q48 q102 :); have q104 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 169 12)) q103 2 :); have q105 := (Tropic.Lin.plus _ _ _ _ _ q71 _
       (Tropic.Lin.plus _ _ _ _ _ q96 _ q104) :); (Tropic.Lin.finish Mist.kit q28 true q13 true (Tropic.Pack.spot (Nat.pow 169 8)) (@Tropic.spot_intro _ _ 8 _ 169 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 169 1)) 2))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 3)))) 4)
                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 0)) (Tropic.Pack.spot (Nat.pow 169 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 169 4))))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 5)) (Tropic.Pack.spot (Nat.pow 169 6)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 4)))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 7)) 1) (Tropic.Pack.swap
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 6)) 2))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 169 8)) (Tropic.Pack.spot (Nat.pow 169 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 9))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 169 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 11))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 12)) (Tropic.Pack.spot (Nat.pow 169 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 13))))) 2) (Tropic.Pack.times
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 1)) (Tropic.Pack.spot (Nat.pow 169 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 14)))) 3)) (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 15)) (Tropic.Pack.spot (Nat.pow 169 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 169 14))))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 17)) (Tropic.Pack.spot (Nat.pow 169 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 169 10)))) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 1)) (Tropic.Pack.spot (Nat.pow 169 10)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 18)))) 5) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 19)) (Tropic.Pack.spot
                                                     (Nat.pow 169 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 18))))) 5)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 169 21)) (Tropic.Pack.spot (Nat.pow 169 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 13)))) 5) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 169 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 3)) 2)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 169 5))) 4) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 12)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 169 15)) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 17))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 19)) 5)
                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 21))) 5)))) (Tropic.Lin.plus _ _ _ _ _ q105 _ q134) 1 (@Tropic.checked _ q28 _ 169 rfl rfl)
                                                     (Mist.Rule.bridge_s q2 q10 false q100 q140) :)
     exact Classical.byContradiction q142)
  have c : w.v (E.T.Y x) ≤ B^3 := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := DFunLike.coe (World.v w) (Theta.Y E.T x)
                                      let q3 := slack E w
                                      let q4 : ℝ := Tropic.Op.pow Mist.kit q3 2
                                      let q5 := E.logN w (DFunLike.coe pr x)
                                      let q6 := Real.exp q5
                                      let q7 : ℝ := Tropic.Op.add Mist.kit (Real.log q4) (Real.log q6)
                                      let q8 : ℝ := Tropic.Op.mul Mist.kit q4 q6
                                      let q9 := Real.log q8
                                      let q10 : ℝ := Tropic.Op.sub Mist.kit q7 q9
                                      let q11 : ℝ := Tropic.Op.pow Mist.kit q8 3
                                      let q12 := Real.log q11
                                      let q13 := Real.log q2
                                      let q14 : ℝ := Tropic.Op.sub Mist.kit q13 q12
                                      let q15 : ℝ := Tropic.Op.pow Mist.kit q3 5
                                      let q16 : ℝ := Tropic.Op.mul Mist.kit (Mist.Rule.nat 3) q5
                                      let q17 := Real.exp q16
                                      let q18 := Real.log q17
                                      let q19 : ℝ := Tropic.Op.add Mist.kit (Real.log q15) q18
                                      let q20 : ℝ := Tropic.Op.mul Mist.kit q15 q17
                                      let q21 := Real.log q20
                                      let q22 : ℝ := Tropic.Op.sub Mist.kit q19 q21
                                      let q23 : ℝ := Tropic.Step.one Mist.kit
                                      let q24 : (Tropic.Basis Mist.kit) := { base := 73, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q3)
                                                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q6) fun h => q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q7) fun h => q10) (Tropic.fork Mist.kit 6
                                                                               (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => q12) fun h => q14)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q13)
                                        fun h => Real.log q15) (Tropic.fork Mist.kit 11 (fun h => q18) (Tropic.fork Mist.kit 12 (fun h => q16) fun h => q19))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => q22) fun h => q21)
                                        (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit q13 q21) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q23) (Real.log q3)) fun h => Real.log q23)))) }
                                      have q25 := Tropic.spot_intro Mist.kit q24 0 (Real.log q4) 73 rfl rfl
                                      have q26 := Tropic.spot_intro Mist.kit q24 2 (Real.log q6) 73 rfl rfl
                                      have q27 := Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ (Tropic.spot_intro Mist.kit q24 4 q7 73 rfl rfl) (@Eq.refl ℝ q7)
                                      have q28 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) 3
                                      have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 73 rfl rfl) (@Real.log_exp _)) 3) _ q28
                                      have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 73 rfl rfl) 1 2
                                        (@Mist.Rule.log_pow _ 2)) 3) _ q29
                                      have q31 := Tropic.Lin.rscale Mist.kit q24 q12 (Tropic.Pack.spot (Nat.pow 73 7)) (Tropic.spot_intro Mist.kit q24 7 q12 73 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 73 6))
                                        (Tropic.spot_intro Mist.kit q24 6 q9 73 rfl rfl) 1 3 (Mist.Rule.log_pow q8 3)
                                      have q32 := Tropic.Lin.radd Mist.kit q24 q14 (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.spot_intro Mist.kit q24 8 q14 73 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 73 7))
                                        (Tropic.spot_intro Mist.kit q24 7 q12 73 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.spot_intro Mist.kit q24 9 q13 73 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q12)
                                      have q33 := Tropic.Lin.rzNeg Mist.kit q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.Pack.spot (Nat.pow 73 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 73 9)))) q32
                                      have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 5 q10 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 6 q9 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 4 q7 73 rfl rfl)
                                        (Tropic.Op.subRow Mist.kit q7 q9)
                                      have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q34 3) _ (Tropic.Lin.rzPlus _ _ _ q31 _ q33)
                                      have q36 := Tropic.spot_intro Mist.kit q24 10 (Real.log q15) 73 rfl rfl
                                      have q37 := Tropic.Lin.radd _ _ _ _ q36 _ _ (Tropic.spot_intro Mist.kit q24 11 q18 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 13 q19 73 rfl rfl) rfl
                                      have q38 := Tropic.Lin.req Mist.kit q24 q18 (Tropic.Pack.spot (Nat.pow 73 11)) (Tropic.spot_intro Mist.kit q24 11 q18 73 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 73 12))
                                        (Tropic.spot_intro Mist.kit q24 12 q16 73 rfl rfl) (Real.log_exp q16)
                                      have q39 := Tropic.Lin.rzNeg Mist.kit q24 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 12)))) q38
                                      have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.rscale _ q24 _ _ (@Tropic.spot_intro _ q24 10 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q24 1 _ 73 rfl rfl) 1 5
                                        (@Mist.Rule.log_pow q3 5))) _ (Tropic.Lin.rzPlus _ _ _ q39 _ q37)
                                      have q41 := Tropic.Lin.radd Mist.kit q24 q22 (Tropic.Pack.spot (Nat.pow 73 14)) (Tropic.spot_intro Mist.kit q24 14 q22 73 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 73 15))
                                        (Tropic.spot_intro Mist.kit q24 15 q21 73 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 73 13)) (Tropic.spot_intro Mist.kit q24 13 q19 73 rfl rfl) (Tropic.Op.subRow Mist.kit q19 q21)
                                      have q42 := Tropic.Lin.rzNeg Mist.kit q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 14)) (Tropic.Pack.spot (Nat.pow 73 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 73 13)))) q41
                                      have q43 := Tropic.spot_intro Mist.kit q24 16 (Tropic.Op.sub Mist.kit q13 q21) 73 rfl rfl
                                      have q44 := Tropic.Lin.radd _ _ _ _ q43 _ _ (Tropic.spot_intro Mist.kit q24 15 q21 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 9 q13 73 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q21)
                                      have q45 := Tropic.spot_intro Mist.kit q24 1 (Real.log q3) 73 rfl rfl
                                      have q46 := Tropic.spot_intro Mist.kit q24 18 (Real.log q23) 73 rfl rfl
                                      have q47 := Tropic.Op.subRow Mist.kit (Real.log q23) (Real.log q3)
                                      have q48 := Tropic.spot_intro Mist.kit q24 17 (Tropic.Op.sub Mist.kit (Real.log q23) (Real.log q3)) 73 rfl rfl
                                      have q49 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q24 12 q16 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 3 q5 73 rfl rfl) _ _ (Mist.Rule.scaleLeft _ _ _ (@Eq.refl ℝ q16))
                                      have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q45 _ _ q46 q47) _ (Tropic.Lin.rzNeg _ _ _ q49)
                                      have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q42 _ q44) _ q50
                                      have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q35) _ (Tropic.Lin.rzPlus _ _ _ q40 _ q51)
                                      let q55 : ℝ := Tropic.Op.sub Mist.kit q2 q11
                                      have q60 := fun (q58 : ¬Tropic.Good Mist.kit true false q6) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q58)
                                      have q61 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q3 q4 1 rfl) (Classical.byContradiction q60)
                                      have q62 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q8 q11 1 rfl false) q61
                                      have q67 := fun (q65 : ¬Tropic.Good Mist.kit true false q17) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q65)
                                      have q69 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                      have q70 := @Iff.mp (q2 ≤ q3 ^ 5 * Real.exp (3 * q5) :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q20)) (Tropic.Op.leSub Mist.kit q2 q20) (Y_bound E w x)
                                      have q75 := fun (q73 : Tropic.Good Mist.kit false false q6) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q6 true q73)
                                      have q88 := fun (q86 : Tropic.Good Mist.kit false false q17) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q17 true q86)
                                      have q94 := Tropic.Step.of_zero Mist.kit (Real.log q23) false Real.log_one
                                      have q95 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q23 q3)) (Tropic.Op.leSub Mist.kit q23 q3) (And.left (slack_basic E w))
                                      have q96 := Mist.Rule.bridge_lr q23 q3 false q95 (Tropic.Step.pos_one Mist.kit)
                                      have q97 := Tropic.Lin.plus Mist.kit q24 true q14 (Tropic.Pack.spot (Nat.pow 73 18)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q46 q94) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 17)))
                                        (Tropic.Lin.ofGood _ _ true q14 true _ _ q48 q96)
                                      have q101 := Tropic.Step.pow_zero_link Mist.kit q8 q11 2 (@Eq.refl ℝ q11)
                                      have q106 := fun (q1 : (¬q2 ≤ B ^ 3 :)) => have q57 := (fun (q54 : Tropic.Good Mist.kit true true q55) => have q56 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q55)
                                        (Tropic.Op.leSub Mist.kit q2 q11) q54 :); (q1 q56 :) :); have q72 := (fun (q53 : Tropic.Good Mist.kit false false q4) => have q63 := (@Iff.mp (Tropic.Good Mist.kit false false q4)
                                        (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q4 1 rfl) q53 :); have q64 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q15 2 rfl true)
                                        (Tropic.Step.of_zero Mist.kit q3 true q63) :); have q68 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q64 (Classical.byContradiction q67) :); (Mist.Rule.bridge_pn q2 q11 false q57 q62
                                        (Mist.Rule.bridge_nn q2 q20 true q70 q68) :) :); have q76 := (Tropic.Step.prod_nz Mist.kit q4 q6 q8 (@Eq.refl ℝ q8) q72 q75 :); have q77 := (Tropic.Step.of_zero Mist.kit q10 true
                                        (Mist.Rule.log_mul _ _ _ rfl q76) :); have q78 := (Tropic.Lin.ofGood Mist.kit q24 true q14 true q10 (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.spot_intro Mist.kit q24 5 q10 73 rfl rfl) q77 :);
                                        have q79 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 5))) q78 3 :); have q85 := (fun (q80 : Tropic.Good Mist.kit false false q15) => have q81 := (@Iff.mp
                                        (Tropic.Good Mist.kit false false q15) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q15 4 rfl) q80 :); have q82 := (Iff.mpr
                                        (Tropic.Step.pow_odd Mist.kit q3 q15 2 rfl true) (Tropic.Step.of_zero Mist.kit q3 true q81) :); have q83 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q82 (Classical.byContradiction q67) :);
                                        (Mist.Rule.bridge_pn q2 q11 false q57 q62 (Mist.Rule.bridge_nn q2 q20 true q70 q83) :) :); have q89 := (Tropic.Step.prod_nz Mist.kit q15 q17 q20 (@Eq.refl ℝ q20) q85 q88 :);
                                        have q90 := (Tropic.Step.of_zero Mist.kit q22 false (Mist.Rule.log_mul _ _ _ rfl q89) :); have q91 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro Mist.kit q24 14 q22 73 rfl rfl) q90 :);
                                        have q92 := (Tropic.Lin.plus _ _ _ _ _ q79 (Tropic.Pack.spot (Nat.pow 73 14)) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q52) _ q92 :);
                                        have q98 := (Mist.Rule.bridge_lr q2 q20 false q70 (Mist.Rule.bridge_pn q2 q11 false q57 q62) :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 16)))
                                        (Tropic.Lin.ofGood _ _ true q14 true _ _ q43 q98) _ q97 :); have q104 := (fun (q100 : Tropic.Good Mist.kit true true q11) => have q102 := (@Iff.mp (Tropic.Good Mist.kit false false q11)
                                        (Tropic.Good Mist.kit false false q8) q101 (Tropic.Step.sign_zero _ _ q62 q100) :); (Tropic.Step.prod_nz Mist.kit q4 q6 q8 (@Eq.refl ℝ q8) q72 q75 q102 :) :);
                                        (Tropic.Lin.finish Mist.kit q24 true q14 true (Tropic.Pack.spot (Nat.pow 73 8)) (@Tropic.spot_intro _ _ 8 _ 73 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 1)) 2))) 3)
                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 3)))) 3) (Tropic.Pack.times (Tropic.Pack.swap
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 0)) (Tropic.Pack.spot (Nat.pow 73 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4))))) 3))) (Tropic.Pack.plus
                                           (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.spot (Nat.pow 73 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4)))) 3)
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 6)) 3))) (Tropic.Pack.swap
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.Pack.spot (Nat.pow 73 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 9)))))))) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 1)) 5))))
                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 73 10)) (Tropic.Pack.spot (Nat.pow 73 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 14)) (Tropic.Pack.spot (Nat.pow 73 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 13))))) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 16)) (Tropic.Pack.spot (Nat.pow 73 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 73 17)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                           (Nat.pow 73 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 3)) 3)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 5))) 3)
                                           (Tropic.Pack.spot (Nat.pow 73 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 18)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 73 17)))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q99) 0 (@Tropic.checked _ q24 _ 73 rfl rfl) (Mist.Rule.bridge_s q2 q11 false q57 q104) :)
                                      exact Classical.byContradiction q106)
  rw [weight_zero,Int.cast_natCast,Real.exp_nat_mul,pow_mul,←mul_pow,
    Theta.mon,map_mul,map_mul,map_pow,map_pow,map_pow]
  change _ ≤ B^d
  have hB : 0 ≤ B := by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := Tropic.Step.pow_even Mist.kit (slack E w) (Tropic.Op.pow Mist.kit (slack E w) 2) 1 rfl
                         have q5 := fun (q3 : ¬Tropic.Good Mist.kit true false (Real.exp (E.logN w (DFunLike.coe pr x)))) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q3)
                         have q6 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q2 (Classical.byContradiction q5)
                         exact Classical.byContradiction (fun (q1 : ¬0 ≤ B) => q1 q6))
  calc
    _ ≤ B^(d-i) * (B^2)^xpow i * (B^3)^ypow i := by
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (w.v.nonneg _) a _)
        (pow_le_pow_left₀ (w.v.nonneg _) b _) (pow_nonneg (w.v.nonneg _) _) (pow_nonneg hB _))
        (pow_le_pow_left₀ (w.v.nonneg _) c _) (pow_nonneg (w.v.nonneg _) _) (by positivity)
    _ = B^d := by
      rw [mul_assoc,←pow_mul,←pow_mul,←pow_add,weight_eq (mem_weights.mp hi).2,
        ←pow_add,Nat.sub_add_cancel (mem_weights.mp hi).1]

end Geo
end OAI.NumberTheory.RankCircuits.EC
