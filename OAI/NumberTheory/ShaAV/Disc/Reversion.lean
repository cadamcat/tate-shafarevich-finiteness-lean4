-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Analytic.Gauss
public import OAI.NumberTheory.ShaAV.MX.Path.Formal

/-!
# Effective reversion of multivariate series

Suppose the linear part is the identity. Bounds on the inverse are
propagated through the coefficient-stabilizing iteration defining the
formal inverse. In the nonarchimedean, unit-radius case there is no loss
of radius.
-/

public section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries Filter

variable {ι : Type*} [Finite ι] (w : World)
  {f : ι → MvPowerSeries ι ℂ}

lemma gauss_revert (hf : Unipotent f) {r B s : ℝ}
    (hr : 0 < r) (hrB : r ≤ B)
    (hg : ∀ i, w.Gauss (fun _ => r) (f i) B)
    (hs : 0 < s) (hsmall : s ≤ r ^ 2 / (w.loss 8 * B)) (i : ι) :
    w.Gauss (fun _ => s) (revert f i) (w.loss 2 * s) := by
  have hs' : 0 < w.loss 2 * s := by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q3 := loss w 2
                                     have q5 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                                     have q10 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) s
                                     have q12 := fun (q9 : Tropic.Good Mist.kit false false s) => @Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q10 hs (Tropic.Step.of_zero Mist.kit s true q9)
                                     have q15 := fun (q13 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q13)
                                     have q19 := fun (q17 : ¬Tropic.Good Mist.kit true false s) => @Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q10 hs (Tropic.Step.sign_cover _ _ q17)
                                     let q20 : ℝ := Tropic.Op.mul Mist.kit q3 s
                                     have q23 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q20
                                     have q36 := fun (q34 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q34)
                                     have q44 := fun (q1 : ¬0 < q3 * s) => have q25 := (fun (q22 : ¬Tropic.Good Mist.kit true true q20) => have q24 := (@Iff.mpr (0 < q3 * s) (¬Tropic.Good Mist.kit true true q20) q23 q22 :); (q1 q24 :) :);
                                       have q31 := (fun (q4 : ¬(q3 = 2 ∧ ¬Mist.Ultra (v w))) => have q6 := (And.left (@Tropic.Op.orElim _ _ (@loss_cases w _) q4) :); have q7 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false
                                       (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q5 q6 :); have q16 := (Mist.Rule.bridge_nn q3 (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q7)
                                       (Classical.byContradiction q15) :); have q21 := (Tropic.Step.prod_sign Mist.kit q3 s q20 (@Eq.refl ℝ q20) false false q16 (Classical.byContradiction q19) :); have q26 := (Tropic.Step.sign_zero _ _ q21
                                       (Classical.byContradiction q25) :); have q28 := (fun (q8 : ¬Tropic.Good Mist.kit false false q3) => Tropic.Step.prod_nz Mist.kit q3 s q20 rfl q8 q12 q26 :);
                                       have q29 := (Tropic.Step.of_zero Mist.kit q3 true (Classical.byContradiction q28) :); (Mist.Rule.bridge_np q3 (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q7)
                                       (Tropic.Step.pos_one Mist.kit) q29 :) :); have q32 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2))
                                       (And.left (Classical.byContradiction q31)) :); have q37 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q32) (Classical.byContradiction q36) :);
                                       have q38 := (Tropic.Step.prod_sign Mist.kit q3 s q20 (@Eq.refl ℝ q20) false false q37 (Classical.byContradiction q19) :); have q39 := (Tropic.Step.sign_zero _ _ q38 (Classical.byContradiction q25) :);
                                       have q41 := (fun (q33 : ¬Tropic.Good Mist.kit false false q3) => Tropic.Step.prod_nz Mist.kit q3 s q20 rfl q33 q12 q39 :); have q42 := (Tropic.Step.of_zero Mist.kit q3 true
                                       (Classical.byContradiction q41) :); (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q32) (Mist.Rule.pos_nat 0) q42 :)
                                     exact Classical.byContradiction q44)
  have hcut (j : ι) (d : ι →₀ ℕ) (hd : d.degree < 2) :
      coeff d (f j - X j) = 0 := by
    rw [map_sub]
    rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with h|h
    · rw [(Finsupp.degree_eq_zero_iff d).mp h, coeff_zero_eq_constantCoeff, hf.cc]
      simp
    · obtain ⟨k, rfl⟩ : d ∈ Set.range (fun a => Finsupp.single a 1) := by
        rw [Finsupp.range_single_one]
        exact h
      rw [hf.lin, sub_self]
  have hg' (j) : w.Gauss (fun _ => w.loss 2 * s) (f j - X j) s := by
    have ha : 0 < w.loss 2 * s / r := div_pos hs' hr
    have ha' : w.loss 2 * s / r ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q3 := loss w 2
                                           let q5 : ℝ := Tropic.Op.mul Mist.kit q3 s
                                           let q6 : ℝ := Tropic.Op.div Mist.kit q5 r
                                           let q7 : ℝ := Tropic.Step.one Mist.kit
                                           let q8 : ℝ := Tropic.Op.sub Mist.kit q6 q7
                                           have q15 := fun (q13 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q13)
                                           let q18 := Real.log q6
                                           let q19 : ℝ := Tropic.Op.sub Mist.kit q18 (Real.log q7)
                                           let q20 : ℝ := Tropic.Op.pow Mist.kit r 2
                                           have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                           let q22 := loss w 8
                                           let q23 : ℝ := Tropic.Op.mul Mist.kit q22 B
                                           let q24 : ℝ := Tropic.Op.div Mist.kit q20 q23
                                           let q25 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q7)
                                           let q26 : ℝ := Tropic.Op.sub Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2))
                                           let q27 : (Tropic.Basis Mist.kit) := { base := 9612992967, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                    Real.log q3) fun h => Real.log s) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log s)) fun h => Tropic.Op.sub Mist.kit
                                                                                    (Tropic.Op.add Mist.kit (Real.log q3) (Real.log s)) (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log
                                                                                    (Tropic.Op.inv Mist.kit r)) (Tropic.fork Mist.kit 6 (fun h => Real.log r) (Tropic.fork Mist.kit 7 (fun h => Tropic.Step.zero Mist.kit) fun h =>
                                                                                    Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit r)))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
                                                                                    (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit r))) q18) fun h => q18) (Tropic.fork Mist.kit 11
                                                                                    (fun h => q19) fun h => Real.log q7)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log r) (Real.log B)) fun h =>
                                                                                    Real.log B) (Tropic.fork Mist.kit 15 (fun h => Real.log q20) (Tropic.fork Mist.kit 16 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q22)
                                                                                    (Real.log B)))))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                             (Tropic.Op.add Mist.kit (Real.log q22) (Real.log B)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.inv Mist.kit q23)) fun h =>
                                             Tropic.Op.add Mist.kit (Real.log q20) (Real.log (Tropic.Op.inv Mist.kit q23)))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                             (Real.log q20) (Real.log (Tropic.Op.inv Mist.kit q23))) (Real.log q24)) fun h => Real.log q24) (Tropic.fork Mist.kit 24 (fun h => Tropic.Op.sub Mist.kit (Real.log s) (Real.log q24))
                                             (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q7))))) (Tropic.fork Mist.kit 31
                                             (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 29 (fun h =>
                                             Mist.Rule.scale 69314 q7) (Tropic.fork Mist.kit 30 (fun h => q7) fun h => q25))) (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Mist.Rule.scale 69315 q7) fun h =>
                                             Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q7)) (Tropic.fork Mist.kit 34 (fun h => q26) (Tropic.fork Mist.kit 35 (fun h => Real.log
                                             (Mist.Rule.nat 8)) fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log (Mist.Rule.nat 8))))))) }
                                           have q28 := Tropic.spot_intro Mist.kit q27 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log s)) (Real.log q5)) 9612992967 rfl rfl
                                           have q29 := Tropic.spot_intro Mist.kit q27 4 (Real.log q5) 9612992967 rfl rfl
                                           have q30 := Tropic.spot_intro Mist.kit q27 2 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log s)) 9612992967 rfl rfl
                                           have q31 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log s)) (Real.log q5)
                                           have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q31)
                                           have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9612992967 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9612992967 rfl rfl) _ _
                                             (@Tropic.spot_intro _ _ 2 _ 9612992967 rfl rfl) rfl) 50000) _ (Tropic.Lin.rzTimes _ _ _ q32 50000)
                                           have q34 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 5 _ 9612992967 rfl rfl) _ _
                                             (@Tropic.spot_intro _ q27 6 _ 9612992967 rfl rfl) _ _ (@Tropic.spot_intro _ q27 7 _ 9612992967 rfl rfl) (@Mist.Rule.log_inv r))) 50000
                                           have q35 := Tropic.spot_intro Mist.kit q27 10 q18 9612992967 rfl rfl
                                           have q36 := Tropic.spot_intro Mist.kit q27 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit r))) q18) 9612992967 rfl rfl
                                           have q37 := Tropic.spot_intro Mist.kit q27 8 (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit r))) 9612992967 rfl rfl
                                           have q38 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit r))) q18
                                           have q39 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q35 _ _ q37 q38)
                                           have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q27 _ (@Tropic.Lin.radd _ q27 _ _ q29 _ _ (@Tropic.spot_intro _ q27 5 _ 9612992967 rfl rfl) _ _
                                             (@Tropic.spot_intro _ q27 8 _ 9612992967 rfl rfl) rfl) 50000) _ (Tropic.Lin.rzTimes _ _ _ q39 50000)
                                           have q41 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q40)
                                           have q42 := Tropic.spot_intro Mist.kit q27 11 q19 9612992967 rfl rfl
                                           have q43 := Tropic.spot_intro Mist.kit q27 12 (Real.log q7) 9612992967 rfl rfl
                                           have q44 := Tropic.Lin.radd _ _ _ _ q42 _ _ q43 _ _ q35 (Tropic.Op.subRow Mist.kit q18 (Real.log q7))
                                           have q45 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q44) 50000
                                           have q46 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.rscale _ q27 _ _ (@Tropic.spot_intro _ q27 15 _ 9612992967 rfl rfl) _ _
                                             (@Tropic.spot_intro _ q27 6 _ 9612992967 rfl rfl) 1 2 (@Mist.Rule.log_pow r 2))) 50000
                                           have q47 := Tropic.spot_intro Mist.kit q27 13 (Tropic.Op.sub Mist.kit (Real.log r) (Real.log B)) 9612992967 rfl rfl
                                           have q48 := Tropic.spot_intro Mist.kit q27 14 (Real.log B) 9612992967 rfl rfl
                                           have q49 := Tropic.spot_intro Mist.kit q27 6 (Real.log r) 9612992967 rfl rfl
                                           have q50 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log B)
                                           have q51 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ q49 q50) 50000
                                           have q52 := Tropic.Lin.rzPlus _ _ _ q45 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q46)
                                           have q53 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 16 _ 9612992967 rfl rfl) _ _ q48 _ _
                                             (@Tropic.spot_intro _ q27 17 _ 9612992967 rfl rfl) rfl)) 50000
                                           have q54 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 20 _ 9612992967 rfl rfl) _ _
                                             (@Tropic.spot_intro _ q27 19 _ 9612992967 rfl rfl) _ _ (@Tropic.spot_intro _ q27 7 _ 9612992967 rfl rfl) (@Mist.Rule.log_inv q23))) 50000
                                           have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 18 _ 9612992967 rfl rfl) _ _
                                             (@Tropic.spot_intro _ q27 19 _ 9612992967 rfl rfl) _ _ (@Tropic.spot_intro _ q27 17 _ 9612992967 rfl rfl) (@Tropic.Op.subRow _ _ _)) 50000) _ q54
                                           have q56 := Tropic.Lin.rzPlus _ _ _ q52 _ (Tropic.Lin.rzPlus _ _ _ q53 _ q55)
                                           have q57 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 22 _ 9612992967 rfl rfl) _ _
                                             (@Tropic.spot_intro _ q27 23 _ 9612992967 rfl rfl) _ _ (@Tropic.spot_intro _ q27 21 _ 9612992967 rfl rfl) (@Tropic.Op.subRow _ _ _))) 50000
                                           have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 15 _ 9612992967 rfl rfl) _ _
                                             (@Tropic.spot_intro _ q27 20 _ 9612992967 rfl rfl) _ _ (@Tropic.spot_intro _ q27 21 _ 9612992967 rfl rfl) rfl) 50000) _ q57
                                           have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.rscale _ q27 _ _ (@Tropic.spot_intro _ q27 27 _ 9612992967 rfl rfl) _ _
                                             (@Tropic.spot_intro _ q27 28 _ 9612992967 rfl rfl) 1 100000 (@Mist.Rule.scale_row _ 100000))) _ (@Tropic.Lin.rzTimes _ q27 _ (@Tropic.Lin.rscale _ q27 _ _
                                             (@Tropic.spot_intro _ q27 29 _ 9612992967 rfl rfl) q7 _ (@Tropic.spot_intro _ q27 30 q7 9612992967 rfl rfl) 1 69314 (@Mist.Rule.scale_row q7 69314)) 69315)
                                           have q60 := Tropic.spot_intro Mist.kit q27 1 (Real.log s) 9612992967 rfl rfl
                                           have q61 := Tropic.spot_intro Mist.kit q27 24 (Tropic.Op.sub Mist.kit (Real.log s) (Real.log q24)) 9612992967 rfl rfl
                                           have q62 := Tropic.spot_intro Mist.kit q27 23 (Real.log q24) 9612992967 rfl rfl
                                           have q63 := Tropic.Op.subRow Mist.kit (Real.log s) (Real.log q24)
                                           have q64 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q61 _ _ q62 _ _ q60 q63) 50000
                                           have q65 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzPlus _ _ _ q64 _ q59)
                                           have q66 := Tropic.spot_intro Mist.kit q27 31 q25 9612992967 rfl rfl
                                           have q67 := Tropic.spot_intro Mist.kit q27 29 (Mist.Rule.scale 69314 q7) 9612992967 rfl rfl
                                           have q68 := Tropic.spot_intro Mist.kit q27 27 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9612992967 rfl rfl
                                           have q69 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q7)
                                           have q70 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q66 _ _ q67 _ _ q68 q69)
                                           have q71 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.rscale _ q27 _ _ (@Tropic.spot_intro _ q27 32 _ 9612992967 rfl rfl) q7 _
                                             (@Tropic.spot_intro _ q27 30 q7 9612992967 rfl rfl) 1 69315 (@Mist.Rule.scale_row q7 69315))) 69314
                                           have q72 := Tropic.spot_intro Mist.kit q27 32 (Mist.Rule.scale 69315 q7) 9612992967 rfl rfl
                                           have q73 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q7)
                                           have q74 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 33 _ 9612992967 rfl rfl) _ _ q72 _ _ q68 q73
                                           have q75 := Tropic.Lin.rzPlus _ _ _ q71 _ (Tropic.Lin.rzTimes _ _ _ q74 69314)
                                           have q76 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q70 69315) _ q75
                                           have q77 := Tropic.spot_intro Mist.kit q27 35 (Real.log (Mist.Rule.nat 8)) 9612992967 rfl rfl
                                           have q78 := Tropic.spot_intro Mist.kit q27 16 (Real.log q22) 9612992967 rfl rfl
                                           have q79 := Tropic.Op.subRow Mist.kit (Real.log q22) (Real.log (Mist.Rule.nat 8))
                                           have q80 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 36 _ 9612992967 rfl rfl) _ _ q77 _ _ q78 q79
                                           have q81 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q80) 50000
                                           have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q27 _ (@Tropic.Lin.rscale _ q27 _ _ (@Tropic.spot_intro _ q27 35 _ 9612992967 rfl rfl) _ _
                                             (@Tropic.spot_intro _ q27 28 _ 9612992967 rfl rfl) 1 3 (@Mist.Rule.log_power 0 3)) 50000) _ q81
                                           have q83 := Tropic.spot_intro Mist.kit q27 34 q26 9612992967 rfl rfl
                                           have q84 := Tropic.spot_intro Mist.kit q27 28 (Real.log (Mist.Rule.nat 2)) 9612992967 rfl rfl
                                           have q85 := Tropic.spot_intro Mist.kit q27 0 (Real.log q3) 9612992967 rfl rfl
                                           have q86 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2))
                                           have q87 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q83 _ _ q84 _ _ q85 q86) 50000
                                           have q88 := Tropic.Lin.rzPlus _ _ _ q76 _ (Tropic.Lin.rzPlus _ _ _ q87 _ q82)
                                           have q89 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q41 _ q56) _ (Tropic.Lin.rzPlus _ _ _ q65 _ q88)
                                           have q90 := Tropic.spot_intro Mist.kit q27 7 (Tropic.Step.zero Mist.kit) 9612992967 rfl rfl
                                           have q91 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                           have q92 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 7))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q90 q91) 100000
                                           have q95 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                                           have q96 := Tropic.Step.inv_good Mist.kit r (Tropic.Op.inv Mist.kit r) rfl true true
                                           have q98 := fun (q94 : ¬Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit r)) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q95 hr (Iff.mp q96 (Tropic.Step.sign_cover _ _ q94))
                                           have q107 := fun (q105 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit r)) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q95 hr (Iff.mp q96 (Tropic.Step.of_zero _ _ true q105))
                                           have q112 := Tropic.Step.of_zero Mist.kit (Real.log q7) false Real.log_one
                                           have q113 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9612992967 12)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q43 q112) 50000
                                           have q114 := @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q95 hr
                                           have q115 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r B)) (Tropic.Op.leSub Mist.kit r B) hrB
                                           have q116 := Tropic.Lin.ofGood _ _ true q19 true _ _ q47 (Mist.Rule.bridge_lr r B false q115 q114)
                                           have q117 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 13))) q116 50000
                                           have q121 := Tropic.Step.inv_good Mist.kit r (Tropic.Op.inv Mist.kit r) rfl true false
                                           have q123 := fun (q120 : ¬Tropic.Good Mist.kit true false B) => Mist.Rule.bridge_np r B true q115 q120 (Iff.mp q121 (Classical.byContradiction q98))
                                           have q125 := Tropic.Step.inv_good Mist.kit q23 (Tropic.Op.inv Mist.kit q23) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q23)) true true
                                           have q127 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit s q24)) (Tropic.Op.leSub Mist.kit s q24) hsmall
                                           have q132 := fun (q129 : Tropic.Good Mist.kit false false B) => have q130 := (Mist.Rule.bridge_nn r B true q115 (Tropic.Step.of_zero Mist.kit B true q129) :);
                                             (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q95 hr q130 :)
                                           have q138 := Tropic.Step.inv_good Mist.kit r (Tropic.Op.inv Mist.kit r) rfl false false
                                           have q142 := fun (q137 : Tropic.Good Mist.kit false false q20) => have q139 := (@Iff.mp (Tropic.Good Mist.kit false false q20) (Tropic.Good Mist.kit false false r)
                                             (Tropic.Step.pow_zero_link Mist.kit r q20 1 rfl) q137 :); have q140 := (Iff.mp q96 (Tropic.Step.of_zero _ _ true (Iff.mpr q138 q139)) :);
                                             (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q95 hr q140 :)
                                           have q157 := fun (q155 : ¬Tropic.Good Mist.kit true false q25) => Mist.Rule.log_two_lower (Tropic.Step.sign_cover _ _ q155)
                                           have q158 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ q66 (Classical.byContradiction q157)
                                           have q159 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9612992967 31)) q158 69315
                                           have q160 := Tropic.Lin.ofGood _ _ true q19 true _ _ (@Tropic.spot_intro _ q27 33 _ 9612992967 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
                                           have q161 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 33))) q160 69314
                                           have q163 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q27 _ (@Tropic.Lin.rscale _ q27 _ _ q67 q7 _ (@Tropic.spot_intro _ q27 30 q7 9612992967 rfl rfl) 1 69314
                                             (@Mist.Rule.scale_row q7 69314)) 69315) _ (Tropic.Lin.rzTimes _ _ _ q70 69315)
                                           have q164 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.rscale _ q27 _ _ q68 _ _ q84 1 100000 (@Mist.Rule.scale_row _ 100000))) _ q163
                                           have q165 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (Tropic.Lin.radd _ _ _ _ q83 _ _ q84 _ _ q85 q86)) 100000
                                           have q166 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q7)
                                           have q167 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 25 _ 9612992967 rfl rfl) _ _ q43 _ _ q85 q166
                                           have q168 := Tropic.Lin.rzPlus _ _ _ q165 _ (Tropic.Lin.rzTimes _ _ _ q167 100000)
                                           have q169 := Tropic.Lin.rzPlus _ _ _ q164 _ (Tropic.Lin.rzPlus _ _ _ q75 _ q168)
                                           have q170 := Tropic.Step.of_zero Mist.kit (Real.log q7) true Real.log_one
                                           have q171 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 12))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q43 q170) 100000
                                           have q172 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q169) _ q171
                                           have q173 := Tropic.Lin.ofGood _ _ true q25 true _ _ (@Tropic.spot_intro _ q27 33 _ 9612992967 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
                                           have q174 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 33))) q173 69314
                                           have q177 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 5 _ 9612992967 rfl rfl) _ _ q49 _ _ q90 (@Mist.Rule.log_inv r))) _
                                             (@Tropic.Lin.radd _ q27 _ _ q29 _ _ (@Tropic.spot_intro _ q27 5 _ 9612992967 rfl rfl) _ _ q37 rfl)
                                           have q178 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q27 _ (@Tropic.Lin.radd _ q27 _ _ q85 _ _ q60 _ _ q30 rfl) _ q32) _ q177
                                           have q179 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ q49 q50) _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.rscale _ q27 _ _
                                             (@Tropic.spot_intro _ q27 15 _ 9612992967 rfl rfl) _ _ q49 1 2 (@Mist.Rule.log_pow r 2)))
                                           have q180 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q27 _ q39 _ (Tropic.Lin.rzNeg _ _ _ q44)) _ q179
                                           have q181 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ q78 _ _ q48 _ _ (@Tropic.spot_intro _ q27 17 _ 9612992967 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q27 _ _
                                             (@Tropic.spot_intro _ q27 18 _ 9612992967 rfl rfl) _ _ (@Tropic.spot_intro _ q27 19 _ 9612992967 rfl rfl) _ _ (@Tropic.spot_intro _ q27 17 _ 9612992967 rfl rfl) (@Tropic.Op.subRow _ _ _))
                                           have q182 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 20 _ 9612992967 rfl rfl) _ _
                                             (@Tropic.spot_intro _ q27 19 _ 9612992967 rfl rfl) _ _ q90 (@Mist.Rule.log_inv q23))) _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 15 _ 9612992967 rfl rfl) _ _
                                             (@Tropic.spot_intro _ q27 20 _ 9612992967 rfl rfl) _ _ (@Tropic.spot_intro _ q27 21 _ 9612992967 rfl rfl) rfl)
                                           have q183 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 22 _ 9612992967 rfl rfl) _ _ q62 _ _
                                             (@Tropic.spot_intro _ q27 21 _ 9612992967 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ (Tropic.Lin.radd _ _ _ _ q61 _ _ q62 _ _ q60 q63)
                                           have q184 := Tropic.Op.subRow Mist.kit (Real.log q22) (Real.log q7)
                                           have q185 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 26 _ 9612992967 rfl rfl) _ _ q43 _ _ q78 q184
                                           have q186 := Tropic.Lin.rzPlus _ _ _ q167 _ (Tropic.Lin.rzNeg _ _ _ q185)
                                           have q187 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q181 _ q182) _ (Tropic.Lin.rzPlus _ _ _ q183 _ q186)
                                           have q188 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q178 _ q180) _ q187
                                           have q189 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 7))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q90 q91) 2
                                           have q190 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q188) _ q189
                                           have q251 := fun (q249 : ¬Tropic.Good Mist.kit true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q249)
                                           have q256 := fun (q1 : ¬q3 * s / r ≤ 1) => have q10 := (fun (q4 : ¬Tropic.Good Mist.kit true false q8) => have q9 := (@Iff.mpr (q3 * s / r ≤ 1) (Tropic.Good Mist.kit true true q8)
                                             (Tropic.Op.leSub Mist.kit q6 q7) (Tropic.Step.sign_cover _ _ q4) :); (q1 q9 :) :); have q101 := (fun (q93 : Tropic.Good Mist.kit false false q5) => have q99 := (Tropic.Step.prod_sign _ _ _ q6
                                             (Tropic.Op.divRow Mist.kit q5 r) _ _ (Tropic.Step.of_zero Mist.kit q5 true q93) (Classical.byContradiction q98) :); (Mist.Rule.bridge_np q6 q7 false (Classical.byContradiction q10)
                                             (Tropic.Step.pos_one Mist.kit) q99 :) :); have q102 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log s)) (Real.log q5)) false
                                             (Mist.Rule.log_mul _ _ _ rfl q101) :); have q103 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9612992967 3)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q28 q102) 50000 :);
                                             have q104 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q89) _ (Tropic.Lin.plus _ _ _ _ _ q92 _ q103) :); have q108 := (Tropic.Step.prod_nz Mist.kit q5
                                             (Tropic.Op.inv Mist.kit r) q6 (Tropic.Op.divRow Mist.kit q5 r) q101 q107 :); have q109 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q5 r) q108 :);
                                             have q110 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit r))) q18) false q109 :);
                                             have q111 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9612992967 9)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q36 q110) 50000 :); have q118 := (Tropic.Lin.plus _ _ _ _ _ q111 _
                                             (Tropic.Lin.plus _ _ _ _ _ q113 _ q117) :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9612992967 9)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q36 q110) (Tropic.Pack.spot
                                             (Nat.pow 9612992967 12)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q43 q112) :); have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9612992967 3))
                                             (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q28 q102) _ q191 :); have q213 := (fun (q211 : Tropic.Good Mist.kit true true q8) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q6 q7) q211) :);
                                             have q214 := (Mist.Rule.bridge_s q6 q7 false q213 (Tropic.Step.pos_one Mist.kit) :); have q242 := (fun (q17 : ¬Tropic.Good Mist.kit true true s) => have q128 := (fun
                                             (q119 : Tropic.Good Mist.kit false false q22) => have q124 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ _ (Tropic.Step.of_zero Mist.kit q22 true q119) (Classical.byContradiction q123) :);
                                             have q126 := (Tropic.Step.prod_sign Mist.kit q20 (Tropic.Op.inv Mist.kit q23) q24 (Tropic.Op.divRow Mist.kit q20 q23) false true (Tropic.Step.pow_even Mist.kit r q20 1 rfl)
                                             (Iff.mpr q125 q124) :); (q17 (Mist.Rule.bridge_nn s q24 true q127 q126) :) :); have q133 := (Tropic.Step.prod_nz Mist.kit q22 B q23 rfl q128 q132 :); have q134 := (Tropic.Step.of_zero Mist.kit
                                             (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q22) (Real.log B)) (Real.log q23)) true (Mist.Rule.log_mul _ _ _ rfl q133) :); have q135 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _
                                             (@Tropic.spot_intro _ q27 18 _ 9612992967 rfl rfl) q134 :); have q136 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 18))) q135 50000 :); have q146 := (fun
                                             (q143 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q23)) => have q144 := (Iff.mp (@Tropic.Step.inv_good _ q23 _ (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q23)) _ _) q143 :);
                                             (Tropic.Step.prod_nz Mist.kit q22 B q23 (@Eq.refl ℝ q23) q128 q132 q144 :) :); have q147 := (Tropic.Step.prod_nz Mist.kit q20 (Tropic.Op.inv Mist.kit q23) q24
                                             (Tropic.Op.divRow Mist.kit q20 q23) q142 q146 :); have q148 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q20 q23) q147 :); have q149 := (Tropic.Step.of_zero Mist.kit
                                             (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20) (Real.log (Tropic.Op.inv Mist.kit q23))) (Real.log q24)) false q148 :); have q150 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _
                                             (@Tropic.spot_intro _ q27 22 _ 9612992967 rfl rfl) q149 :); have q151 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9612992967 22)) q150 50000 :);
                                             have q152 := (Tropic.Lin.ofGood _ _ true q19 true _ _ q61 (Mist.Rule.bridge_lr s q24 false q127 q17) :); have q153 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9612992967 24))) q152 50000 :); have q154 := (Tropic.Lin.plus _ _ _ _ _ q136 _ (Tropic.Lin.plus _ _ _ _ _ q151 _ q153) :); have q196 := (fun
                                             (q195 : ¬Tropic.Good Mist.kit true false s) => q17 (Tropic.Step.sign_cover _ _ q195) :); have q200 := (fun (q194 : Tropic.Good Mist.kit true true q3) =>
                                             have q197 := (Tropic.Step.prod_sign _ _ _ q5 rfl _ _ q194 (Classical.byContradiction q196) :); have q198 := (Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit q5 r) true _ q197
                                             (Classical.byContradiction q98) :); (Mist.Rule.bridge_np q6 q7 false (Classical.byContradiction q10) (Tropic.Step.pos_one Mist.kit) q198 :) :); have q208 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 18))) q135 (Tropic.Pack.spot (Nat.pow 9612992967 22)) q150 :); have q209 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9612992967 13))) q116 _ q208 :); have q227 := (fun (q162 : ¬(q3 = 2 ∧ ¬Mist.Ultra (v w))) => have q193 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (Tropic.Op.eqSub Mist.kit q3 q7)
                                             (@And.left _ _ (@Tropic.Op.orElim _ _ (loss_cases w 2) q162))) :); have q201 := (Tropic.Lin.ofGood _ _ true q19 true _ _ (@Tropic.spot_intro _ q27 25 _ 9612992967 rfl rfl)
                                             (Mist.Rule.bridge_lr q3 q7 false q193 q200) :); have q216 := (fun (q176 : ¬(q22 = 8 ∧ ¬Mist.Ultra (v w))) => have q202 := (And.left (@Tropic.Op.orElim _ _ (@loss_cases w _) q176) :);
                                             have q203 := (@Iff.mp (q22 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q22 q7)) (Tropic.Op.eqSub Mist.kit q22 q7) q202 :); have q204 := (Mist.Rule.bridge_l q22 q7 false
                                             (Tropic.Step.of_zero _ _ false q203) (Tropic.Step.pos_one Mist.kit) :); have q205 := (Tropic.Lin.ofGood _ _ true q19 false _ _ (@Tropic.spot_intro _ q27 26 _ 9612992967 rfl rfl) q204 :);
                                             have q206 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 25))) q201 (Tropic.Pack.spot (Nat.pow 9612992967 26)) q205 :); have q207 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 24))) q152 _ q206 :); have q210 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q190 _ q192) _
                                             (Tropic.Lin.plus _ _ _ _ _ q209 _ q207) :); (Tropic.Lin.finish Mist.kit q27 true q19 true (Tropic.Pack.spot (Nat.pow 9612992967 11)) q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 0)) (Tropic.Pack.spot (Nat.pow 9612992967 1)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 3)) (Tropic.Pack.spot
                                             (Nat.pow 9612992967 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 9612992967 5)) (Tropic.Pack.spot (Nat.pow 9612992967 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 9612992967 4)) (Tropic.Pack.spot (Nat.pow 9612992967 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 9)) (Tropic.Pack.spot (Nat.pow 9612992967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 8)))))
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 11)) (Tropic.Pack.spot (Nat.pow 9612992967 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9612992967 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 13)) (Tropic.Pack.spot (Nat.pow 9612992967 14))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 9612992967 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                             (Tropic.Pack.spot (Nat.pow 9612992967 6)) 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 9612992967 16)) (Tropic.Pack.spot (Nat.pow 9612992967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 9612992967 18)) (Tropic.Pack.spot (Nat.pow 9612992967 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 20)) (Tropic.Pack.spot (Nat.pow 9612992967 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 7))))) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 15)) (Tropic.Pack.spot (Nat.pow 9612992967 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 21)))))) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 22)) (Tropic.Pack.spot (Nat.pow 9612992967 23))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9612992967 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 24)) (Tropic.Pack.spot (Nat.pow 9612992967 23))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9612992967 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 25)) (Tropic.Pack.spot (Nat.pow 9612992967 12))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 9612992967 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 26)) (Tropic.Pack.spot (Nat.pow 9612992967 12)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 16))))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 9612992967 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 9)) (Tropic.Pack.spot (Nat.pow 9612992967 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 9612992967 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 18))) (Tropic.Pack.spot (Nat.pow 9612992967 22)))) (Tropic.Pack.plus
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 24))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 25))) (Tropic.Pack.spot (Nat.pow 9612992967 26)))))) q210 0
                                             (@Tropic.checked _ q27 _ 9612992967 rfl rfl) q214 :) :); have q219 := (fun (q175 : ¬(q3 = 2 ∧ ¬Mist.Ultra (v w))) => have q217 := (And.right (@Tropic.Op.orElim _ _ (loss_cases w 2) q175) :);
                                             (Iff.mp (Iff.refl (¬Mist.Ultra (v w))) (And.right (Classical.byContradiction q216)) q217 :) :); have q220 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3
                                             (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left (Classical.byContradiction q219)) :); have q221 := (Tropic.Step.of_zero Mist.kit q26 false
                                             (Mist.Rule.bridge_eq _ _ q220) :); have q222 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9612992967 34)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q83 q221) 100000 :);
                                             have q223 := (Tropic.Lin.ofGood _ _ true q25 true _ _ (@Tropic.spot_intro _ q27 25 _ 9612992967 rfl rfl) (Mist.Rule.bridge_lr q3 q7 false q193 q200) :); have q224 := (Tropic.Lin.times _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 25))) q223 100000 :); have q225 := (Tropic.Lin.plus _ _ _ _ _ q174 _ (Tropic.Lin.plus _ _ _ _ _ q222 _ q224) :);
                                             (Tropic.Lin.finish Mist.kit q27 true q25 true (Tropic.Pack.spot (Nat.pow 9612992967 31)) q66 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 28)) 100000)))) (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                             (Nat.pow 9612992967 30)) 69314))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 31)) (Tropic.Pack.spot
                                             (Nat.pow 9612992967 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 27))))) 69315))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 30)) 69315)))) 69314) (Tropic.Pack.times
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 33)) (Tropic.Pack.spot (Nat.pow 9612992967 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 27)))) 69314))
                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 34)) (Tropic.Pack.spot (Nat.pow 9612992967 28))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 9612992967 0))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 25)) (Tropic.Pack.spot (Nat.pow 9612992967 12)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 0)))) 100000)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 12))) 100000)) (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 33))) 69314) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 34)) 100000) (Tropic.Pack.times
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 25))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q172 _ q225) 69314 (@Tropic.checked _ q27 _ 9612992967 rfl rfl) Mist.Rule.log_two_lower :) :);
                                             have q228 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left
                                             (Classical.byContradiction q227)) :); have q229 := (Tropic.Step.of_zero Mist.kit q26 true (Mist.Rule.bridge_eq _ _ q228) :); have q230 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 9612992967 34))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q83 q229) 50000 :); have q234 := (fun (q231 : ¬(q22 = 8 ∧ ¬Mist.Ultra (v w))) => have q232 := (And.right
                                             (@Tropic.Op.orElim _ _ (@loss_cases w _) q231) :); (Iff.mp (Iff.refl (¬Mist.Ultra (v w))) (And.right (Classical.byContradiction q227)) q232 :) :); have q235 := (@Iff.mp (q22 = 8)
                                             (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q22 (Mist.Rule.nat 8))) (Tropic.Op.eqSub Mist.kit q22 (Mist.Rule.nat 8)) (And.left (Classical.byContradiction q234)) :);
                                             have q236 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q22) (Real.log (Mist.Rule.nat 8))) false (Mist.Rule.bridge_eq _ _ q235) :);
                                             have q237 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q27 36 _ 9612992967 rfl rfl) q236 :); have q238 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                             (Nat.pow 9612992967 36)) q237 50000 :); have q239 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q159 _ q161) _ (Tropic.Lin.plus _ _ _ _ _ q230 _ q238) :);
                                             have q240 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q104 _ q118) _ (Tropic.Lin.plus _ _ _ _ _ q154 _ q239) :); (Tropic.Lin.finish Mist.kit q27 true q19 true (Tropic.Pack.spot
                                             (Nat.pow 9612992967 11)) (@Tropic.spot_intro _ _ 11 _ 9612992967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 0)) (Tropic.Pack.spot (Nat.pow 9612992967 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9612992967 2)))) 50000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 3)) (Tropic.Pack.spot (Nat.pow 9612992967 4)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 2))))) 50000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 9612992967 5)) (Tropic.Pack.spot (Nat.pow 9612992967 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 7))))) 50000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 4)) (Tropic.Pack.spot (Nat.pow 9612992967 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 8)))) 50000) (Tropic.Pack.times
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 9)) (Tropic.Pack.spot (Nat.pow 9612992967 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9612992967 8))))) 50000)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 11))
                                             (Tropic.Pack.spot (Nat.pow 9612992967 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 10))))) 50000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 9612992967 13)) (Tropic.Pack.spot (Nat.pow 9612992967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 6)))) 50000) (Tropic.Pack.times (Tropic.Pack.swap
                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 6)) 2)))) 50000))) (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 16)) (Tropic.Pack.spot (Nat.pow 9612992967 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9612992967 17))))) 50000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 18)) (Tropic.Pack.spot (Nat.pow 9612992967 19)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 17)))) 50000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 20))
                                             (Tropic.Pack.spot (Nat.pow 9612992967 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 7))))) 50000))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 15)) (Tropic.Pack.spot (Nat.pow 9612992967 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 21)))) 50000)
                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 22)) (Tropic.Pack.spot (Nat.pow 9612992967 23))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9612992967 21))))) 50000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 24)) (Tropic.Pack.spot (Nat.pow 9612992967 23)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 1)))) 50000) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 27)) 1)
                                             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 28)) 100000)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 29)) 1)
                                             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 30)) 69314))) 69315)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 31)) (Tropic.Pack.spot (Nat.pow 9612992967 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 27))))) 69315) (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                             (Nat.pow 9612992967 30)) 69315)))) 69314) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 33)) (Tropic.Pack.spot (Nat.pow 9612992967 32)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 27)))) 69314))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 34))
                                             (Tropic.Pack.spot (Nat.pow 9612992967 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 0)))) 50000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.spot (Nat.pow 9612992967 35)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 28)) 3))) 50000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612992967 36)) (Tropic.Pack.spot (Nat.pow 9612992967 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 16))))) 50000))))))
                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 7))) 100000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 3)) 50000))) (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 9)) 50000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 12)) 50000) (Tropic.Pack.times (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 9612992967 13))) 50000)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 18))) 50000) (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 22)) 50000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 24))) 50000))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 31)) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 33))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612992967 34))) 50000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612992967 36)) 50000))))) q240 49999
                                             (@Tropic.checked _ q27 _ 9612992967 rfl rfl) q214 :) :); have q246 := (fun (q11 : q3 = 2 ∧ ¬Mist.Ultra (v w)) => have q12 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false
                                             (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q11) :); have q16 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false
                                             (Tropic.Step.of_zero _ _ false q12) (Classical.byContradiction q15) :); have q243 := (Tropic.Step.prod_sign Mist.kit q3 s q5 (@Eq.refl ℝ q5) false true q16 (Classical.byContradiction q242) :);
                                             have q244 := (Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit q5 r) true _ q243 (Classical.byContradiction q98) :); (Mist.Rule.bridge_np q6 q7 false (Classical.byContradiction q10)
                                             (Tropic.Step.pos_one Mist.kit) q244 :) :); have q247 := (And.left (Tropic.Op.orElim _ _ (loss_cases w 2) q246) :); have q248 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false
                                             (Tropic.Op.sub Mist.kit q3 q7)) (Tropic.Op.eqSub Mist.kit q3 q7) q247 :); have q252 := (Mist.Rule.bridge_nn q3 q7 false (Tropic.Step.of_zero _ _ false q248) (Classical.byContradiction q251) :);
                                             have q253 := (Tropic.Step.prod_sign Mist.kit q3 s q5 (@Eq.refl ℝ q5) false true q252 (Classical.byContradiction q242) :); have q254 := (Tropic.Step.prod_sign _ _ _ q6
                                             (Tropic.Op.divRow Mist.kit q5 r) true _ q253 (Classical.byContradiction q98) :); (Mist.Rule.bridge_np q6 q7 false (Classical.byContradiction q10) (Tropic.Step.pos_one Mist.kit) q254 :)
                                           exact Classical.byContradiction q256)
    have h := ((hg j).sub (w.gauss_X _ j)).shrink_pow 2 (hcut j) ha ha'
    simp only [div_mul_cancel₀ _ hr.ne'] at h
    exact h.mono (by (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q3 := loss w 2
                      let q4 := Real.log q3
                      let q5 : ℝ := Tropic.Op.mul Mist.kit q3 s
                      let q6 : ℝ := Tropic.Op.div Mist.kit q5 r
                      let q7 : ℝ := Tropic.Op.pow Mist.kit q6 2
                      let q8 : ℝ := Tropic.Op.sup Mist.kit B r
                      let q9 : ℝ := Tropic.Op.mul Mist.kit q3 q8
                      let q10 := Real.log q9
                      let q11 : ℝ := Tropic.Op.mul Mist.kit q7 q9
                      let q12 := Real.log q11
                      let q13 : ℝ := Tropic.Op.sub Mist.kit q12 (Real.log s)
                      let q14 : ℝ := Tropic.Op.pow Mist.kit r 2
                      have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                      let q16 := loss w 8
                      let q17 := Real.log q16
                      let q18 : ℝ := Tropic.Op.mul Mist.kit q16 B
                      let q19 : ℝ := Tropic.Op.div Mist.kit q14 q18
                      let q20 : ℝ := Tropic.Op.sub Mist.kit q4 (Real.log (Mist.Rule.nat 2))
                      let q21 : ℝ := Tropic.Op.sub Mist.kit q17 (Real.log (Mist.Rule.nat 8))
                      let q22 : ℝ := Tropic.Step.one Mist.kit
                      let q23 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q22)
                      let q24 : (Tropic.Basis Mist.kit) := { base := 28830678899, env := Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h =>
                                                               Real.log s) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit q4 (Real.log s)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4
                                                               (Real.log s)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit r)) (Tropic.fork Mist.kit 6
                                                               (fun h => Real.log r) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit r)))
                                                               (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit r))) (Real.log q6)) fun h => Real.log q6))))
                                                               (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 11 (fun h => Real.log q7) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8)
                                                               (Real.log B)) fun h => Real.log B)) (Tropic.fork Mist.kit 14 (fun h => Real.log q8) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit q4 (Real.log q8)) fun h =>
                                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log q8)) q10))) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (fun h => q10) (Tropic.fork Mist.kit 18 (fun h =>
                                                               Tropic.Op.add Mist.kit (Real.log q7) q10) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) q10) q12)) (Tropic.fork Mist.kit 20 (fun h => q12)
                                                               (Tropic.fork Mist.kit 21 (fun h => q13) fun h => Real.log q14))))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 23 (fun h =>
                        q17) (Tropic.fork Mist.kit 24 (fun h => Tropic.Op.add Mist.kit q17 (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log B)) (Real.log q18))) (Tropic.fork Mist.kit 26 (fun h =>
                        Real.log q18) (Tropic.fork Mist.kit 27 (fun h => Real.log (Tropic.Op.inv Mist.kit q18)) fun h => Tropic.Op.add Mist.kit (Real.log q14) (Real.log (Tropic.Op.inv Mist.kit q18))))) (Tropic.fork Mist.kit 31
                        (Tropic.fork Mist.kit 29 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q14) (Real.log (Tropic.Op.inv Mist.kit q18))) (Real.log q19)) (Tropic.fork Mist.kit 30 (fun h => Real.log q19) fun h =>
                        Tropic.Op.sub Mist.kit (Real.log s) (Real.log q19))) (Tropic.fork Mist.kit 32 (fun h => q20) (Tropic.fork Mist.kit 33 (fun h => Real.log (Mist.Rule.nat 2)) fun h => Real.log (Mist.Rule.nat 8)))))
                        (Tropic.fork Mist.kit 40 (Tropic.fork Mist.kit 37 (Tropic.fork Mist.kit 35 (fun h => q21) (Tropic.fork Mist.kit 36 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log r)) fun h => Tropic.Op.sub Mist.kit
                        (Real.log r) (Real.log B))) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit q4 (Real.log q22)) (Tropic.fork Mist.kit 39 (fun h => Real.log q22) fun h => Tropic.Op.sub Mist.kit q17 (Real.log q22))))
                        (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 42 (fun h => Mist.Rule.scale 69314 q22) fun h => q22)) (Tropic.fork Mist.kit 44
                        (fun h => q23) (Tropic.fork Mist.kit 45 (fun h => Mist.Rule.scale 69315 q22) fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q22)))))) }
                      have q25 := Tropic.spot_intro Mist.kit q24 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log s)) (Real.log q5)) 28830678899 rfl rfl
                      have q26 := Tropic.spot_intro Mist.kit q24 4 (Real.log q5) 28830678899 rfl rfl
                      have q27 := Tropic.spot_intro Mist.kit q24 2 (Tropic.Op.add Mist.kit q4 (Real.log s)) 28830678899 rfl rfl
                      have q28 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log s)) (Real.log q5)
                      have q29 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q27 q28)
                      have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 28830678899 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 28830678899 rfl rfl) _ _
                        (@Tropic.spot_intro _ _ 2 _ 28830678899 rfl rfl) rfl) 2) _ (Tropic.Lin.rzTimes _ _ _ q29 2)
                      have q31 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 5 _ 28830678899 rfl rfl) _ _ (@Tropic.spot_intro _ q24 6 _ 28830678899 rfl rfl) _ _
                        (@Tropic.spot_intro _ q24 7 _ 28830678899 rfl rfl) (@Mist.Rule.log_inv r))) 2
                      have q32 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 9 _ 28830678899 rfl rfl) _ _ (@Tropic.spot_intro _ q24 10 _ 28830678899 rfl rfl) _ _
                        (@Tropic.spot_intro _ q24 8 _ 28830678899 rfl rfl) (@Tropic.Op.subRow _ _ _))) 2
                      have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q24 _ (@Tropic.Lin.radd _ q24 _ _ q26 _ _ (@Tropic.spot_intro _ q24 5 _ 28830678899 rfl rfl) _ _
                        (@Tropic.spot_intro _ q24 8 _ 28830678899 rfl rfl) rfl) 2) _ q32
                      have q34 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q33)
                      have q35 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ q24 _ _ (@Tropic.spot_intro _ q24 11 _ 28830678899 rfl rfl) _ _ (@Tropic.spot_intro _ q24 10 _ 28830678899 rfl rfl) 1 2 (@Mist.Rule.log_pow q6 2))
                      have q36 := Tropic.spot_intro Mist.kit q24 13 (Real.log B) 28830678899 rfl rfl
                      have q37 := Tropic.spot_intro Mist.kit q24 14 (Real.log q8) 28830678899 rfl rfl
                      have q38 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log B)
                      have q39 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q24 12 _ 28830678899 rfl rfl) _ _ q36 _ _ q37 q38
                      have q40 := Tropic.spot_intro Mist.kit q24 0 q4 28830678899 rfl rfl
                      have q41 := Tropic.Lin.radd _ _ _ _ q40 _ _ q37 _ _ (@Tropic.spot_intro _ q24 15 _ 28830678899 rfl rfl) rfl
                      have q42 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q41)
                      have q43 := Tropic.spot_intro Mist.kit q24 17 q10 28830678899 rfl rfl
                      have q44 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q24 11 _ 28830678899 rfl rfl) _ _ q43 _ _ (@Tropic.spot_intro _ q24 18 _ 28830678899 rfl rfl) rfl
                      have q45 := Tropic.spot_intro Mist.kit q24 20 q12 28830678899 rfl rfl
                      have q46 := Tropic.spot_intro Mist.kit q24 19 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) q10) q12) 28830678899 rfl rfl
                      have q47 := Tropic.spot_intro Mist.kit q24 18 (Tropic.Op.add Mist.kit (Real.log q7) q10) 28830678899 rfl rfl
                      have q48 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) q10) q12
                      have q49 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q46 _ _ q45 _ _ q47 q48)
                      have q50 := Tropic.spot_intro Mist.kit q24 16 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log q8)) q10) 28830678899 rfl rfl
                      have q51 := Tropic.spot_intro Mist.kit q24 15 (Tropic.Op.add Mist.kit q4 (Real.log q8)) 28830678899 rfl rfl
                      have q52 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log q8)) q10
                      have q53 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q50 _ _ q43 _ _ q51 q52)
                      have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q49)
                      have q55 := Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q54)
                      have q56 := Tropic.spot_intro Mist.kit q24 21 q13 28830678899 rfl rfl
                      have q57 := Tropic.spot_intro Mist.kit q24 1 (Real.log s) 28830678899 rfl rfl
                      have q58 := Tropic.Lin.radd _ _ _ _ q56 _ _ q57 _ _ q45 (Tropic.Op.subRow Mist.kit q12 (Real.log s))
                      have q59 := Tropic.spot_intro Mist.kit q24 22 (Real.log q14) 28830678899 rfl rfl
                      have q60 := Tropic.spot_intro Mist.kit q24 6 (Real.log r) 28830678899 rfl rfl
                      have q61 := Tropic.Lin.rscale _ _ _ _ q59 _ _ q60 _ _ (Mist.Rule.log_pow r 2)
                      have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q58) _ (Tropic.Lin.rzNeg _ _ _ q61)
                      have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 25 _ 28830678899 rfl rfl) _ _ (@Tropic.spot_intro _ q24 26 _ 28830678899 rfl rfl) _ _
                        (@Tropic.spot_intro _ q24 24 _ 28830678899 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 27 _ 28830678899 rfl rfl) _ _
                        (@Tropic.spot_intro _ q24 26 _ 28830678899 rfl rfl) _ _ (@Tropic.spot_intro _ q24 7 _ 28830678899 rfl rfl) (@Mist.Rule.log_inv q18)))
                      have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.radd _ q24 q17 _ (@Tropic.spot_intro _ q24 23 q17 28830678899 rfl rfl) _ _ q36 _ _
                        (@Tropic.spot_intro _ q24 24 _ 28830678899 rfl rfl) rfl)) _ q63
                      have q65 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 29 _ 28830678899 rfl rfl) _ _ (@Tropic.spot_intro _ q24 30 _ 28830678899 rfl rfl) _ _
                        (@Tropic.spot_intro _ q24 28 _ 28830678899 rfl rfl) (@Tropic.Op.subRow _ _ _))
                      have q66 := Tropic.spot_intro Mist.kit q24 31 (Tropic.Op.sub Mist.kit (Real.log s) (Real.log q19)) 28830678899 rfl rfl
                      have q67 := Tropic.spot_intro Mist.kit q24 30 (Real.log q19) 28830678899 rfl rfl
                      have q68 := Tropic.Op.subRow Mist.kit (Real.log s) (Real.log q19)
                      have q69 := Tropic.Lin.rzPlus _ _ _ q65 _ (Tropic.Lin.radd _ _ _ _ q66 _ _ q67 _ _ q57 q68)
                      have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q24 _ _ q59 _ _ (@Tropic.spot_intro _ q24 27 _ 28830678899 rfl rfl) _ _ (@Tropic.spot_intro _ q24 28 _ 28830678899 rfl rfl) rfl) _ q69
                      have q71 := Tropic.spot_intro Mist.kit q24 34 (Real.log (Mist.Rule.nat 8)) 28830678899 rfl rfl
                      have q72 := Tropic.spot_intro Mist.kit q24 33 (Real.log (Mist.Rule.nat 2)) 28830678899 rfl rfl
                      have q73 := Tropic.Lin.rscale _ _ _ _ q71 _ _ q72 _ _ (Mist.Rule.log_power 0 3)
                      have q74 := Tropic.spot_intro Mist.kit q24 35 q21 28830678899 rfl rfl
                      have q75 := Tropic.spot_intro Mist.kit q24 23 q17 28830678899 rfl rfl
                      have q76 := Tropic.Op.subRow Mist.kit q17 (Real.log (Mist.Rule.nat 8))
                      have q77 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q74 _ _ q71 _ _ q75 q76)
                      have q78 := Tropic.spot_intro Mist.kit q24 32 q20 28830678899 rfl rfl
                      have q79 := Tropic.Op.subRow Mist.kit q4 (Real.log (Mist.Rule.nat 2))
                      have q80 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q78 _ _ q72 _ _ q40 q79) 3
                      have q81 := Tropic.Lin.rzPlus _ _ _ q80 _ (Tropic.Lin.rzPlus _ _ _ q73 _ q77)
                      have q82 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q62 _ q64) _ (Tropic.Lin.rzPlus _ _ _ q70 _ q81)
                      have q83 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q82)
                      have q84 := Tropic.spot_intro Mist.kit q24 7 (Tropic.Step.zero Mist.kit) 28830678899 rfl rfl
                      have q85 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                      have q86 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 7))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q84 q85) 3
                      have q92 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) s
                      have q94 := fun (q91 : ¬Tropic.Good Mist.kit true false s) => @Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q92 hs (Tropic.Step.sign_cover _ _ q91)
                      have q95 := Tropic.Step.pow_zero_link Mist.kit q6 q7 1 (@Eq.refl ℝ q7)
                      have q114 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log r)
                      have q115 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q24 36 _ 28830678899 rfl rfl) _ _ q60 _ _ q37 q114
                      have q116 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q115 _ q41)
                      have q117 := Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.rzPlus _ _ _ q116 _ q54)
                      have q118 := Tropic.spot_intro Mist.kit q24 37 (Tropic.Op.sub Mist.kit (Real.log r) (Real.log B)) 28830678899 rfl rfl
                      have q119 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log B)
                      have q120 := Tropic.Lin.radd _ _ _ _ q118 _ _ q36 _ _ q60 q119
                      have q121 := Tropic.Lin.rzPlus _ _ _ q120 _ (Tropic.Lin.rzNeg _ _ _ q61)
                      have q122 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q58) _ q121
                      have q123 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q122 _ q64) _ (Tropic.Lin.rzPlus _ _ _ q70 _ q81)
                      have q124 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q117 _ q123)
                      have q128 := Tropic.Step.inv_good Mist.kit r (Tropic.Op.inv Mist.kit r) rfl true false
                      have q130 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                      have q131 := Tropic.Step.inv_good Mist.kit r (Tropic.Op.inv Mist.kit r) rfl true true
                      have q133 := fun (q129 : ¬Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit r)) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q130 hr (Iff.mp q131 (Tropic.Step.sign_cover _ _ q129))
                      have q134 := Mist.Rule.bridge_nn q8 r false (Tropic.Op.maxY Mist.kit B r) (Iff.mp q128 (Classical.byContradiction q133))
                      have q151 := @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q130 hr
                      have q152 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r B)) (Tropic.Op.leSub Mist.kit r B) hrB
                      have q153 := Tropic.Lin.ofGood _ _ true q13 true _ _ q118 (Mist.Rule.bridge_lr r B false q152 q151)
                      have q155 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit s q19)) (Tropic.Op.leSub Mist.kit s q19) hsmall
                      have q156 := Tropic.Step.inv_good Mist.kit q18 (Tropic.Op.inv Mist.kit q18) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q18)) true true
                      have q160 := fun (q154 : Tropic.Good Mist.kit false false q18) => have q157 := (Iff.mpr q156 (Tropic.Step.of_zero Mist.kit q18 true q154) :); have q158 := (Tropic.Step.prod_sign Mist.kit q14
                        (Tropic.Op.inv Mist.kit q18) q19 (Tropic.Op.divRow Mist.kit q14 q18) false true (Tropic.Step.pow_even Mist.kit r q14 1 rfl) q157 :);
                        (@Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q92 hs (Mist.Rule.bridge_nn s q19 true q155 q158) :)
                      have q161 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log B)) (Real.log q18)) true (Mist.Rule.log_mul _ _ _ rfl q160)
                      have q162 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro _ q24 25 _ 28830678899 rfl rfl) q161
                      have q163 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 37))) q153 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 25))) q162
                      have q169 := fun (q166 : ¬Tropic.Good Mist.kit true false q18) => have q167 := (Tropic.Step.prod_sign Mist.kit q14 (Tropic.Op.inv Mist.kit q18) q19 (Tropic.Op.divRow Mist.kit q14 q18) false true
                        (Tropic.Step.pow_even Mist.kit r q14 1 rfl) (Iff.mpr q156 (Tropic.Step.sign_cover _ _ q166)) :); (@Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q92 hs (Mist.Rule.bridge_nn s q19 true q155 q167) :)
                      have q170 := Tropic.Step.inv_good Mist.kit q18 (Tropic.Op.inv Mist.kit q18) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q18)) true false
                      have q173 := fun (q165 : Tropic.Good Mist.kit false false q14) => have q171 := (Tropic.Step.prod_sign _ _ _ q19 (Tropic.Op.divRow Mist.kit q14 q18) _ _ (Tropic.Step.of_zero Mist.kit q14 true q165) (Iff.mpr q170
                        (Classical.byContradiction q169)) :); (@Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q92 hs (Mist.Rule.bridge_nn s q19 true q155 q171) :)
                      have q178 := fun (q174 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q18)) => have q175 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Step.inv_good _ q18 _ (@Eq.refl ℝ
                        (Tropic.Op.inv Mist.kit q18)) _ _) q174) :); have q176 := (Tropic.Step.prod_sign Mist.kit q14 (Tropic.Op.inv Mist.kit q18) q19 (Tropic.Op.divRow Mist.kit q14 q18) false true
                        (Tropic.Step.pow_even Mist.kit r q14 1 rfl) (Iff.mpr q156 q175) :); (@Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q92 hs (Mist.Rule.bridge_nn s q19 true q155 q176) :)
                      have q179 := Tropic.Step.prod_nz Mist.kit q14 (Tropic.Op.inv Mist.kit q18) q19 (Tropic.Op.divRow Mist.kit q14 q18) q173 q178
                      have q180 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q14 q18) q179
                      have q181 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q14) (Real.log (Tropic.Op.inv Mist.kit q18))) (Real.log q19)) false q180
                      have q182 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro _ q24 29 _ 28830678899 rfl rfl) q181
                      have q183 := @Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q92 hs
                      have q184 := Tropic.Lin.ofGood _ _ true q13 true _ _ q66 (Mist.Rule.bridge_lr s q19 false q155 q183)
                      have q185 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 28830678899 29)) q182 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 31))) q184
                      have q187 := Tropic.spot_intro Mist.kit q24 44 q23 28830678899 rfl rfl
                      have q188 := Tropic.spot_intro Mist.kit q24 42 (Mist.Rule.scale 69314 q22) 28830678899 rfl rfl
                      have q189 := Tropic.spot_intro Mist.kit q24 41 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 28830678899 rfl rfl
                      have q190 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q22)
                      have q191 := Tropic.Lin.radd _ _ _ _ q187 _ _ q188 _ _ q189 q190
                      have q192 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q191) 69315
                      have q193 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q24 _ (@Tropic.Lin.rscale _ q24 _ _ (@Tropic.spot_intro _ q24 42 _ 28830678899 rfl rfl) q22 _ (@Tropic.spot_intro _ q24 43 q22 28830678899 rfl rfl) 1 69314
                        (@Mist.Rule.scale_row q22 69314)) 69315) _ q192
                      have q194 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.rscale _ q24 _ _ (@Tropic.spot_intro _ q24 41 _ 28830678899 rfl rfl) _ _ q72 1 100000 (@Mist.Rule.scale_row _ 100000))) _ q193
                      have q195 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.rscale _ q24 _ _ (@Tropic.spot_intro _ q24 45 _ 28830678899 rfl rfl) q22 _ (@Tropic.spot_intro _ q24 43 q22 28830678899 rfl rfl) 1 69315
                        (@Mist.Rule.scale_row q22 69315))) 69314
                      have q196 := Tropic.spot_intro Mist.kit q24 45 (Mist.Rule.scale 69315 q22) 28830678899 rfl rfl
                      have q197 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q22)
                      have q198 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q24 46 _ 28830678899 rfl rfl) _ _ q196 _ _ q189 q197
                      have q199 := Tropic.Lin.rzPlus _ _ _ q195 _ (Tropic.Lin.rzTimes _ _ _ q198 69314)
                      have q200 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (Tropic.Lin.radd _ _ _ _ q78 _ _ q72 _ _ q40 q79)) 100000
                      have q201 := Tropic.spot_intro Mist.kit q24 39 (Real.log q22) 28830678899 rfl rfl
                      have q202 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q24 38 _ 28830678899 rfl rfl) _ _ q201 _ _ q40 (Tropic.Op.subRow Mist.kit q4 (Real.log q22))
                      have q203 := Tropic.Lin.rzPlus _ _ _ q200 _ (Tropic.Lin.rzTimes _ _ _ q202 100000)
                      have q204 := Tropic.Lin.rzPlus _ _ _ q194 _ (Tropic.Lin.rzPlus _ _ _ q199 _ q203)
                      have q205 := Tropic.Lin.ofGood _ _ true q23 true _ _ (@Tropic.spot_intro _ q24 46 _ 28830678899 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
                      have q206 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 46))) q205 69314
                      have q207 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q204) _ q206
                      have q210 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.radd _ q24 q17 _ q75 _ _ q36 _ _ (@Tropic.spot_intro _ q24 24 _ 28830678899 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q24 _ _
                        (@Tropic.spot_intro _ q24 25 _ 28830678899 rfl rfl) _ _ (@Tropic.spot_intro _ q24 26 _ 28830678899 rfl rfl) _ _ (@Tropic.spot_intro _ q24 24 _ 28830678899 rfl rfl) (@Tropic.Op.subRow _ _ _))
                      have q211 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q61) _ q210
                      have q212 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q24 _ (Tropic.Lin.rzNeg _ _ _ q58) _ q120) _ q211
                      have q213 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 27 _ 28830678899 rfl rfl) _ _ (@Tropic.spot_intro _ q24 26 _ 28830678899 rfl rfl) _ _ q84
                        (@Mist.Rule.log_inv q18))) _ (@Tropic.Lin.rzPlus _ q24 _ (@Tropic.Lin.radd _ q24 _ _ q59 _ _ (@Tropic.spot_intro _ q24 27 _ 28830678899 rfl rfl) _ _ (@Tropic.spot_intro _ q24 28 _ 28830678899 rfl rfl) rfl) _ q65)
                      have q214 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q24 40 _ 28830678899 rfl rfl) _ _ q201 _ _ q75 (Tropic.Op.subRow Mist.kit q17 (Real.log q22))
                      have q215 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q202 3) _ (Tropic.Lin.rzNeg _ _ _ q214)
                      have q216 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q66 _ _ q67 _ _ q57 q68) _ q215
                      have q217 := Tropic.Lin.rzPlus _ _ _ q212 _ (Tropic.Lin.rzPlus _ _ _ q213 _ q216)
                      have q218 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q117 _ q217)
                      have q223 := Tropic.Step.of_zero Mist.kit (Real.log q22) true Real.log_one
                      have q224 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 39))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q201 q223) 2
                      have q225 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 31))) q184 _ q224
                      let q227 : ℝ := Tropic.Op.sub Mist.kit q3 q22
                      let q238 : ℝ := Tropic.Op.sub Mist.kit q16 q22
                      have q243 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 25))) q162 (Tropic.Pack.spot (Nat.pow 28830678899 29)) q182
                      have q244 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 37))) q153 _ q243
                      let q251 : ℝ := Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2)
                      have q255 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 39))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q201 q223) 100000
                      let q268 : ℝ := Tropic.Op.sub Mist.kit q16 (Mist.Rule.nat 8)
                      have q281 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzPlus _ q24 _ (@Tropic.Lin.rzPlus _ q24 _ q35 _ q39) _ (@Tropic.Lin.rzPlus _ q24 _ q41 _ (@Tropic.Lin.rzPlus _ q24 _ q53 _ q44)))
                      have q282 := Tropic.Lin.rzPlus _ _ _ q281 _ (@Tropic.Lin.rzPlus _ q24 _ (@Tropic.Lin.rzPlus _ q24 _ (@Tropic.Lin.rzPlus _ q24 _ q49 _ (Tropic.Lin.rzNeg _ _ _ q58)) _ q211) _ (Tropic.Lin.rzPlus _ _ _ q213 _ q216))
                      have q291 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.rscale _ q24 _ _ q189 _ _ q72 1 100000 (@Mist.Rule.scale_row _ 100000))) 3
                      have q292 := Tropic.Lin.rzPlus _ _ _ q291 _ (@Tropic.Lin.rzTimes _ q24 _ (@Tropic.Lin.rscale _ q24 _ _ q188 q22 _ (@Tropic.spot_intro _ q24 43 q22 28830678899 rfl rfl) 1 69314 (@Mist.Rule.scale_row q22 69314)) 207945)
                      have q293 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.rscale _ q24 _ _ q196 q22 _ (@Tropic.spot_intro _ q24 43 q22 28830678899 rfl rfl) 1 69315 (@Mist.Rule.scale_row q22 69315))) 207942
                      have q294 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q24 _ (Tropic.Lin.rzNeg _ _ _ q191) 207945) _ q293
                      have q295 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q292 _ q294) _ (@Tropic.Lin.rzPlus _ q24 _ (@Tropic.Lin.rzPlus _ q24 _ (@Tropic.Lin.rzTimes _ q24 _ q198 207942) _
                        (@Tropic.Lin.rzTimes _ q24 _ q73 100000)) _ (@Tropic.Lin.rzPlus _ q24 _ (@Tropic.Lin.rzTimes _ q24 _ q77 100000) _ (@Tropic.Lin.rzTimes _ q24 _ q214 100000)))
                      have q296 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 46))) q205 207942
                      have q297 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q295) _ q296
                      have q321 := Tropic.spot_intro Mist.kit q24 40 (Tropic.Op.sub Mist.kit q17 (Real.log q22)) 28830678899 rfl rfl
                      have q333 := fun (q331 : ¬Tropic.Good Mist.kit true false B) => Mist.Rule.bridge_np r B true q152 q331 (Iff.mp q128 (Classical.byContradiction q133))
                      have q337 := fun (q330 : Tropic.Good Mist.kit true true q16) => have q334 := (Tropic.Step.prod_sign _ _ _ q18 rfl _ _ q330 (Classical.byContradiction q333) :); have q335 := (Tropic.Step.prod_sign Mist.kit q14
                        (Tropic.Op.inv Mist.kit q18) q19 (Tropic.Op.divRow Mist.kit q14 q18) false true (Tropic.Step.pow_even Mist.kit r q14 1 rfl) (Iff.mpr q156 q334) :);
                        (@Iff.mp (0 < s) (¬Tropic.Good Mist.kit true true s) q92 hs (Mist.Rule.bridge_nn s q19 true q155 q335) :)
                      have q357 := fun (q1 : (¬(q3 * s / r) ^ 2 * (q3 * max B r) ≤ s :)) => have q90 := (fun (q88 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 s)) => have q89 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                        (Tropic.Op.sub Mist.kit q11 s)) (Tropic.Op.leSub Mist.kit q11 s) q88 :); (q1 q89 :) :); have q100 := (fun (q87 : Tropic.Good Mist.kit false false q5) => have q96 := (Tropic.Step.prod_left Mist.kit q5
                        (Tropic.Op.inv Mist.kit r) q6 (Tropic.Op.divRow Mist.kit q5 r) q87 :); have q97 := (@Iff.mpr (Tropic.Good Mist.kit false false q7) (Tropic.Good Mist.kit false false q6) q95 q96 :);
                        have q98 := (Tropic.Step.prod_left Mist.kit q7 q9 q11 (@Eq.refl ℝ q11) q97 :); (Mist.Rule.bridge_pn q11 s false q90 (Classical.byContradiction q94) (Tropic.Step.of_zero Mist.kit q11 true q98) :) :);
                        have q101 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log s)) (Real.log q5)) false (Mist.Rule.log_mul _ _ _ rfl q100) :); have q102 := (Tropic.Lin.times _ _ _ _
                        (Tropic.Pack.spot (Nat.pow 28830678899 3)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q25 q101) 2 :); have q103 := (Tropic.Lin.plus _ _ _ _ _ q83 _ (Tropic.Lin.plus _ _ _ _ _ q86 _ q102) :); have q108 := (fun
                        (q104 : Tropic.Good Mist.kit false false q6) => have q105 := (@Iff.mpr (Tropic.Good Mist.kit false false q7) (Tropic.Good Mist.kit false false q6) q95 q104 :); have q106 := (Tropic.Step.prod_left Mist.kit q7 q9 q11
                        (@Eq.refl ℝ q11) q105 :); (Mist.Rule.bridge_pn q11 s false q90 (Classical.byContradiction q94) (Tropic.Step.of_zero Mist.kit q11 true q106) :) :); have q109 := (Mist.Rule.log_mul _ _ _
                        (Tropic.Op.divRow Mist.kit q5 r) q108 :); have q110 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit r))) (Real.log q6)) false q109 :);
                        have q111 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro _ q24 9 _ 28830678899 rfl rfl) q110 :); have q112 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 28830678899 9)) q111 2 :);
                        have q125 := (Tropic.Lin.plus _ _ _ _ _ q124 _ (Tropic.Lin.plus _ _ _ _ _ q86 _ q102) :); have q138 := (fun (q127 : Tropic.Good Mist.kit true true q8) => have q135 := (Tropic.Step.prod_right Mist.kit q3 q8 q9 rfl
                        (Tropic.Step.sign_zero Mist.kit q8 q134 q127) :); have q136 := (Tropic.Step.prod_right Mist.kit q7 q9 q11 (@Eq.refl ℝ q11) q135 :); (Mist.Rule.bridge_pn q11 s false q90 (Classical.byContradiction q94)
                        (Tropic.Step.of_zero Mist.kit q11 true q136) :) :); have q143 := (fun (q140 : Tropic.Good Mist.kit false false q9) => have q141 := (Tropic.Step.prod_right Mist.kit q7 q9 q11 (@Eq.refl ℝ q11) q140 :);
                        (Mist.Rule.bridge_pn q11 s false q90 (Classical.byContradiction q94) (Tropic.Step.of_zero Mist.kit q11 true q141) :) :); have q144 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4
                        (Real.log q8)) q10) false (Mist.Rule.log_mul _ _ _ rfl q143) :); have q149 := (fun (q147 : Tropic.Good Mist.kit false false q11) => Mist.Rule.bridge_pn q11 s false q90 (Classical.byContradiction q94)
                        (Tropic.Step.of_zero Mist.kit q11 true q147) :); have q150 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) q10) q12) false (Mist.Rule.log_mul _ _ _ rfl q149) :);
                        have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 28830678899 19)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q46 q150) _ q163 :); have q219 := (Tropic.Lin.plus _ _ _ _ _ q218 _
                        (Tropic.Lin.plus _ _ _ _ _ q86 _ q102) :); have q221 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 28830678899 16)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q50 q144) (Tropic.Pack.spot (Nat.pow 28830678899 19))
                        (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q46 q150) :); have q233 := (fun (q229 : Tropic.Good Mist.kit true true q3) => have q230 := (Tropic.Step.prod_sign Mist.kit q3 q8 q9 (@Eq.refl ℝ q9) true false q229 q134 :);
                        have q231 := (Tropic.Step.prod_sign _ _ _ _ rfl false true (Tropic.Step.pow_even Mist.kit q6 q7 1 rfl) q230 :); (Mist.Rule.bridge_pn q11 s false q90 (Classical.byContradiction q94) q231 :) :); have q274 := (fun
                        (q113 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q8 B)) => have q126 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit B r q113) :); have q139 := (Tropic.Lin.ofGood _ _ true q13 true _ _
                        (@Tropic.spot_intro _ q24 36 _ 28830678899 rfl rfl) (Mist.Rule.bridge_lr q8 r false q126 q138) :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 36))) q139
                        (Tropic.Pack.spot (Nat.pow 28830678899 16)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q50 q144) :); have q146 := (Tropic.Lin.plus _ _ _ _ _ q125 _ (Tropic.Lin.plus _ _ _ _ _ q112 _ q145) :);
                        have q220 := (Tropic.Lin.plus _ _ _ _ _ q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 36))) q139 :); have q222 := (Tropic.Lin.plus _ _ _ _ _ q219 _ (Tropic.Lin.plus _ _ _ _ _ q220 _ q221) :);
                        have q260 := (fun (q186 : ¬(q3 = 2 ∧ ¬Mist.Ultra (v w))) => have q226 := (And.left (@Tropic.Op.orElim _ _ (@loss_cases w _) q186) :); have q228 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false q227)
                        (Tropic.Op.eqSub Mist.kit q3 q22) q226 :); have q234 := (Mist.Rule.bridge_lr q3 q22 false (Tropic.Step.of_zero Mist.kit q227 true q228) q233 :); have q235 := (Tropic.Lin.ofGood _ _ true q13 true _ _
                        (@Tropic.spot_intro _ q24 38 _ 28830678899 rfl rfl) q234 :); have q236 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 38))) q235 3 :); have q247 := (fun
                        (q209 : ¬(q16 = 8 ∧ ¬Mist.Ultra (v w))) => have q237 := (And.left (@Tropic.Op.orElim _ _ (@loss_cases w _) q209) :); have q239 := (@Iff.mp (q16 = 1) (Tropic.Good Mist.kit false false q238)
                        (Tropic.Op.eqSub Mist.kit q16 q22) q237 :); have q240 := (Mist.Rule.bridge_l q16 q22 false (Tropic.Step.of_zero Mist.kit q238 false q239) (Tropic.Step.pos_one Mist.kit) :);
                        have q241 := (Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro _ q24 40 _ 28830678899 rfl rfl) q240 :); have q242 := (Tropic.Lin.plus _ _ _ _ _ q236 (Tropic.Pack.spot (Nat.pow 28830678899 40)) q241 :);
                        have q245 := (Tropic.Lin.plus _ _ _ _ _ q244 _ (Tropic.Lin.plus _ _ _ _ _ q225 _ q242) :); (Tropic.Lin.finish Mist.kit q24 true q13 true (Tropic.Pack.spot (Nat.pow 28830678899 21)) q56 (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 0))
                        (Tropic.Pack.spot (Nat.pow 28830678899 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 3)) (Tropic.Pack.spot (Nat.pow 28830678899 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 2))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 5)) (Tropic.Pack.spot (Nat.pow 28830678899 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 7))))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 4)) (Tropic.Pack.spot (Nat.pow 28830678899 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 8)))) 2) (Tropic.Pack.times
                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 9)) (Tropic.Pack.spot (Nat.pow 28830678899 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 8))))) 2))))
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 28830678899 10)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 36)) (Tropic.Pack.spot (Nat.pow 28830678899 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 0)) (Tropic.Pack.spot (Nat.pow 28830678899 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 16)) (Tropic.Pack.spot (Nat.pow 28830678899 17))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 11)) (Tropic.Pack.spot (Nat.pow 28830678899 17))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 19)) (Tropic.Pack.spot (Nat.pow 28830678899 20))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 18))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 21))
                        (Tropic.Pack.spot (Nat.pow 28830678899 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 37)) (Tropic.Pack.spot
                        (Nat.pow 28830678899 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 22)) 1)
                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 6)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 23))
                        (Tropic.Pack.spot (Nat.pow 28830678899 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 25)) (Tropic.Pack.spot
                        (Nat.pow 28830678899 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 24))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 27)) (Tropic.Pack.spot (Nat.pow 28830678899 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 22)) (Tropic.Pack.spot (Nat.pow 28830678899 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 28)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 29)) (Tropic.Pack.spot (Nat.pow 28830678899 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 28))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 31)) (Tropic.Pack.spot (Nat.pow 28830678899 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 28830678899 38)) (Tropic.Pack.spot (Nat.pow 28830678899 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 0)))) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 28830678899 40)) (Tropic.Pack.spot (Nat.pow 28830678899 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 23)))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 7))) 3) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 3)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 9)) 2)
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 36)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 16)) (Tropic.Pack.spot (Nat.pow 28830678899 19))))) (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 37))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 25))) (Tropic.Pack.spot (Nat.pow 28830678899 29)))) (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 31))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 39))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 38))) 3) (Tropic.Pack.spot (Nat.pow 28830678899 40)))))) (Tropic.Lin.plus _ _ _ _ _ q222 _ q245) 0 (@Tropic.checked _ q24 _ 28830678899 rfl rfl)
                        (Mist.Rule.bridge_s q11 s false q90 q183) :) :); have q250 := (fun (q208 : ¬(q3 = 2 ∧ ¬Mist.Ultra (v w))) => have q248 := (And.right (@Tropic.Op.orElim _ _ (@loss_cases w _) q208) :); (Iff.mp (Iff.refl (¬Mist.Ultra
                        (v w))) (And.right (Classical.byContradiction q247)) q248 :) :); have q252 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false q251) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left
                        (Classical.byContradiction q250)) :); have q253 := (Tropic.Step.of_zero Mist.kit q20 false (Mist.Rule.bridge_eq _ _ q252) :); have q254 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 28830678899 32))
                        (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q78 q253) 100000 :); have q256 := (Tropic.Lin.ofGood _ _ true q23 true _ _ (@Tropic.spot_intro _ q24 38 _ 28830678899 rfl rfl) q234 :); have q257 := (Tropic.Lin.times _ _ _ _
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 38))) q256 100000 :); have q258 := (Tropic.Lin.plus _ _ _ _ _ q254 _ (Tropic.Lin.plus _ _ _ _ _ q255 _ q257) :); (Tropic.Lin.finish Mist.kit q24 true q23 true
                        (Tropic.Pack.spot (Nat.pow 28830678899 44)) q187 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 28830678899 41)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 33)) 100000)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 28830678899 42)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 43)) 69314))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 44)) (Tropic.Pack.spot (Nat.pow 28830678899 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 41))))) 69315))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 45)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 43)) 69315)))) 69314)
                        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 46)) (Tropic.Pack.spot (Nat.pow 28830678899 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 41)))) 69314))
                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 32)) (Tropic.Pack.spot (Nat.pow 28830678899 33))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 0))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 38)) (Tropic.Pack.spot (Nat.pow 28830678899 39))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 0)))) 100000)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 46))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 32)) 100000)
                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 39))) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 38))) 100000))))
                        (Tropic.Lin.plus _ _ _ _ _ q207 _ q258) 69314 (@Tropic.checked _ q24 _ 28830678899 rfl rfl) Mist.Rule.log_two_lower :) :); have q261 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false q251)
                        (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left (Classical.byContradiction q260)) :); have q262 := (Tropic.Step.of_zero Mist.kit q20 true (Mist.Rule.bridge_eq _ _ q261) :);
                        have q263 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 32))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q78 q262) 3 :); have q267 := (fun (q264 : ¬(q16 = 8 ∧ ¬Mist.Ultra (v w))) =>
                        have q265 := (And.right (@Tropic.Op.orElim _ _ (@loss_cases w _) q264) :); (Iff.mp (Iff.refl (¬Mist.Ultra (v w))) (And.right (Classical.byContradiction q260)) q265 :) :); have q269 := (@Iff.mp (q16 = 8)
                        (Tropic.Good Mist.kit false false q268) (Tropic.Op.eqSub Mist.kit q16 (Mist.Rule.nat 8)) (And.left (Classical.byContradiction q267)) :); have q270 := (Tropic.Step.of_zero Mist.kit q21 false
                        (Mist.Rule.bridge_eq _ _ q269) :); have q271 := (Tropic.Lin.plus _ _ _ _ _ q263 (Tropic.Pack.spot (Nat.pow 28830678899 35)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q74 q270) :);
                        have q272 := (Tropic.Lin.plus _ _ _ _ _ q164 _ (Tropic.Lin.plus _ _ _ _ _ q185 _ q271) :); (Tropic.Lin.finish Mist.kit q24 true q13 true (Tropic.Pack.spot (Nat.pow 28830678899 21)) q56 (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 0))
                        (Tropic.Pack.spot (Nat.pow 28830678899 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 3)) (Tropic.Pack.spot (Nat.pow 28830678899 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 2))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 5)) (Tropic.Pack.spot (Nat.pow 28830678899 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 7))))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 4)) (Tropic.Pack.spot (Nat.pow 28830678899 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 8)))) 2) (Tropic.Pack.times
                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 9)) (Tropic.Pack.spot (Nat.pow 28830678899 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 8))))) 2))))
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 28830678899 10)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 36)) (Tropic.Pack.spot (Nat.pow 28830678899 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 0)) (Tropic.Pack.spot (Nat.pow 28830678899 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 16)) (Tropic.Pack.spot (Nat.pow 28830678899 17))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 11)) (Tropic.Pack.spot (Nat.pow 28830678899 17))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 19)) (Tropic.Pack.spot (Nat.pow 28830678899 20))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 18))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 21))
                        (Tropic.Pack.spot (Nat.pow 28830678899 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 37))
                        (Tropic.Pack.spot (Nat.pow 28830678899 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 22)) 1)
                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 6)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 23))
                        (Tropic.Pack.spot (Nat.pow 28830678899 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 25))
                        (Tropic.Pack.spot (Nat.pow 28830678899 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 27))
                        (Tropic.Pack.spot (Nat.pow 28830678899 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 22)) (Tropic.Pack.spot (Nat.pow 28830678899 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 28830678899 29)) (Tropic.Pack.spot (Nat.pow 28830678899 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 31)) (Tropic.Pack.spot (Nat.pow 28830678899 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 28830678899 32)) (Tropic.Pack.spot (Nat.pow 28830678899 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 0)))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.spot (Nat.pow 28830678899 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 33)) 3))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 35)) (Tropic.Pack.spot (Nat.pow 28830678899 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 23)))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 7))) 3) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 3)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 9)) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 36))) (Tropic.Pack.spot (Nat.pow 28830678899 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 19)) (Tropic.Pack.plus (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 29)) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 31)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 32))) 3) (Tropic.Pack.spot (Nat.pow 28830678899 35))))))
                        (Tropic.Lin.plus _ _ _ _ _ q146 _ q272) 0 (@Tropic.checked _ q24 _ 28830678899 rfl rfl) (Mist.Rule.bridge_s q11 s false q90 q183) :) :); have q275 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q274) :);
                        have q276 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log B)) true q275 :); have q277 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
                        (@Tropic.spot_intro _ q24 12 _ 28830678899 rfl rfl) q276 :); have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 12))) q277 (Tropic.Pack.spot (Nat.pow 28830678899 16))
                        (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q50 q144) :); have q279 := (Tropic.Lin.plus _ _ _ _ _ q103 _ (Tropic.Lin.plus _ _ _ _ _ q112 _ q278) :); have q283 := (Tropic.Lin.plus _ _ _ _ _
                        (Tropic.Lin.ofZero _ _ true q13 _ q282) _ (Tropic.Lin.plus _ _ _ _ _ q86 _ q102) :); have q284 := (Tropic.Lin.plus _ _ _ _ _ q283 _ (Tropic.Lin.plus _ _ _ _ _ q112 _ q278) :); have q311 := (Tropic.Lin.plus _ _ _ _
                        (Tropic.Pack.spot (Nat.pow 28830678899 19)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q46 q150) _ q243 :); have q326 := (fun (q298 : ¬(q16 = 8 ∧ ¬Mist.Ultra (v w))) => have q306 := (And.left (@Tropic.Op.orElim _ _
                        (@loss_cases w _) q298) :); have q307 := (@Iff.mp (q16 = 1) (Tropic.Good Mist.kit false false q238) (Tropic.Op.eqSub Mist.kit q16 q22) q306 :); have q308 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q17
                        (Real.log q22)) false (Mist.Rule.bridge_eq _ _ q307) :); have q309 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro _ q24 40 _ 28830678899 rfl rfl) q308 :); have q314 := (fun (q300 : ¬(q3 = 2 ∧ ¬Mist.Ultra
                        (v w))) => have q301 := (And.left (@Tropic.Op.orElim _ _ (@loss_cases w _) q300) :); have q302 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false q227) (Tropic.Op.eqSub Mist.kit q3 q22) q301 :);
                        have q303 := (Mist.Rule.bridge_lr q3 q22 false (Tropic.Step.of_zero Mist.kit q227 true q302) q233 :); have q304 := (Tropic.Lin.ofGood _ _ true q13 true _ _ (@Tropic.spot_intro _ q24 38 _ 28830678899 rfl rfl) q303 :);
                        have q305 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 38))) q304 3 :); have q310 := (Tropic.Lin.plus _ _ _ _ _ q305 (Tropic.Pack.spot (Nat.pow 28830678899 40)) q309 :);
                        have q312 := (Tropic.Lin.plus _ _ _ _ _ q311 _ (Tropic.Lin.plus _ _ _ _ _ q225 _ q310) :); (Tropic.Lin.finish Mist.kit q24 true q13 true (Tropic.Pack.spot (Nat.pow 28830678899 21)) q56 (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 0))
                        (Tropic.Pack.spot (Nat.pow 28830678899 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 3)) (Tropic.Pack.spot (Nat.pow 28830678899 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 2))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 5)) (Tropic.Pack.spot (Nat.pow 28830678899 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 7))))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 4)) (Tropic.Pack.spot (Nat.pow 28830678899 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 8)))) 2) (Tropic.Pack.times
                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 9)) (Tropic.Pack.spot (Nat.pow 28830678899 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 8))))) 2))))
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 28830678899 10)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 12)) (Tropic.Pack.spot (Nat.pow 28830678899 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 0)) (Tropic.Pack.spot (Nat.pow 28830678899 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 16)) (Tropic.Pack.spot (Nat.pow 28830678899 17))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 11)) (Tropic.Pack.spot (Nat.pow 28830678899 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 18)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 19)) (Tropic.Pack.spot
                        (Nat.pow 28830678899 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 21)) (Tropic.Pack.spot
                        (Nat.pow 28830678899 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 20)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 22)) 1)
                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 6)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 23))
                        (Tropic.Pack.spot (Nat.pow 28830678899 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 25)) (Tropic.Pack.spot
                        (Nat.pow 28830678899 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 24))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 27)) (Tropic.Pack.spot (Nat.pow 28830678899 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 22)) (Tropic.Pack.spot (Nat.pow 28830678899 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 28)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 29)) (Tropic.Pack.spot (Nat.pow 28830678899 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 28))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 31)) (Tropic.Pack.spot (Nat.pow 28830678899 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 28830678899 38)) (Tropic.Pack.spot (Nat.pow 28830678899 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 0)))) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 28830678899 40)) (Tropic.Pack.spot (Nat.pow 28830678899 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 23)))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 7))) 3) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 3)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 9)) 2) (Tropic.Pack.plus
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 12))) (Tropic.Pack.spot (Nat.pow 28830678899 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 19)) (Tropic.Pack.plus
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 25))) (Tropic.Pack.spot (Nat.pow 28830678899 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 31)))
                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 39))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 38))) 3) (Tropic.Pack.spot
                        (Nat.pow 28830678899 40)))))) (Tropic.Lin.plus _ _ _ _ _ q284 _ q312) 0 (@Tropic.checked _ q24 _ 28830678899 rfl rfl) (Mist.Rule.bridge_s q11 s false q90 q183) :) :); have q317 := (fun (q299 : ¬(q16 = 8 ∧ ¬Mist.Ultra
                        (v w))) => have q315 := (And.right (@Tropic.Op.orElim _ _ (@loss_cases w _) q299) :); (Iff.mp (Iff.refl (¬Mist.Ultra (v w))) (And.right (Classical.byContradiction q314)) q315 :) :); have q318 := (@Iff.mp (q16 = 8)
                        (Tropic.Good Mist.kit false false q268) (Tropic.Op.eqSub Mist.kit q16 (Mist.Rule.nat 8)) (And.left (Classical.byContradiction q317)) :); have q319 := (Tropic.Step.of_zero Mist.kit q21 false
                        (Mist.Rule.bridge_eq _ _ q318) :); have q320 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 28830678899 35)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q74 q319) 100000 :); have q322 := (Tropic.Step.of_zero Mist.kit
                        (Tropic.Op.sub Mist.kit q17 (Real.log q22)) true (Mist.Rule.bridge_eq _ _ q307) :); have q323 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 40)))
                        (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q321 q322) 100000 :); have q324 := (Tropic.Lin.plus _ _ _ _ _ q255 _ (Tropic.Lin.plus _ _ _ _ _ q320 _ q323) :); (Tropic.Lin.finish Mist.kit q24 true q23 true (Tropic.Pack.spot
                        (Nat.pow 28830678899 44)) q187 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 28830678899 41)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 33)) 100000)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 28830678899 42)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 43)) 69314))) 207945)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 44)) (Tropic.Pack.spot (Nat.pow 28830678899 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 41))))) 207945) (Tropic.Pack.times (Tropic.Pack.swap
                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 45)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 43)) 69315)))) 207942))) (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 46)) (Tropic.Pack.spot (Nat.pow 28830678899 45))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 41)))) 207942) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 28830678899 33)) 3))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 35)) (Tropic.Pack.spot
                        (Nat.pow 28830678899 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 23))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 40)) (Tropic.Pack.spot
                        (Nat.pow 28830678899 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 23)))) 100000)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 46))) 207942)) (Tropic.Pack.plus
                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 39))) 100000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 35)) 100000) (Tropic.Pack.times (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 40))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q297 _ q324) 207944 (@Tropic.checked _ q24 _ 28830678899 rfl rfl) Mist.Rule.log_two_lower :) :); have q327 := (@Iff.mp (q16 = 8)
                        (Tropic.Good Mist.kit false false q268) (Tropic.Op.eqSub Mist.kit q16 (Mist.Rule.nat 8)) (And.left (Classical.byContradiction q326)) :); have q328 := (Tropic.Step.of_zero Mist.kit q21 false
                        (Mist.Rule.bridge_eq _ _ q327) :); have q329 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 28830678899 35)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q74 q328) 100000 :); have q343 := (fun
                        (q290 : ¬Tropic.Good Mist.kit true false q238) => have q338 := (Mist.Rule.bridge_lr q16 q22 false (Tropic.Step.sign_cover _ _ q290) q337 :); have q339 := (Tropic.Lin.ofGood _ _ true q23 true _ _ q321 q338 :);
                        have q340 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 40))) q339 100000 :); have q341 := (Tropic.Lin.plus _ _ _ _ _ q255 _ (Tropic.Lin.plus _ _ _ _ _ q329 _ q340) :);
                        (Tropic.Lin.finish Mist.kit q24 true q23 true (Tropic.Pack.spot (Nat.pow 28830678899 44)) q187 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 41)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 33)) 100000)))) 3) (Tropic.Pack.times
                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 42)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 43)) 69314))) 207945)) (Tropic.Pack.plus
                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 44)) (Tropic.Pack.spot (Nat.pow 28830678899 42))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 41))))) 207945) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 45)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 28830678899 43)) 69315)))) 207942))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 46)) (Tropic.Pack.spot
                        (Nat.pow 28830678899 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 41)))) 207942) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 34)) 1)
                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 33)) 3))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 35)) (Tropic.Pack.spot (Nat.pow 28830678899 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 23))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 40)) (Tropic.Pack.spot (Nat.pow 28830678899 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 23)))) 100000)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 46))) 207942)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 39))) 100000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 28830678899 35)) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 40))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q297 _ q341) 207944
                        (@Tropic.checked _ q24 _ 28830678899 rfl rfl) Mist.Rule.log_two_lower :) :); have q344 := (Mist.Rule.bridge_l q16 q22 false (Classical.byContradiction q343) (Tropic.Step.pos_one Mist.kit) :);
                        have q345 := (Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro _ q24 40 _ 28830678899 rfl rfl) q344 :); have q349 := (fun (q280 : ¬(q3 = 2 ∧ ¬Mist.Ultra (v w))) => have q285 := (And.left
                        (@Tropic.Op.orElim _ _ (@loss_cases w _) q280) :); have q286 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false q227) (Tropic.Op.eqSub Mist.kit q3 q22) q285 :); have q287 := (Mist.Rule.bridge_lr q3 q22 false
                        (Tropic.Step.of_zero Mist.kit q227 true q286) q233 :); have q288 := (Tropic.Lin.ofGood _ _ true q13 true _ _ (@Tropic.spot_intro _ q24 38 _ 28830678899 rfl rfl) q287 :); have q289 := (Tropic.Lin.times _ _ _ _
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 38))) q288 3 :); have q346 := (Tropic.Lin.plus _ _ _ _ _ q289 (Tropic.Pack.spot (Nat.pow 28830678899 40)) q345 :);
                        have q347 := (Tropic.Lin.plus _ _ _ _ _ q311 _ (Tropic.Lin.plus _ _ _ _ _ q225 _ q346) :); (Tropic.Lin.finish Mist.kit q24 true q13 true (Tropic.Pack.spot (Nat.pow 28830678899 21)) q56 (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 0))
                        (Tropic.Pack.spot (Nat.pow 28830678899 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 3)) (Tropic.Pack.spot (Nat.pow 28830678899 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 2))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 5)) (Tropic.Pack.spot (Nat.pow 28830678899 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 7))))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 4)) (Tropic.Pack.spot (Nat.pow 28830678899 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 8)))) 2) (Tropic.Pack.times
                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 9)) (Tropic.Pack.spot (Nat.pow 28830678899 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 8))))) 2))))
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 28830678899 10)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 12)) (Tropic.Pack.spot (Nat.pow 28830678899 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 0)) (Tropic.Pack.spot (Nat.pow 28830678899 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 16)) (Tropic.Pack.spot (Nat.pow 28830678899 17))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 11)) (Tropic.Pack.spot (Nat.pow 28830678899 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 18)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 19)) (Tropic.Pack.spot
                        (Nat.pow 28830678899 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 21)) (Tropic.Pack.spot
                        (Nat.pow 28830678899 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 20)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 22)) 1)
                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 6)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 23))
                        (Tropic.Pack.spot (Nat.pow 28830678899 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 25)) (Tropic.Pack.spot
                        (Nat.pow 28830678899 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 24))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 27)) (Tropic.Pack.spot (Nat.pow 28830678899 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 22)) (Tropic.Pack.spot (Nat.pow 28830678899 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 28)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 29)) (Tropic.Pack.spot (Nat.pow 28830678899 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 28))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 28830678899 31)) (Tropic.Pack.spot (Nat.pow 28830678899 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 28830678899 38)) (Tropic.Pack.spot (Nat.pow 28830678899 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 0)))) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 28830678899 40)) (Tropic.Pack.spot (Nat.pow 28830678899 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 23)))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 28830678899 7))) 3) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 3)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 9)) 2) (Tropic.Pack.plus
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 12))) (Tropic.Pack.spot (Nat.pow 28830678899 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 19)) (Tropic.Pack.plus
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 25))) (Tropic.Pack.spot (Nat.pow 28830678899 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 31)))
                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 39))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 38))) 3) (Tropic.Pack.spot
                        (Nat.pow 28830678899 40)))))) (Tropic.Lin.plus _ _ _ _ _ q284 _ q347) 0 (@Tropic.checked _ q24 _ 28830678899 rfl rfl) (Mist.Rule.bridge_s q11 s false q90 q183) :) :); have q350 := (@Iff.mp (q3 = 2)
                        (Tropic.Good Mist.kit false false q251) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left (Classical.byContradiction q349)) :); have q351 := (Tropic.Step.of_zero Mist.kit q20 true
                        (Mist.Rule.bridge_eq _ _ q350) :); have q352 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 32))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q78 q351) 3 :);
                        have q353 := (Tropic.Lin.plus _ _ _ _ _ q352 (Tropic.Pack.spot (Nat.pow 28830678899 35)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q74 q328) :); have q354 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 28830678899 31))) q184 _ q353 :); have q355 := (Tropic.Lin.plus _ _ _ _ _ q279 _ (Tropic.Lin.plus _ _ _ _ _ q311 _ q354) :);
                        (Tropic.Lin.finish Mist.kit q24 true q13 true (Tropic.Pack.spot (Nat.pow 28830678899 21)) (@Tropic.spot_intro _ _ 21 _ 28830678899 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 0)) (Tropic.Pack.spot (Nat.pow 28830678899 1))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 28830678899 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 3)) (Tropic.Pack.spot (Nat.pow 28830678899 4)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 2))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 5))
                           (Tropic.Pack.spot (Nat.pow 28830678899 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 7))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 28830678899 4)) (Tropic.Pack.spot (Nat.pow 28830678899 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 8)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 28830678899 9)) (Tropic.Pack.spot (Nat.pow 28830678899 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 8))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 10)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 12)) (Tropic.Pack.spot (Nat.pow 28830678899 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 14)))) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 28830678899 0)) (Tropic.Pack.spot (Nat.pow 28830678899 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 16)) (Tropic.Pack.spot (Nat.pow 28830678899 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 15))))) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 11)) (Tropic.Pack.spot (Nat.pow 28830678899 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 18)))) (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 19)) (Tropic.Pack.spot (Nat.pow 28830678899 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 18))))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 21)) (Tropic.Pack.spot (Nat.pow 28830678899 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 28830678899 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                           (Nat.pow 28830678899 6)) 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 23)) (Tropic.Pack.spot (Nat.pow 28830678899 13))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 28830678899 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 25)) (Tropic.Pack.spot (Nat.pow 28830678899 26))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 28830678899 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 27)) (Tropic.Pack.spot (Nat.pow 28830678899 26))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 28830678899 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 22)) (Tropic.Pack.spot (Nat.pow 28830678899 27)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 29)) (Tropic.Pack.spot
                           (Nat.pow 28830678899 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 31)) (Tropic.Pack.spot
                           (Nat.pow 28830678899 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 32))
                           (Tropic.Pack.spot (Nat.pow 28830678899 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 0)))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 34)) 1)
                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 33)) 3))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 35)) (Tropic.Pack.spot
                           (Nat.pow 28830678899 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 23)))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 7))) 3)
                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 3)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28830678899 9)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 28830678899 12))) (Tropic.Pack.spot (Nat.pow 28830678899 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28830678899 19)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 28830678899 25))) (Tropic.Pack.spot (Nat.pow 28830678899 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28830678899 31))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 28830678899 32))) 3) (Tropic.Pack.spot (Nat.pow 28830678899 35)))))) q355 0 (@Tropic.checked _ q24 _ 28830678899 rfl rfl) (Mist.Rule.bridge_s q11 s false q90 q183) :)
                      exact Classical.byContradiction q357))
  have hit (n : ℕ) : ∀ j, w.Gauss (fun _ => s) (revertIter f n j) (w.loss 2 * s) := by
    induction n with
    | zero =>
      intro j
      rw [revertIter]
      exact (w.gauss_zero _).mono hs'.le
    | succ n ih =>
      intro j
      rw [revertIter]
      have h := (hg' j).subst ih (fun _ => hs') (hf.cc_revertIter n)
      simpa only [max_self] using (w.gauss_X (fun _ => s) j).sub h
  apply w.gauss_limit (l := (atTop : Filter ℕ)) (Eventually.of_forall fun n => hit n i)
  intro d
  filter_upwards [eventually_ge_atTop d.degree] with n hn
  exact hf.coeff_revertIter hn i

end OAI.NumberTheory.RankCircuits.EC.World
