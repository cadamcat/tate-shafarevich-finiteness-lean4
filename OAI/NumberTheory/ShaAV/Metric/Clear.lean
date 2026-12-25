-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Slack

/-!
# Clearing adelic slack with an integer

Adapted from `ShaFiniteness.Green.Clear`.
-/

public section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV

lemma Slack.clear (s : Slack) :
    ∃ a : ℕ, 0 < a ∧ ∀ {p : Nat.Primes} (e : ℂ ≃+* Cp p),
      (World.fin e).v (a : ℂ) * s (.fin e) ≤ 1 := by
  have h : {p : Nat.Primes | ¬ ∀ e : ℂ ≃+* Cp p, s (.fin e) = 1}.Finite := s.cofinite
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt s.bound (by norm_num : (1:ℝ)<2)
  let a := ∏ p ∈ h.toFinset, p.val ^ n
  refine ⟨a, Finset.prod_pos fun p _ => pow_pos p.property.pos _, fun {p} e => ?_⟩
  by_cases hp : ∀ e : ℂ ≃+* Cp p, s (.fin e) = 1
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v (World.fin e)) (Nat.cast a)
     let q3 := s.toFun (World.fin e)
     let q4 : ℝ := Tropic.Op.mul Mist.kit q2 q3
     let q5 := Real.log q4
     let q6 : ℝ := Tropic.Step.one Mist.kit
     let q7 : ℝ := Tropic.Op.sub Mist.kit q5 (Real.log q6)
     have q8 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit
                                                (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h =>
       q7) (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))) }) 0 (Real.log q2) 19 rfl rfl
     have q9 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit
                                                (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h =>
       q7) (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))) }) 1 (Real.log q3) 19 rfl rfl
     have q10 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h =>
       q7) (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))) }) 2 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) 19 rfl rfl
     have q11 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))
     have q12 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h =>
       q7) (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) 19 rfl rfl
     have q13 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h =>
       q7) (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))) }) 4 q5 19 rfl rfl
     have q14 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5
     have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q10 q14)
     have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q11) _ q15
     have q17 := Tropic.Lin.req _ _ _ _ q9 _ _ (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl) (Mist.Rule.eq_log _ q6 (hp e))
     have q18 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q6)
     have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl) _ _ q8 q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q19
     have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 q7 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl) _ _ q13 (Tropic.Op.subRow Mist.kit q5 (Real.log q6))
     have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q20
     have q23 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q22)
     have q29 := @Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) a
     have q30 := @Iff.mp (DFunLike.coe (World.v (World.fin e)) (Nat.cast a) ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6) q29
     have q31 := @Mist.Abs.basic ℂ Complex.instField (World.v (World.fin e)) (Nat.cast a)
     have q33 := fun (q28 : ¬Tropic.Good Mist.kit true false q6) => Mist.Rule.bridge_np q2 q6 true q30 q28 (And.left q31)
     have q34 := @Iff.mpr (Tropic.Good Mist.kit true false q3) (Tropic.Good Mist.kit true false q6) (Mist.Rule.eq_sign _ q6 false (hp e)) (Classical.byContradiction q33)
     have q46 := Classical.byContradiction q33
     have q49 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h =>
       q7) (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))) }) 7 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)) 19 rfl rfl
     have q51 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
     have q52 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h =>
       q7) (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))) }) 6 (Real.log q6) 19 rfl rfl
     have q59 := fun (q1 : ¬q2 * q3 ≤ 1) => have q27 := (fun (q25 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q6)) => have q26 := (@Iff.mpr (q2 * q3 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q6))
       (Tropic.Op.leSub Mist.kit q4 q6) q25 :); (q1 q26 :) :); have q37 := (fun (q24 : Tropic.Good Mist.kit false false q2) => have q35 := (Tropic.Step.prod_sign _ _ _ q4 (@Eq.refl ℝ q4) _ _
       (Tropic.Step.of_zero Mist.kit q2 true q24) q34 :); (Mist.Rule.bridge_pn q4 q6 false q27 (Classical.byContradiction q33) q35 :) :); have q41 := (fun (q38 : Tropic.Good Mist.kit false false q3) =>
       have q39 := (Tropic.Step.prod_sign Mist.kit q2 q3 q4 (@Eq.refl ℝ q4) false true (And.left q31) (Tropic.Step.of_zero Mist.kit q3 true q38) :); (Mist.Rule.bridge_pn q4 q6 false q27 (Classical.byContradiction q33) q39 :) :);
       have q42 := (Tropic.Step.prod_nz Mist.kit q2 q3 q4 rfl q37 q41 :); have q43 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) false (Mist.Rule.log_mul _ _ _ rfl q42) :);
       have q44 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q12 q43) :); have q48 := (fun (q45 : Tropic.Good Mist.kit true true q2) =>
       have q47 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _ q45 q34 :); (Mist.Rule.bridge_pn q4 q6 false q27 q46 q47 :) :); have q50 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q49 (Mist.Rule.bridge_lr q2 q6 false q30 q48) :);
       have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q52 q51) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q50 :); have q57 := (fun
       (q54 : Tropic.Good Mist.kit true true q6) => have q55 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ q6 true (hp e)) q54 :);
       have q56 := (Tropic.Step.prod_sign Mist.kit q2 q3 q4 (@Eq.refl ℝ q4) false true (And.left q31) q55 :); (Mist.Rule.bridge_pn q4 q6 false q27 q46 q56 :) :);
       (Tropic.Lin.finish Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit
                                        (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h => q7)
          (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))) }) true q7 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro _ _ 5 _ 19 rfl rfl) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))))
          (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q53) 0
          (@Tropic.checked _ _ _ 19 rfl rfl) (Mist.Rule.bridge_s q4 q6 false q27 q57) :)
     exact Classical.byContradiction q59)
  obtain ⟨b, hb⟩ : p.val ^ n ∣ a :=
    Finset.dvd_prod_of_mem _ (h.mem_toFinset.mpr hp)
  rw [hb, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, World.v_p, inv_pow]
  have hp' : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hx := hn.trans_le (pow_le_pow_left₀ (by norm_num) hp' n)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast p.val ^ n
   let q3 := DFunLike.coe (World.v (World.fin e)) (Nat.cast b)
   let q4 := s.toFun (World.fin e)
   let q5 : ℝ := Tropic.Op.inv Mist.kit q2
   let q6 : ℝ := Tropic.Op.mul Mist.kit q5 q3
   let q7 := Real.log q6
   let q8 : ℝ := Tropic.Op.mul Mist.kit q6 q4
   let q9 := Real.log q8
   let q10 : ℝ := Tropic.Step.one Mist.kit
   let q11 : ℝ := Tropic.Op.sub Mist.kit q9 (Real.log q10)
   let q12 := bound s
   have q13 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 0 (Real.log q5) 35 rfl rfl
   have q14 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 1 (Real.log q2) 35 rfl rfl
   have q15 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 2 (Tropic.Step.zero Mist.kit) 35 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Mist.Rule.log_inv q2)
   have q17 := Tropic.Lin.radd _ _ _ _ q13 _ _ (@Tropic.spot_intro _ _ 3 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 35 rfl rfl) rfl
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
   have q19 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) 35 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 6 q7 35 rfl rfl
   have q21 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 4 (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) 35 rfl rfl
   have q22 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7
   have q23 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 q22)
   have q24 := Tropic.Lin.radd _ _ _ _ q20 _ _ (@Tropic.spot_intro _ _ 7 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 _ 35 rfl rfl) rfl
   have q25 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   have q26 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) 35 rfl rfl
   have q27 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 10 q9 35 rfl rfl
   have q28 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 8 (Tropic.Op.add Mist.kit q7 (Real.log q4)) 35 rfl rfl
   have q29 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9
   have q30 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 q29)
   have q31 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 11 q11 35 rfl rfl) _ _ (@Tropic.spot_intro _ _ 12 _ 35 rfl rfl) _ _ q27 (Tropic.Op.subRow Mist.kit q9 (Real.log q10))
   have q32 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzNeg _ _ _ q31)
   have q33 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q12)
   have q34 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ _ 14 _ 35 rfl rfl) _ _ q14 q33
   have q35 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q10)
   have q36 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 16 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10)) 35 rfl rfl
   have q37 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 12 (Real.log q10) 35 rfl rfl
   have q38 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 3 (Real.log q3) 35 rfl rfl
   have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q37 _ _ q38 q35)
   have q40 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q12)
   have q41 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 13 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) 35 rfl rfl
   have q42 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 14 (Real.log q12) 35 rfl rfl
   have q43 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                               (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 7 (Real.log q4) 35 rfl rfl
   have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q41 _ _ q42 _ _ q43 q40) _ q39
   have q45 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q44)
   let q48 : ℝ := Tropic.Op.sub Mist.kit q2 q12
   have q50 := fun (q47 : Tropic.Good Mist.kit true true q48) => have q49 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q48) (Tropic.Op.leSub Mist.kit q2 q12) q47 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q12 q2) hx q49 :)
   have q53 := @Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) b
   have q54 := @Iff.mp (DFunLike.coe (World.v (World.fin e)) (Nat.cast b) ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q10)) (Tropic.Op.leSub Mist.kit q3 q10) q53
   have q55 := @Mist.Abs.basic ℂ Complex.instField (World.v (World.fin e)) (Nat.cast b)
   have q57 := fun (q52 : ¬Tropic.Good Mist.kit true false q10) => Mist.Rule.bridge_np q3 q10 true q54 q52 (And.left q55)
   have q58 := @Iff.mp (1 ≤ q12) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q12)) (Tropic.Op.leSub Mist.kit q10 q12) (one_le_bound s)
   have q60 := fun (q51 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q10 q12 true q58 q51 (Classical.byContradiction q57)
   have q61 := Tropic.Step.inv_good Mist.kit q2 q5 rfl true true
   have q64 := fun (q46 : Tropic.Good Mist.kit false false q5) => have q62 := (Iff.mp q61 (Tropic.Step.of_zero Mist.kit q5 true q46) :); (Mist.Rule.bridge_pn q2 q12 false q50 (Classical.byContradiction q60) q62 :)
   have q69 := Tropic.Step.inv_good Mist.kit q2 q5 rfl true false
   have q70 := Tropic.Op.impApp _ _ (@And.left _ _ (@And.right _ _ (@Mist.powFacts _ n))) (Mist.nnonneg p.val)
   have q73 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q4)) (Tropic.Op.leSub Mist.kit q10 q4) (one_le s (World.fin e))
   have q75 := fun (q72 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q10 q4 true q73 q72 (Classical.byContradiction q57)
   have q81 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q85 := Tropic.Step.prod_sign _ _ _ _ rfl _ false (Iff.mpr q69 q70) (And.left q55)
   have q95 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q12)) (Tropic.Op.leSub Mist.kit q4 q12) (le_bound s (World.fin e))
   have q100 := fun (q98 : ¬Tropic.Good Mist.kit true false q48) => have q99 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q48) (Tropic.Op.leSub Mist.kit q2 q12) (Tropic.Step.sign_cover _ _ q98) :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q12 q2) hx q99 :)
   have q106 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                                Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                                (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 15 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) 35 rfl rfl
   have q122 := fun (q1 : ¬q2⁻¹ * q3 * q4 ≤ 1) => have q68 := (fun (q66 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q10)) => have q67 := (@Iff.mpr (q2⁻¹ * q3 * q4 ≤ 1) (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q8 q10)) (Tropic.Op.leSub Mist.kit q8 q10) q66 :); (q1 q67 :) :); have q78 := (fun (q65 : Tropic.Good Mist.kit false false q3) => have q71 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Iff.mpr q69 q70)
     (Tropic.Step.of_zero Mist.kit q3 true q65) :); have q76 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q71 (Classical.byContradiction q75) :); (Mist.Rule.bridge_pn q8 q10 false q68 (Classical.byContradiction q57) q76 :) :);
     have q79 := (Tropic.Step.prod_nz Mist.kit q5 q3 q6 (@Eq.refl ℝ q6) q64 q78 :); have q80 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) false
     (Mist.Rule.log_mul _ _ _ rfl q79) :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q15 q81) (Tropic.Pack.spot (Nat.pow 35 5))
     (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q19 q80) :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q45) _ q82 :); have q88 := (fun (q84 : Tropic.Good Mist.kit false false q4) =>
     have q86 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q85 (Tropic.Step.of_zero Mist.kit q4 true q84) :); (Mist.Rule.bridge_pn q8 q10 false q68 (Classical.byContradiction q57) q86 :) :);
     have q89 := (Tropic.Step.prod_nz Mist.kit q6 q4 q8 (@Eq.refl ℝ q8) q79 q88 :); have q90 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) false (Mist.Rule.log_mul _ _ _ rfl q89) :);
     have q94 := (fun (q91 : Tropic.Good Mist.kit true true q4) => have q92 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q85 q91 :); (Mist.Rule.bridge_pn q8 q10 false q68 (Classical.byContradiction q57) q92 :) :);
     have q96 := (Tropic.Lin.ofGood _ _ true q11 true _ _ q41 (Mist.Rule.bridge_lr q4 q12 false q95 q94) :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q26 q90)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q96 :); have q104 := (fun (q101 : Tropic.Good Mist.kit true true q12) => have q102 := (Tropic.Step.prod_sign _ _ _ _ rfl false true q85
     (Mist.Rule.bridge_nn q4 q12 true q95 q101) :); (Mist.Rule.bridge_pn q8 q10 false q68 (Classical.byContradiction q57) q102 :) :); have q105 := (Mist.Rule.bridge_l q2 q12 false (Classical.byContradiction q100) q104 :);
     have q107 := (Tropic.Lin.ofGood _ _ true q11 false _ _ q106 q105 :); have q112 := (fun (q108 : Tropic.Good Mist.kit true true q3) => have q109 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Iff.mpr q69 q70) q108 :);
     have q110 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q109 (Classical.byContradiction q75) :); (Mist.Rule.bridge_pn q8 q10 false q68 (Classical.byContradiction q57) q110 :) :); have q113 := (Tropic.Lin.ofGood _ _ true q11 true _ _ q36
     (Mist.Rule.bridge_lr q3 q10 false q54 q112) :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 15)) q107 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ q83 _
     (Tropic.Lin.plus _ _ _ _ _ q97 _ q114) :); have q120 := (fun (q116 : Tropic.Good Mist.kit true true q10) => have q117 := (Tropic.Step.prod_sign _ _ _ _ rfl _ true (Iff.mpr q69 q70) (Mist.Rule.bridge_nn q3 q10 true q54 q116) :);
     have q118 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q117 (Classical.byContradiction q75) :); (Mist.Rule.bridge_pn q8 q10 false q68 (Classical.byContradiction q57) q118 :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                      Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                      (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h =>
        Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h =>
        Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
        Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) true q11 true (Tropic.Pack.spot (Nat.pow 35 11)) (@Tropic.spot_intro _ _ 11 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5))
        (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 35 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 35 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 12)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 35 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))))) q115 0 (@Tropic.checked _ _ _ 35 rfl rfl)
        (Mist.Rule.bridge_s q8 q10 false q68 q120) :)
   exact Classical.byContradiction q122)

end SAV
