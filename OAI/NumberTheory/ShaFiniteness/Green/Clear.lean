-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Green.Height

/-!
# Clearing the slack with a fixed integer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter


lemma clear_slack (E : Geo) :
    ∃ a : ℕ, 0 < a ∧ ∀ (p : Nat.Primes) (e : ℂ ≃+* Cp p),
      (World.fin e).v (a : ℂ) * E.slack (.fin e) ≤ 1 := by
  have h : {p | ¬E.Good p}.Finite := cofinite_good E
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max 2 (E.Cgeo : ℝ)) (by norm_num : (1:ℝ)<2)
  let a := ∏ p ∈ h.toFinset, p.val ^ n
  refine ⟨a,Finset.prod_pos fun p _ => pow_pos p.property.pos _,fun p e => ?_⟩
  by_cases hp : E.Good p
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v (World.fin e)) (Nat.cast a)
     let q3 := Geo.slack E (World.fin e)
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
     have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ _ _ _ q9 _ _ (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl) (@Mist.Rule.eq_log q3 q6 (@Geo.slack_good E p e hp)))
     have q18 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q6)
     have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl) _ _ q8 q18
     have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 q7 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl) _ _ q13 (Tropic.Op.subRow Mist.kit q5 (Real.log q6))
     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
     have q22 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q21)
     have q28 := @Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) a
     have q29 := @Iff.mp (DFunLike.coe (World.v (World.fin e)) (Nat.cast a) ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6) q28
     have q30 := @Mist.Abs.basic ℂ Complex.instField (World.v (World.fin e)) (Nat.cast a)
     have q32 := fun (q27 : ¬Tropic.Good Mist.kit true false q6) => Mist.Rule.bridge_np q2 q6 true q29 q27 (And.left q30)
     have q33 := Mist.Rule.eq_sign _ q6 false (Geo.slack_good _ e hp)
     have q34 := @Iff.mpr (Tropic.Good Mist.kit true false q3) (Tropic.Good Mist.kit true false q6) q33 (Classical.byContradiction q32)
     have q46 := Classical.byContradiction q32
     have q49 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h =>
       q7) (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))) }) 7 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)) 19 rfl rfl
     have q51 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
     have q52 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h =>
       q7) (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))) }) 6 (Real.log q6) 19 rfl rfl
     have q55 := Mist.Rule.eq_sign _ q6 true (Geo.slack_good _ e hp)
     have q60 := fun (q1 : ¬q2 * q3 ≤ 1) => have q26 := (fun (q24 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q6)) => have q25 := (@Iff.mpr (q2 * q3 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q6))
       (Tropic.Op.leSub Mist.kit q4 q6) q24 :); (q1 q25 :) :); have q37 := (fun (q23 : Tropic.Good Mist.kit false false q2) => have q35 := (Tropic.Step.prod_sign _ _ _ q4 (@Eq.refl ℝ q4) _ _
       (Tropic.Step.of_zero Mist.kit q2 true q23) q34 :); (Mist.Rule.bridge_pn q4 q6 false q26 (Classical.byContradiction q32) q35 :) :); have q41 := (fun (q38 : Tropic.Good Mist.kit false false q3) =>
       have q39 := (Tropic.Step.prod_sign Mist.kit q2 q3 q4 (@Eq.refl ℝ q4) false true (And.left q30) (Tropic.Step.of_zero Mist.kit q3 true q38) :); (Mist.Rule.bridge_pn q4 q6 false q26 (Classical.byContradiction q32) q39 :) :);
       have q42 := (Tropic.Step.prod_nz Mist.kit q2 q3 q4 rfl q37 q41 :); have q43 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) false (Mist.Rule.log_mul _ _ _ rfl q42) :);
       have q44 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q12 q43) :); have q48 := (fun (q45 : Tropic.Good Mist.kit true true q2) =>
       have q47 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _ q45 q34 :); (Mist.Rule.bridge_pn q4 q6 false q26 q46 q47 :) :); have q50 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q49 (Mist.Rule.bridge_lr q2 q6 false q29 q48) :);
       have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q52 q51) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q50 :); have q58 := (fun
       (q54 : Tropic.Good Mist.kit true true q6) => have q56 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q6) q55 q54 :); have q57 := (Tropic.Step.prod_sign Mist.kit q2 q3 q4 (@Eq.refl ℝ q4) false true
       (And.left q30) q56 :); (Mist.Rule.bridge_pn q4 q6 false q26 q46 q57 :) :);
       (Tropic.Lin.finish Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit
                                        (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h => q7)
          (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))) }) true q7 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro _ _ 5 _ 19 rfl rfl) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))))
          (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q53) 0
          (@Tropic.checked _ _ _ 19 rfl rfl) (Mist.Rule.bridge_s q4 q6 false q26 q58) :)
     exact Classical.byContradiction q60)
  obtain ⟨b,hb⟩ : p.val ^ n ∣ a :=
    Finset.dvd_prod_of_mem _ (h.mem_toFinset.mpr hp)
  rw [hb,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,World.v_p]
  have hp' : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hx := hn.trans_le (pow_le_pow_left₀ (by norm_num) hp' n)
  rw [inv_pow]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast p.val ^ n
   let q3 := DFunLike.coe (World.v (World.fin e)) (Nat.cast b)
   let q4 := Geo.slack E (World.fin e)
   let q5 : ℝ := Tropic.Op.inv Mist.kit q2
   let q6 : ℝ := Tropic.Op.mul Mist.kit q5 q3
   let q7 := Real.log q6
   let q8 : ℝ := Tropic.Op.mul Mist.kit q6 q4
   let q9 := Real.log q8
   let q10 : ℝ := Tropic.Step.one Mist.kit
   let q11 : ℝ := Tropic.Op.sub Mist.kit q9 (Real.log q10)
   let q12 : ℝ := Tropic.Op.sup Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast E.Cgeo)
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
   have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q52 := fun (q47 : Tropic.Good Mist.kit true true q48) => have q50 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q48) (Tropic.Op.leSub Mist.kit q2 q12) q47 :);
     (@Iff.mp (max (OfNat.ofNat (nat_lit 2)) (Nat.cast E.Cgeo) < HPow.hPow (α := ℝ) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) n) _ (Tropic.Op.ltNot Mist.kit q12 q2) hx q50 :)
   have q56 := @Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) b
   have q57 := @Iff.mp (DFunLike.coe (World.v (World.fin e)) (Nat.cast b) ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q10)) (Tropic.Op.leSub Mist.kit q3 q10) q56
   have q58 := @Mist.Abs.basic ℂ Complex.instField (World.v (World.fin e)) (Nat.cast b)
   have q60 := fun (q55 : ¬Tropic.Good Mist.kit true false q10) => Mist.Rule.bridge_np q3 q10 true q57 q55 (And.left q58)
   have q61 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q4)) (Tropic.Op.leSub Mist.kit q10 q4) (@And.left _ _ (@Geo.slack_basic E _))
   have q63 := fun (q54 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q10 q4 true q61 q54 (Classical.byContradiction q60)
   have q64 := @Iff.mp (q4 ≤ max 2 (Nat.cast E.Cgeo)) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q12)) (Tropic.Op.leSub Mist.kit q4 q12) (Geo.slack_max E (World.fin e))
   have q66 := fun (q53 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q4 q12 true q64 q53 (Classical.byContradiction q63)
   have q67 := Tropic.Step.inv_good Mist.kit q2 q5 rfl true true
   have q70 := fun (q46 : Tropic.Good Mist.kit false false q5) => have q68 := (Iff.mp q67 (Tropic.Step.of_zero Mist.kit q5 true q46) :); (Mist.Rule.bridge_pn q2 q12 false q52 (Classical.byContradiction q66) q68 :)
   have q75 := Tropic.Step.inv_good Mist.kit q2 q5 rfl true false
   have q76 := Tropic.Op.impApp _ _ (@And.left _ _ (@And.right _ _ (@Mist.powFacts _ n))) (Mist.nnonneg p.val)
   have q83 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q87 := Tropic.Step.prod_sign _ _ _ _ rfl _ false (Iff.mpr q75 q76) (And.left q58)
   have q102 := fun (q99 : ¬Tropic.Good Mist.kit true false q48) => have q100 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q48) (Tropic.Op.leSub Mist.kit q2 q12) (Tropic.Step.sign_cover _ _ q99) :);
     (@Iff.mp (max (OfNat.ofNat (nat_lit 2)) (Nat.cast E.Cgeo) < HPow.hPow (α := ℝ) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) n) _ (Tropic.Op.ltNot Mist.kit q12 q2) hx q100 :)
   have q103 := Tropic.Op.maxX ((Mist.kit : Tropic.Kit) :) (((Mist.Rule.nat 2) : ℝ) :) (((Nat.cast E.Cgeo) : ℝ) :)
   have q104 := Mist.Rule.bridge_np q12 (Mist.Rule.nat 2) false q103 (Mist.Rule.pos_nat 0)
   have q105 := Mist.Rule.bridge_l q2 q12 false (Classical.byContradiction q102) q104
   have q106 := Tropic.spot_intro Mist.kit ({ base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                                Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
                                                (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
     (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) (Tropic.fork Mist.kit 10 (fun h => q9) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
     (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q12)) (Tropic.fork Mist.kit 14 (fun h => Real.log q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10))))) }) 15 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) 35 rfl rfl
   have q107 := Tropic.Lin.ofGood _ _ true q11 false _ _ q106 q105
   have q122 := fun (q1 : ¬q2⁻¹ * q3 * q4 ≤ 1) => have q74 := (fun (q72 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q10)) => have q73 := (@Iff.mpr (q2⁻¹ * q3 * q4 ≤ 1) (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q8 q10)) (Tropic.Op.leSub Mist.kit q8 q10) q72 :); (q1 q73 :) :); have q80 := (fun (q71 : Tropic.Good Mist.kit false false q3) => have q77 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Iff.mpr q75 q76)
     (Tropic.Step.of_zero Mist.kit q3 true q71) :); have q78 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q77 (Classical.byContradiction q63) :); (Mist.Rule.bridge_pn q8 q10 false q74 (Classical.byContradiction q60) q78 :) :);
     have q81 := (Tropic.Step.prod_nz Mist.kit q5 q3 q6 (@Eq.refl ℝ q6) q70 q80 :); have q82 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) false
     (Mist.Rule.log_mul _ _ _ rfl q81) :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q15 q83) (Tropic.Pack.spot (Nat.pow 35 5))
     (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q19 q82) :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q45) _ q84 :); have q90 := (fun (q86 : Tropic.Good Mist.kit false false q4) =>
     have q88 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q87 (Tropic.Step.of_zero Mist.kit q4 true q86) :); (Mist.Rule.bridge_pn q8 q10 false q74 (Classical.byContradiction q60) q88 :) :);
     have q91 := (Tropic.Step.prod_nz Mist.kit q6 q4 q8 (@Eq.refl ℝ q8) q81 q90 :); have q92 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) false (Mist.Rule.log_mul _ _ _ rfl q91) :);
     have q96 := (fun (q93 : Tropic.Good Mist.kit true true q4) => have q94 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q87 q93 :); (Mist.Rule.bridge_pn q8 q10 false q74 (Classical.byContradiction q60) q94 :) :);
     have q97 := (Tropic.Lin.ofGood _ _ true q11 true _ _ q41 (Mist.Rule.bridge_lr q4 q12 false q64 q96) :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q26 q92)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q97 :); have q112 := (fun (q108 : Tropic.Good Mist.kit true true q3) => have q109 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Iff.mpr q75 q76) q108 :);
     have q110 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q109 (Classical.byContradiction q63) :); (Mist.Rule.bridge_pn q8 q10 false q74 (Classical.byContradiction q60) q110 :) :); have q113 := (Tropic.Lin.ofGood _ _ true q11 true _ _ q36
     (Mist.Rule.bridge_lr q3 q10 false q57 q112) :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 15)) q107 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ q85 _
     (Tropic.Lin.plus _ _ _ _ _ q98 _ q114) :); have q120 := (fun (q116 : Tropic.Good Mist.kit true true q10) => have q117 := (Tropic.Step.prod_sign _ _ _ _ rfl _ true (Iff.mpr q75 q76) (Mist.Rule.bridge_nn q3 q10 true q57 q116) :);
     have q118 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q117 (Classical.byContradiction q63) :); (Mist.Rule.bridge_pn q8 q10 false q74 (Classical.byContradiction q60) q118 :) :);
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
        (Mist.Rule.bridge_s q8 q10 false q74 q120) :)
   exact Classical.byContradiction q122)

end OAI.NumberTheory.ShaFiniteness
