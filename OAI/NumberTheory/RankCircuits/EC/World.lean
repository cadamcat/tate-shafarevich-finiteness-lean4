-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.EC.Atlas
public import OAI.NumberTheory.RankCircuits.Mist.Absolute

/-!
# Absolute values

For `w : World`, `[Mist.Ultra w.v]` expresses that `w` is finite.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) (g : ℂ ≃+* ℂ) {p : Nat.Primes} (e : ℂ ≃+* Cp p)

lemma v_inf (x) : (inf g).v x = ‖g x‖ := rfl

lemma v_fin (x) : (fin e).v x = ‖e x‖ := rfl

instance : Mist.Ultra (fin e).v :=
  ⟨fun x y ↦ by simp only [v_fin,map_add]; exact PadicComplex.isNonarchimedean ..⟩

lemma inf_nat (n : ℕ) : (inf g).v (n:ℂ) = n := by rw [v_inf]; simp

lemma inf_num (n : ℕ) [n.AtLeastTwo] :
    (inf g).v (OfNat.ofNat n) = n := inf_nat g n

lemma inf_int (n : ℤ) : (inf g).v (n:ℂ) = |(n:ℝ)| := by rw [v_inf]; simp

lemma not_ultra : ¬ Mist.Ultra (inf g).v := by
  intro h; (set_option backward.isDefEq.respectTransparency false in
            have q2 := Mist.Rule.scale_row (Real.log (Mist.Rule.nat 2)) 100000
            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            let q4 := DFunLike.coe (v (inf g)) 2
            let q5 := Real.log q4
            let q6 : ℝ := Tropic.Step.one Mist.kit
            let q7 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q6)
            let q8 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q6)
            let q9 : (Tropic.Basis Mist.kit) := { base := 9610492967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit q5 (Real.log q6)) fun h => Real.log q6)
                                                    (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 6
              (Tropic.fork Mist.kit 5 (fun h => Mist.Rule.scale 69314 q6) fun h => q6) (Tropic.fork Mist.kit 7 (fun h => q7) (Tropic.fork Mist.kit 8 (fun h => Mist.Rule.scale 69315 q6) fun h => q8))) }
            have q10 := Tropic.spot_intro Mist.kit q9 3 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9610492967 rfl rfl
            have q11 := Tropic.spot_intro Mist.kit q9 4 (Real.log (Mist.Rule.nat 2)) 9610492967 rfl rfl
            have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ q2)
            have q13 := Tropic.spot_intro Mist.kit q9 5 (Mist.Rule.scale 69314 q6) 9610492967 rfl rfl
            have q14 := Tropic.spot_intro Mist.kit q9 6 q6 9610492967 rfl rfl
            have q15 := Tropic.Lin.rscale Mist.kit q9 (Mist.Rule.scale 69314 q6) (Tropic.Pack.spot (Nat.pow 9610492967 5)) q13 q6 (Tropic.Pack.spot (Nat.pow 9610492967 6)) q14 1 69314 (Mist.Rule.scale_row q6 69314)
            have q16 := Tropic.Lin.rzTimes Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 6)) 69314))) q15 69315
            have q17 := Tropic.spot_intro Mist.kit q9 1 (Real.log q6) 9610492967 rfl rfl
            have q18 := Tropic.spot_intro Mist.kit q9 2 q5 9610492967 rfl rfl
            have q19 := Tropic.spot_intro Mist.kit q9 0 (Tropic.Op.sub Mist.kit q5 (Real.log q6)) 9610492967 rfl rfl
            have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ q17 _ _ q18 (Tropic.Op.subRow Mist.kit q5 (Real.log q6))
            have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q20 100000) _ (Tropic.Lin.rzPlus _ _ _ q12 _ q16)
            have q22 := Tropic.spot_intro Mist.kit q9 7 q7 9610492967 rfl rfl
            have q23 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q6)
            have q24 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 7)) (Tropic.Pack.spot (Nat.pow 9610492967 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 3))))
              (Tropic.Lin.radd _ _ _ _ q22 _ _ q13 _ _ q10 q23)
            have q25 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q9 _ (@Tropic.Lin.rscale _ q9 _ _ (@Tropic.spot_intro _ q9 8 _ 9610492967 rfl rfl) q6 _ q14 1 69315 (@Mist.Rule.scale_row q6 69315))) 69314
            have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q24 69315) _ q25
            have q27 := Mist.Rule.eq_log _ (Mist.Rule.nat 2) (@inf_num g _ q3)
            have q28 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.req _ _ _ _ q18 _ _ q11 q27) 100000
            have q29 := Tropic.spot_intro Mist.kit q9 9 q8 9610492967 rfl rfl
            have q30 := Tropic.spot_intro Mist.kit q9 8 (Mist.Rule.scale 69315 q6) 9610492967 rfl rfl
            have q31 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q6)
            have q32 := Tropic.Lin.rzTimes Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 9)) (Tropic.Pack.spot (Nat.pow 9610492967 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 3))))
              (Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q10 q31) 69314
            have q33 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q28)
            have q34 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q33)
            have q35 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
            have q36 := Tropic.Lin.times Mist.kit q9 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 1))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q17 q35) 100000
            have q37 := Tropic.Lin.plus Mist.kit q9 true q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 0)) (Tropic.Pack.spot (Nat.pow 9610492967 1)))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 2)))) 100000) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
              (Tropic.Pack.spot (Nat.pow 9610492967 4)) 100000)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
              (Nat.pow 9610492967 6)) 69314))) 69315))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 7)) (Tropic.Pack.spot
              (Nat.pow 9610492967 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 3))))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 8)) 1)
              (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 6)) 69315)))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 9))
              (Tropic.Pack.spot (Nat.pow 9610492967 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 3)))) 69314) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 2)) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 9610492967 4)))) 100000)))) q34 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 1))) 100000) q36
            have q39 := Mist.Rule.eq_sign _ (Mist.Rule.nat 2) true (@inf_num g _ q3)
            have q41 := fun (q38 : Tropic.Good Mist.kit true true q4) => have q40 := (@Iff.mp (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true (Mist.Rule.nat 2)) q39 q38 :); (Mist.Rule.pos_nat _ q40 :)
            have q42 := @Iff.mp (DFunLike.coe (v (inf g)) 2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q6)) (Tropic.Op.leSub Mist.kit q4 q6) (@Mist.Ultra.num _ _ _ h _ q3)
            have q43 := Tropic.Lin.ofGood _ _ true q7 true _ _ q19 (Mist.Rule.bridge_lr q4 q6 false q42 q41)
            have q44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 0))) q43 100000
            have q45 := Tropic.Step.sign_cover Mist.kit q8 Mist.Rule.log_two_upper
            have q46 := Tropic.Lin.ofGood Mist.kit q9 true q7 true q8 (Tropic.Pack.spot (Nat.pow 9610492967 9)) q29 q45
            have q47 := Tropic.Lin.times Mist.kit q9 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 9))) q46 69314
            have q48 := Tropic.Lin.plus Mist.kit q9 true q7 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 0))) 100000) q44 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 9610492967 9))) 69314) q47
            have q49 := Tropic.Lin.finish Mist.kit q9 true q7 true (Tropic.Pack.spot (Nat.pow 9610492967 7)) (@Tropic.spot_intro _ _ 7 _ 9610492967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 0)) (Tropic.Pack.spot (Nat.pow 9610492967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 2)))) 100000)
              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 4)) 100000)))) (Tropic.Pack.times
              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 6)) 69314))) 69315))) (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 7)) (Tropic.Pack.spot (Nat.pow 9610492967 5))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 9610492967 3))))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
              (Nat.pow 9610492967 6)) 69315)))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 9)) (Tropic.Pack.spot (Nat.pow 9610492967 8))) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 9610492967 3)))) 69314) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 4)))) 100000)))) (Tropic.Pack.times
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 1))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 0))) 100000) (Tropic.Pack.times (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 9610492967 9))) 69314))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q48) 69314 (@Tropic.checked _ q9 _ 9610492967 rfl rfl) Mist.Rule.log_two_lower
            exact Classical.byContradiction (fun (q1 : ¬False) => q49))

lemma v_rat_inf (q : ℚ) : (inf g).v (q:ℂ) = |(q:ℝ)| := by rw [v_inf]; simp

lemma v_rat_fin (q : ℚ) : (fin e).v (q:ℂ) = ‖(q:ℚ_[p.val])‖ := by
  rw [v_fin,map_ratCast,←PadicComplex.norm_extends']
  congr 1
  exact (map_ratCast (algebraMap ℚ_[p.val] (Cp p)) _).symm

lemma v_int_fin (n : ℤ) : (fin e).v (n:ℂ) = ‖(n:ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n

lemma v_nat_fin (n : ℕ) : (fin e).v (n:ℂ) = ‖(n:ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n

lemma v_int_unit (n : ℤ) : (fin e).v (n:ℂ) = 1 ↔ ¬(p.val:ℤ) ∣ n := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (v (fin e)) (Int.cast n)
   let q3 : ℤ := Nat.cast p.val
   let q4 := Real.log q2
   let q5 : ℝ := Tropic.Step.one Mist.kit
   let q6 : ℝ := Tropic.Op.sub Mist.kit q4 (Real.log q5)
   let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log q5) q4
   let q8 : (Tropic.Basis Mist.kit) := { base := 9, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h => q4) fun h => q7) }
   have q9 := Tropic.spot_intro Mist.kit q8 1 (Real.log q5) 9 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 0 q6 9 rfl rfl) _ _ q9 _ _ (Tropic.spot_intro Mist.kit q8 2 q4 9 rfl rfl) (Tropic.Op.subRow Mist.kit q4 (Real.log q5))
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 3 q7 9 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q8 2 q4 9 rfl rfl) _ _ q9 (Tropic.Op.subRow Mist.kit (Real.log q5) q4)
   have q12 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
   have q16 := @congrArg _ Prop _ _ (fun _a => _a < 1 ↔ q3 ∣ n) (@v_int_fin p e n)
   have q17 := propext (@Padic.norm_intCast_lt_one_iff _ (primeFact p) n)
   have q18 := id (@congrArg _ Prop _ _ (fun _a => _a ↔ q3 ∣ n) q17)
   let q23 : ℝ := Tropic.Op.sub Mist.kit q2 q5
   let q29 : ℝ := Tropic.Op.sub Mist.kit q5 q2
   have q40 := @Mist.Ultra.int _ _ _ (@instUltraComplexVFin p e) n
   have q41 := @Iff.mp (DFunLike.coe (v (fin e)) (Int.cast n) ≤ 1) (Tropic.Good Mist.kit true true q23) (Tropic.Op.leSub Mist.kit q2 q5) q40
   have q64 := fun (q1 : ¬(q2 = 1 ↔ ¬q3 ∣ n)) => have q34 := (fun (q13 : ¬Tropic.Op.le Mist.kit q5 q2) => have q19 := (@Iff.mpr (q2 < 1) _ (Tropic.Op.ltNot Mist.kit q2 q5) q13 :); have q20 := (Iff.mp (Eq.mpr (id q16) (Eq.mpr q18 (@Iff.rfl
     (q3 ∣ n)))) q19 :); have q21 := (fun (q15 : ¬q3 ∣ n) => Iff.mp (Iff.refl (¬q3 ∣ n)) q15 q20 :); have q22 := (fun (q14 : ¬q2 = 1) => q1 (Tropic.Op.iffNeg _ _ q14 q21) :); have q24 := (@Iff.mp (q2 = 1)
     (Tropic.Good Mist.kit false false q23) (Tropic.Op.eqSub Mist.kit q2 q5) (Classical.byContradiction q22) :); have q25 := (Tropic.Step.of_zero Mist.kit q6 false (Mist.Rule.bridge_eq _ _ q24) :);
     have q26 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro Mist.kit q8 0 q6 9 rfl rfl) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ q8 _ q7 _ (@Tropic.Lin.rzPlus _ q8 _ (@Tropic.Lin.rzNeg _ q8 _ q10) _
     (@Tropic.Lin.rzNeg _ q8 _ q11))) (Tropic.Pack.spot (Nat.pow 9 0)) q26 :); have q31 := (fun (q28 : Tropic.Good Mist.kit true true q29) => @Iff.mp (q2 < 1) _ (Tropic.Op.ltNot Mist.kit q2 q5) (@Iff.mpr _ _ (Eq.mpr (id q16) (Eq.mpr q18
     (@Iff.rfl (q3 ∣ n)))) q20) (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q5 q2) q28) :); have q32 := (Mist.Rule.bridge_np q2 q5 false (Tropic.Step.of_zero Mist.kit q23 false q24) (Tropic.Step.pos_one Mist.kit) :);
     (Tropic.Lin.finish Mist.kit q8 true q7 true (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro Mist.kit q8 3 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q27 0 (@Tropic.checked _ q8 _ 9 rfl rfl) (Mist.Rule.bridge_s q5 q2 false q31 q32) :) :); have q35 := (@Iff.mp _
     (Tropic.Good Mist.kit true true q29) (Tropic.Op.leSub Mist.kit q5 q2) (Classical.byContradiction q34) :); have q36 := (Mist.Rule.bridge_lr q5 q2 false q35 (Tropic.Step.pos_one Mist.kit) :);
     have q37 := (Tropic.Lin.ofGood _ _ true q6 true _ _ (Tropic.spot_intro Mist.kit q8 3 q7 9 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q37 :); have q57 := (fun
     (q43 : q3 ∣ n) => have q46 := (fun (q45 : ¬q3 ∣ n) => Iff.mp (Iff.refl (¬q3 ∣ n)) q45 q43 :); have q47 := (fun (q44 : ¬q2 = 1) => q1 (Tropic.Op.iffNeg _ _ q44 q46) :); have q48 := (@Iff.mp (q2 = 1)
     (Tropic.Good Mist.kit false false q23) (Tropic.Op.eqSub Mist.kit q2 q5) (Classical.byContradiction q47) :); have q49 := (Tropic.Step.of_zero Mist.kit q6 false (Mist.Rule.bridge_eq _ _ q48) :);
     have q50 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro Mist.kit q8 0 q6 9 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ q8 _ q7 _ (@Tropic.Lin.rzPlus _ q8 _ (@Tropic.Lin.rzNeg _ q8 _ q10) _
     (@Tropic.Lin.rzNeg _ q8 _ q11))) (Tropic.Pack.spot (Nat.pow 9 0)) q50 :); have q54 := (fun (q52 : Tropic.Good Mist.kit true true q29) => @Iff.mp (q2 < 1) _ (Tropic.Op.ltNot Mist.kit q2 q5) (@Iff.mpr _ _ (Eq.mpr (id q16) (Eq.mpr q18
     (@Iff.rfl (q3 ∣ n)))) q43) (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q5 q2) q52) :); have q55 := (Mist.Rule.bridge_np q2 q5 false (Tropic.Step.of_zero Mist.kit q23 false q48) (Tropic.Step.pos_one Mist.kit) :);
     (Tropic.Lin.finish Mist.kit q8 true q7 true (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro Mist.kit q8 3 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q51 0 (@Tropic.checked _ q8 _ 9 rfl rfl) (Mist.Rule.bridge_s q5 q2 false q54 q55) :) :); have q59 := (fun
     (q39 : Tropic.Good Mist.kit true false q23) => have q42 := (@Iff.mpr (q2 = 1) (Tropic.Good Mist.kit false false q23) (Tropic.Op.eqSub Mist.kit q2 q5) (Tropic.Step.sign_zero _ _ q39 q41) :); have q58 := (Tropic.Op.iffPos _ _ q42
     (Iff.mpr (Iff.refl (¬q3 ∣ n)) q57) :); (q1 q58 :) :); have q62 := (fun (q60 : Tropic.Good Mist.kit true true q2) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q5 q2 true q35 q60) :);
     (Tropic.Lin.finish Mist.kit q8 true q6 false (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
        (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 9 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) q38 0 (@Tropic.checked _ q8 _ 9 rfl rfl) (Mist.Rule.bridge_sr q2 q5 false q59 q62) :)
   exact Classical.byContradiction q64)

lemma v_nat_unit (n : ℕ) : (fin e).v (n:ℂ) = 1 ↔ ¬p.val ∣ n := by exact_mod_cast v_int_unit e n

lemma v_p : (fin e).v (p.val:ℂ) = (p.val:ℝ)⁻¹ := by
  rw [v_nat_fin,Padic.norm_p]

lemma v_int_both (n : ℤ) (h : n ≠ 0) :
    1 ≤ |(n:ℝ)| ∧ |(n:ℝ)|⁻¹ ≤ w.v (n:ℂ) ∧ w.v (n:ℂ) ≤ |(n:ℝ)| := by
  have one : 1 ≤ |(n:ℝ)| := by exact_mod_cast show (1:ℤ) ≤ |n| by have := abs_pos.mpr h; omega
  cases w with
  | inf => (set_option backward.isDefEq.respectTransparency false in
            rename_i qi1
            let q2 := DFunLike.coe (v (inf qi1)) (Int.cast n)
            let q3 : ℝ := Tropic.Op.sup Mist.kit (@Int.cast Real Real.instIntCast n) (Tropic.Op.neg Mist.kit (@Int.cast Real Real.instIntCast n))
            let q4 : ℝ := Tropic.Op.inv Mist.kit q3
            let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)
            let q6 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
            let q7 : (Tropic.Basis Mist.kit) := { base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q3)) fun h =>
                                                    Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Real.log q4)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
              Tropic.Step.zero Mist.kit) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) fun h => q6)) }
            have q8 := Tropic.spot_intro Mist.kit q7 0 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q3)) 21 rfl rfl
            have q9 := Tropic.spot_intro Mist.kit q7 1 (Real.log q3) 21 rfl rfl
            have q10 := Tropic.spot_intro Mist.kit q7 2 (Real.log (Tropic.Step.one Mist.kit)) 21 rfl rfl
            have q11 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q3)
            have q12 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q11) 2
            have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q7 _ _ (@Tropic.spot_intro _ q7 3 _ 21 rfl rfl) _ _ q9 _ _ (@Tropic.spot_intro _ q7 4 _ 21 rfl rfl) (@Mist.Rule.log_inv q3))
            have q14 := Tropic.spot_intro Mist.kit q7 6 (Real.log q2) 21 rfl rfl
            have q15 := Tropic.spot_intro Mist.kit q7 3 (Real.log q4) 21 rfl rfl
            have q16 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q2)
            have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q7 5 q5 21 rfl rfl) _ _ q14 _ _ q15 q16
            have q18 := Tropic.Lin.req _ _ _ _ q14 _ _ q9 (Mist.Rule.eq_log _ q3 (inf_int qi1 n))
            have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
            have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13) _ q19
            have q21 := Tropic.spot_intro Mist.kit q7 4 (Tropic.Step.zero Mist.kit) 21 rfl rfl
            have q22 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
            have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q21 q22)
            have q24 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
            have q25 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q10 q24) 2
            have q26 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
            have q27 := @Iff.mp (@LE.le ℝ _ 1 (|Int.cast n|)) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3)) q26 one
            have q28 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) q3 false q27 (Tropic.Step.pos_one Mist.kit)
            have q29 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q8 q28) 2
            have q30 := Tropic.Lin.plus _ _ _ _ _ q23 _ (Tropic.Lin.plus _ _ _ _ _ q25 _ q29)
            let q33 : ℝ := Tropic.Op.sub Mist.kit q2 q3
            have q36 := fun (q34 : Tropic.Good Mist.kit true true q3) => have q35 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q3 true q27 q34 :); (Tropic.Step.pos_one _ q35 :)
            have q38 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
            have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q7 7 q6 21 rfl rfl) _ _ q9 _ _ q14 q38
            have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q39) _ (Tropic.Lin.rzNeg _ _ _ q18)
            have q42 := fun (q37 : ¬Tropic.Good Mist.kit true true q6) => Tropic.Lin.finish Mist.kit q7 true q6 true (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro Mist.kit q7 7 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))) (Tropic.Lin.ofZero _ _ true q6 _ q40) 0 (@Tropic.checked _ q7 _ 21 rfl rfl) q37
            have q44 := fun (q32 : ¬Tropic.Good Mist.kit true true q33) => Mist.Rule.bridge_s _ _ false q32 q36 (Classical.byContradiction q42)
            have q45 := @Iff.mpr (q2 ≤ |Int.cast n|) (Tropic.Good Mist.kit true true q33) (Tropic.Op.leSub Mist.kit q2 q3) (Classical.byContradiction q44)
            have q50 := fun (q48 : Tropic.Good Mist.kit true true q2) => have q49 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q3 true q27 (@Iff.mp _ _ (@Mist.Rule.eq_sign q2 q3 _ (inf_int qi1 n)) q48) :);
              (Tropic.Step.pos_one _ q49 :)
            have q52 := fun (q1 : @Not (@And (@LE.le ℝ _ 1 (|Int.cast n|)) (|Int.cast n|⁻¹ ≤ q2 ∧ q2 ≤ |Int.cast n|))) => have q47 := (fun (q31 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q2)) => have q46 := (@Iff.mpr
              (|Int.cast n|⁻¹ ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q2)) (Tropic.Op.leSub Mist.kit q4 q2) q31 :); (q1 (And.intro one (And.intro q46 q45)) :) :);
              (Tropic.Lin.finish Mist.kit q7 true q5 true (Tropic.Pack.spot (Nat.pow 21 5)) (@Tropic.spot_intro _ _ 5 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5))
                 (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) 2))) q30 0
                 (@Tropic.checked _ q7 _ 21 rfl rfl) (Mist.Rule.bridge_s q4 q2 false q47 q50) :)
            exact Classical.byContradiction q52)
  | @fin p e =>
    refine ⟨one,?_,(Mist.Ultra.int _ n).trans one⟩
    let k := padicValInt p.val n
    rw [v_int_fin,Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr h),Padic.valuation_intCast,
      zpow_neg,zpow_natCast]
    have pp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
    apply inv_anti₀ (pow_pos pp k)
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr (show (p.val:ℤ)^k ∣ n from padicValInt_dvd _))

lemma v_nat_both (n : ℕ) (h : n ≠ 0) :
    1 ≤ (n:ℝ) ∧ (n:ℝ)⁻¹ ≤ w.v (n:ℂ) ∧ w.v (n:ℂ) ≤ n := by
  simpa using w.v_int_both n (by exact_mod_cast h)

lemma v_of_pow {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z^n = 1) : w.v z = 1 := by
  apply pow_left_inj₀ (w.v.nonneg z) zero_le_one hn.ne' |>.mp
  rw [← map_pow,h,map_one,one_pow]

@[simp] lemma v_phase (x y) : w.v (phase x y) = 1 := by
  obtain ⟨_,h,d⟩ := phase_tors x y
  exact w.v_of_pow h d

@[simp] lemma v_chi {n} (x y : Grid n) : w.v (Grid.chi n x y) = 1 := by simp [Grid.chi_def]

/-- Archimedean loss. -/
def loss : World → ℝ → ℝ
  | .inf _, r => r
  | .fin _, _ => 1

@[simp] lemma loss_inf (r) : (inf g).loss r = r := rfl

lemma loss_ultra [Mist.Ultra w.v] (r) : w.loss r = 1 := by
  cases w with
  | inf g => exact (not_ultra g inferInstance).elim
  | fin => rfl

@[simp] lemma loss_fin (r) : (fin e).loss r = 1 := rfl

lemma loss_cases (r) :
    (w.loss r = r ∧ ¬Mist.Ultra w.v) ∨ (w.loss r = 1 ∧ Mist.Ultra w.v) := by
  cases w with
  | inf => exact .inl ⟨rfl, not_ultra _⟩
  | fin => exact .inr ⟨rfl,inferInstance⟩

lemma v_add (x y) : w.v (x+y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  cases w with
  | inf g => rw [loss_inf]; (set_option backward.isDefEq.respectTransparency false in
                             let q2 := v (inf g)
                             let q3 := DFunLike.coe q2 (x + y)
                             have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q5 := DFunLike.coe q2 x
                             let q6 := DFunLike.coe q2 y
                             let q7 := 2 * max q5 q6
                             let q8 : ℝ := Tropic.Op.add Mist.kit q5 q6
                             let q9 : ℝ := Tropic.Op.sup Mist.kit q5 q6
                             let q10 : ℝ := Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q9
                             let q11 : ℝ := Tropic.Op.sub Mist.kit q3 q10
                             let q12 : ℝ := Tropic.Op.sub Mist.kit q3 q8
                             let q13 : (Tropic.Basis Mist.kit) := { base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => q6) (Tropic.fork Mist.kit 2 (fun h => q8)
                                                                      (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit q9 q5) fun h => q9))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit q9 q6)
                               fun h => q10) (Tropic.fork Mist.kit 7 (fun h => q11) (Tropic.fork Mist.kit 8 (fun h => q3) fun h => q12))) }
                             have q14 := Tropic.spot_intro Mist.kit q13 3 (Tropic.Op.sub Mist.kit q9 q5) 23 rfl rfl
                             have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro Mist.kit q13 0 q5 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 4 q9 23 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q5)
                             have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 5 _ 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 4 q9 23 rfl rfl)
                               (Tropic.Op.subRow Mist.kit q9 q6)
                             have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q16)
                             have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 0 q5 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 2 q8 23 rfl rfl) rfl
                             have q19 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q13 6 q10 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 4 q9 23 rfl rfl) _ _ (Mist.Rule.scaleLeft _ _ _ (@Eq.refl ℝ q10))
                             have q20 := Tropic.Lin.radd Mist.kit q13 q12 (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro Mist.kit q13 9 q12 23 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 23 2))
                               (Tropic.spot_intro Mist.kit q13 2 q8 23 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro Mist.kit q13 8 q3 23 rfl rfl) (Tropic.Op.subRow Mist.kit q3 q8)
                             have q21 := Tropic.Lin.radd Mist.kit q13 q11 (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro Mist.kit q13 7 q11 23 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 23 6))
                               (Tropic.spot_intro Mist.kit q13 6 q10 23 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro Mist.kit q13 8 q3 23 rfl rfl) (Tropic.Op.subRow Mist.kit q3 q10)
                             have q22 := Tropic.Lin.rzNeg Mist.kit q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) q21
                             have q23 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q20)
                             have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q17) _ q23
                             have q25 := Tropic.Lin.ofGood _ _ true q11 false _ _ q14 (Tropic.Op.maxX Mist.kit q5 q6)
                             have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q24) (Tropic.Pack.spot (Nat.pow 23 3)) q25
                             have q27 := @AbsoluteValue.add_le ℂ ℝ Complex.instSemiring Real.semiring Real.partialOrder q2 x y
                             have q28 := @Iff.mp (DFunLike.coe q2 (x + y) ≤ q5 + q6) (Tropic.Good Mist.kit true true q12) (Tropic.Op.leSub Mist.kit q3 q8) q27
                             have q29 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro Mist.kit q13 9 q12 23 rfl rfl) q28
                             have q30 := Tropic.spot_intro Mist.kit q13 5 (Tropic.Op.sub Mist.kit q9 q6) 23 rfl rfl
                             have q31 := Tropic.Lin.ofGood _ _ true q11 false _ _ q30 (Tropic.Op.maxY Mist.kit q5 q6)
                             have q32 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q29
                             have q37 := fun (q1 : ¬q3 ≤ q7) => have q35 := (fun (q33 : Tropic.Good Mist.kit true true q11) => have q34 := (@Iff.mpr (q3 ≤ q7) (Tropic.Good Mist.kit true true q11) (Tropic.Op.leSub Mist.kit q3 q10) q33 :);
                               (q1 q34 :) :); (Tropic.Lin.finish Mist.kit q13 true q11 true (Tropic.Pack.spot (Nat.pow 23 7)) (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 4)) 2))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))) (Tropic.Pack.spot
                                                 (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q32) 0
                                                 (@Tropic.checked _ q13 _ 23 rfl rfl) q35 :)
                             exact Classical.byContradiction q37)
  | fin => (set_option backward.isDefEq.respectTransparency false in
            rename_i qi1 qi2
            let q2 := v (fin qi2)
            let q3 := DFunLike.coe q2 (x + y)
            have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            let q5 := loss (fin qi2) 2
            let q6 := DFunLike.coe q2 x
            let q7 := DFunLike.coe q2 y
            let q8 : ℝ := Tropic.Op.sup Mist.kit q6 q7
            let q9 : ℝ := Tropic.Op.mul Mist.kit q5 q8
            let q10 := Real.log q9
            let q11 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q8)) q10
            let q12 : ℝ := Tropic.Op.sub Mist.kit (Real.log q3) q10
            let q13 : (Tropic.Basis Mist.kit) := { base := 23, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q6)) (Tropic.fork Mist.kit 1 (fun h =>
                                                     Real.log q6) fun h => Real.log q8)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q8))
                                                     (Tropic.fork Mist.kit 5 (fun h => q11) fun h => q10))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => q12) (Tropic.fork Mist.kit 8 (fun h => Real.log q3) fun h =>
              Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q7))
              (Tropic.fork Mist.kit 12 (fun h => Real.log q7) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)))) }
            have q14 := Tropic.spot_intro Mist.kit q13 3 (Real.log q5) 23 rfl rfl
            have q15 := Tropic.spot_intro Mist.kit q13 2 (Real.log q8) 23 rfl rfl
            have q16 := Tropic.spot_intro Mist.kit q13 4 (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q8)) 23 rfl rfl
            have q17 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q8))
            have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
            have q19 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q8)) q10
            have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 5 q11 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 6 q10 23 rfl rfl) _ _ q16 q19
            have q21 := Tropic.spot_intro Mist.kit q13 1 (Real.log q6) 23 rfl rfl
            have q22 := Tropic.spot_intro Mist.kit q13 0 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q6)) 23 rfl rfl
            have q23 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q6)
            have q24 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q22 _ _ q21 _ _ q15 q23)
            have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
            have q26 := Tropic.spot_intro Mist.kit q13 10 (Real.log (Tropic.Step.one Mist.kit)) 23 rfl rfl
            have q27 := Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) (@loss_ultra _ (@instUltraComplexVFin qi1 qi2) 2)
            have q28 := Tropic.spot_intro Mist.kit q13 9 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q6)) 23 rfl rfl
            have q29 := Tropic.spot_intro Mist.kit q13 8 (Real.log q3) 23 rfl rfl
            have q30 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q6)
            have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q21 _ _ q29 q30) _ (Tropic.Lin.req _ _ _ _ q14 _ _ q26 q27)
            have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 7 q12 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 6 q10 23 rfl rfl) _ _ q29 (Tropic.Op.subRow Mist.kit (Real.log q3) q10)
            have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q32) _ q31
            have q34 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q33)
            have q40 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) true (@loss_ultra _ (@instUltraComplexVFin qi1 qi2) 2)
            have q42 := fun (q39 : ¬Tropic.Good Mist.kit true false q5) => have q41 := (@Iff.mp (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q40 (Tropic.Step.sign_cover _ _ q39) :);
              (Tropic.Step.pos_one _ q41 :)
            have q43 := Mist.Rule.bridge_nn q8 q7 false (Tropic.Op.maxY Mist.kit q6 q7) (@And.left _ _ (@Mist.Abs.basic _ _ q2 y))
            have q44 := Tropic.Step.prod_sign Mist.kit q5 q8 q9 (@Eq.refl ℝ q9) false false (Classical.byContradiction q42) q43
            have q46 := Tropic.spot_intro Mist.kit q13 12 (Real.log q7) 23 rfl rfl
            have q47 := Tropic.spot_intro Mist.kit q13 11 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q7)) 23 rfl rfl
            have q48 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q7)
            have q49 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q47 _ _ q46 _ _ q15 q48)
            have q50 := Tropic.Lin.rzPlus _ _ _ q49 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
            have q51 := Tropic.spot_intro Mist.kit q13 13 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) 23 rfl rfl
            have q52 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q3)
            have q53 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q51 _ _ q29 _ _ q46 q52)
            have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (Tropic.Lin.req _ _ _ _ q14 _ _ q26 q27)
            have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q32) _ q54
            have q56 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q50 _ q55)
            have q63 := fun (q61 : Tropic.Good Mist.kit false false q5) => have q62 := (@Iff.mp (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q40
              (Tropic.Step.of_zero Mist.kit q5 true q61) :); (Tropic.Step.pos_one _ q62 :)
            have q70 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
            have q97 := fun (q1 : ¬q3 ≤ q5 * max q6 q7) => have q38 := (fun (q36 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q9)) => have q37 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q9))
              (Tropic.Op.leSub Mist.kit q3 q9) q36 :); (q1 q37 :) :); have q78 := (fun (q45 : ¬DFunLike.coe q2 (x + y) ≤ DFunLike.coe q2 x) => have q57 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q3))
              (Tropic.Op.eqSub Mist.kit q7 q3) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ q2 x y (@instUltraComplexVFin qi1 qi2))) q45) :); have q58 := (Mist.Rule.bridge_np q7 q3 false (Tropic.Step.of_zero _ _ false q57)
              (Mist.Rule.bridge_pn q3 q9 false q38 q44) :); have q59 := (Mist.Rule.bridge_l q8 q7 false (Tropic.Op.maxY Mist.kit q6 q7) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ q56 (Tropic.Pack.spot (Nat.pow 23 11))
              (Tropic.Lin.ofGood _ _ true q12 false _ _ q47 q59) :); have q66 := (fun (q64 : Tropic.Good Mist.kit false false q8) => Mist.Rule.bridge_np q8 q7 false (Tropic.Op.maxY Mist.kit q6 q7) q58
              (Tropic.Step.of_zero Mist.kit q8 true q64) :); have q67 := (Tropic.Step.prod_nz Mist.kit q5 q8 q9 rfl q63 q66 :); have q68 := (Tropic.Step.of_zero Mist.kit q11 true (Mist.Rule.log_mul _ _ _ rfl q67) :);
              have q69 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro Mist.kit q13 5 q11 23 rfl rfl) q68 :); have q71 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) false
              (Mist.Rule.bridge_eq _ _ q57) :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q51 q71) (Tropic.Pack.spot (Nat.pow 23 10))
              (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q26 q70) :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q69 _ q72 :); have q76 := (fun (q74 : Tropic.Good Mist.kit true true q9) =>
              Tropic.Step.prod_nz Mist.kit q5 q8 q9 rfl q63 q66 (Tropic.Step.sign_zero _ _ q44 q74) :); (Tropic.Lin.finish Mist.kit q13 true q12 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro Mist.kit q13 7 q12 23 rfl rfl)
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot
              (Nat.pow 23 10))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q73) 0 (@Tropic.checked _ q13 _ 23 rfl rfl) (Mist.Rule.bridge_s q3 q9 false q38 q76) :) :); have q79 := (@Iff.mp _ (Tropic.Good Mist.kit true true
              (Tropic.Op.sub Mist.kit q3 q6)) (Tropic.Op.leSub Mist.kit q3 q6) (Classical.byContradiction q78) :); have q81 := (fun (q35 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q3 q9 false q38 q44
              (Mist.Rule.bridge_nn q3 q6 true q79 q35) :); have q82 := (Mist.Rule.bridge_l q8 q6 false (Tropic.Op.maxX Mist.kit q6 q7) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.spot (Nat.pow 23 0))
              (Tropic.Lin.ofGood _ _ true q12 false _ _ q22 q82) :); have q86 := (fun (q84 : Tropic.Good Mist.kit false false q8) => Mist.Rule.bridge_np q8 q6 false (Tropic.Op.maxX Mist.kit q6 q7) q81
              (Tropic.Step.of_zero Mist.kit q8 true q84) :); have q87 := (Tropic.Step.prod_nz Mist.kit q5 q8 q9 rfl q63 q86 :); have q88 := (Tropic.Step.of_zero Mist.kit q11 true (Mist.Rule.log_mul _ _ _ rfl q87) :);
              have q89 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro Mist.kit q13 5 q11 23 rfl rfl) q88 :); have q90 := (Mist.Rule.bridge_lr q3 q6 false q79 (Mist.Rule.bridge_pn q3 q9 false q38 q44) :);
              have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Lin.ofGood _ _ true q12 true _ _ q28 q90) (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q26 q70) :);
              have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q89 _ q91 :); have q95 := (fun (q93 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit q5 q8 q9 rfl q63 q86
              (Tropic.Step.sign_zero _ _ q44 q93) :); (Tropic.Lin.finish Mist.kit q13 true q12 true (Tropic.Pack.spot (Nat.pow 23 7)) (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.spot (Nat.pow 23 0)))
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.spot (Nat.pow 23 10)))))
                                                         (Tropic.Lin.plus _ _ _ _ _ q83 _ q92) 0 (@Tropic.checked _ q13 _ 23 rfl rfl) (Mist.Rule.bridge_s q3 q9 false q38 q95) :)
            exact Classical.byContradiction q97)

lemma v_sub (x y) : w.v (x-y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  simpa [sub_eq_add_neg] using w.v_add x (-y)

lemma v_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, w.v (f i) ≤ r) :
    w.v (∑ i ∈ s, f i) ≤ w.loss s.card * r := by
  cases w with
  | inf =>
    simp only [v_inf,map_sum,loss_inf] at *
    exact norm_sum_le_of_le s (n := fun _ ↦ r) h |>.trans (by simp)
  | fin e =>
    simp only [loss_fin,one_mul]
    rcases s.eq_empty_or_nonempty with rfl|sn
    · simpa
    exact (Mist.Ultra.na.apply_sum_le_sup sn).trans (Finset.sup'_le _ _ h)

end OAI.NumberTheory.RankCircuits.EC.World
