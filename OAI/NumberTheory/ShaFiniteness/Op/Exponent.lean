-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Op.Script
public import OAI.NumberTheory.ShaFiniteness.Op.Cost
public import OAI.NumberTheory.RankCircuits.NSA.Saturation

/-! # Additive exponents -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits NSA Growth

variable {n : ℕˢ}

private def fact (k : ℕˢ) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => Nat.cast (Nat.factorial (delta% ρ.2))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) (fixed ℝ) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Nat.factorial ρ.2)) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                         (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
                                       exact Transfer.doneClose _ _ q8))

private theorem factorial_small (hn : 1 ≺ (n : ℝˢ)) :
    ∃ k : ℕˢ, (fact k) ≺ (n : ℝˢ) ∧ ∀ m, std m ≤ k := by
  obtain ⟨k,hk,hm⟩ := overspill (p := fun k => (fact k)^2 ≤ n)
    (by exact fun I => @plot_fun.{1, 0, 1, 0} I (fun i => Obj.El.{0} (fixed.{0} Nat)) (fun i x => Prop) (internalSpace.{1} Dyn.{0}) (internalSpace.{0} (fixed.{0} Prop)) (fun i => instLawElInternalSpaceDyn.{0} (fixed.{0} Nat)) (fun i x =>
          instLawPropInternalSpaceFixed) (fun i k => @LE.le.{0} (Hy.{0} Real) (@instLEHy.{0} Real Real.instLE) (@HPow.hPow.{0, 0, 0} (Obj.El.{0} (fixed.{0} Real)) Nat (Hy.{0} Real) (@instHPow.{0, 0} (Obj.El.{0} (fixed.{0} Real)) Nat
          (@NPow.toPow.{0} (Obj.El.{0} (fixed.{0} Real)) (@instNPowHy.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))) (fact k) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@hnatCast.{0} Real Real.instNatCast n))
          fun J r x a => @Transfer.Prog.plot_readProp.{0} J (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) fun ρ => Real) (fun ρ => @LE.le.{0} Real Real.instLE ρ.1.2 ρ.2) (fun i =>
          Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fixed.{0} Real) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty
          (@HPow.hPow.{0, 0, 0} (Obj.El.{0} (fixed.{0} Real)) Nat (Hy.{0} Real) (@instHPow.{0, 0} (Obj.El.{0} (fixed.{0} Real)) Nat (@NPow.toPow.{0} (Obj.El.{0} (fixed.{0} Real)) (@instNPowHy.{0} Real
          (@Monoid.toNPow.{0} Real Real.instMonoid)))) (fact (x i)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@hnatCast.{0} Real Real.instNatCast n)) (@Transfer.Prog.plot_push.{0, 0} J
      (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty
      (@HPow.hPow.{0, 0, 0} (Obj.El.{0} (fixed.{0} Real)) Nat (Hy.{0} Real) (@instHPow.{0, 0} (Obj.El.{0} (fixed.{0} Real)) Nat (@NPow.toPow.{0} (Obj.El.{0} (fixed.{0} Real)) (@instNPowHy.{0} Real
      (@Monoid.toNPow.{0} Real Real.instMonoid)))) (fact (x i)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (fun i => @hnatCast.{0} Real Real.instNatCast n) (@Transfer.Prog.plot_push.{0, 0} J PUnit.{1} (fun ρ => Real)
      (fun i => fixed.{0} Real) (fun i => Transfer.Prog.empty) (fun i => @HPow.hPow.{0, 0, 0} (Obj.El.{0} (fixed.{0} Real)) Nat (Hy.{0} Real) (@instHPow.{0, 0} (Obj.El.{0} (fixed.{0} Real)) Nat (@NPow.toPow.{0} (Obj.El.{0} (fixed.{0} Real))
      (@instNPowHy.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))) (fact (x i)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@legal_auto.{1, 1} (Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0})
      (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit))) (instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J) (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real)
      (fun ρ => @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ρ.2 (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun i =>
      Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (fact (x i))) (fun i => fixed.{0} Real) (fun i => @instNPowHy._proof_1.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid) (@OfNat.ofNat.{0} Nat
      (nat_lit 2) (instOfNatNat (nat_lit 2))) (fact (x i))) (@Transfer.Prog.plot_push.{0, 0} J PUnit.{1} (fun ρ => Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.empty) (fun i => fact (x i))
      (@legal_auto.{1, 1} (Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit))) (instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J)
      (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat) (fun ρ => Real) (fun ρ => @Nat.cast.{0} Real Real.instNatCast (Nat.factorial ρ.2)) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat)
      (fixed.{0} Nat) Transfer.Prog.empty (x i)) (fun i => fixed.{0} Real) (fun i => (fun k => Transfer.doneClose (Transfer.charge.{0} ShelfModel.Stage.first (fixed.{0} Nat) k) (Transfer.Prog.Fits.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ =>
      Nat) (fun ρ => Real) (fun ρ => @Nat.cast.{0} Real Real.instNatCast (Nat.factorial ρ.2)) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat) (fixed.{0} Nat) Transfer.Prog.empty k) (fixed.{0} Real)) fun j =>
      @Transfer.dischargeFixed.{0} j ShelfModel.Stage.first (Transfer.Prog.Fits.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat) (fun ρ => Real) (fun ρ => @Nat.cast.{0} Real Real.instNatCast (Nat.factorial ρ.2))
      (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat) (fixed.{0} Nat) Transfer.Prog.empty k) (fixed.{0} Real)) (fixed.{0} Nat) k Nat (@Transfer.tr_std.{1} j Type Nat) fun y h => Transfer.doneBase j
      (Transfer.Prog.Fits.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat) (fun ρ => Real) (fun ρ => @Nat.cast.{0} Real Real.instNatCast (Nat.factorial ρ.2)) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat)
      (fixed.{0} Nat) Transfer.Prog.empty k) (fixed.{0} Real)) (@Transfer.Prog.fits.{0, 0} j (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat) (fun ρ => Real) (fun ρ => @Nat.cast.{0} Real Real.instNatCast (Nat.factorial ρ.2))
      (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat) (fixed.{0} Nat) Transfer.Prog.empty k) (fixed.{0} Real) (fun i => @Sigma.mk.{0, 0} PUnit.{1} (fun ρ => Nat) PUnit.unit.{1} (y i))
      (@Transfer.Prog.models_push.{0, 0} j PUnit.{1} (fun ρ => Nat) (fixed.{0} Nat) Transfer.Prog.empty k (fun i => PUnit.unit.{1}) y (@Transfer.Prog.models_empty j) h) (@Transfer.tr_std.{1} j Type Real))) (x i))
      (@Transfer.Prog.plot_push.{0, 0} J PUnit.{1} (fun ρ => Nat) (fun i => fixed.{0} Nat) (fun i => Transfer.Prog.empty) x (@legal_auto.{1, 1} (Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0})
      (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit))) (instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J) ‹@Plot.{1, 1} J (fun i => Obj.El.{0} (fixed.{0} Nat)) (internalSpace.{1} Dyn.{0}) (fun i =>
      instLawElInternalSpaceDyn.{0} (fixed.{0} Nat)) x›))))) (@legal_auto.{1, 1} (Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (instAllLegalEl.{0} (fixed.{0} Real))
      (@hnatCast.{0} Real Real.instNatCast n) J))) (by
      intro m
      have e : fact (std m) = std (m.factorial : ℝ) := by (suffices q0 : Eq (α := ℝ) (Nat.cast (Nat.factorial m)) (Nat.cast (Nat.factorial m)) from (by
                                                              set_option backward.isDefEq.respectTransparency false in
                                                              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (std m) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                (fixed ℕ) _ (std m) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Nat.factorial ρ.2)) _ (fixed ℝ) _ q4
                                                                (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
                                                              have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                              have q10 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std m) _ (fun i => m) q9 (@Transfer.tr_std ShelfModel.Stage.first ℕ m)
                                                              have q11 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q10
                                                              have q12 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast (Nat.factorial m))
                                                              exact Transfer.finish _ _ (Transfer.tr_eq _ _ (fact (std m)) _ _ _ q11 q12) (fun (q13 : ShelfModel.Sample) => q0))); rfl
      rw [e]
      have := Op.cast_pos hn
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Hy ℝ) := std (Nat.cast (Nat.factorial m)) ^ 2
       let q3 : (Hy ℝ) := hnatCast n
       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
       let q7 := Tropic.Step.one q6
       have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
       let q10 := Tropic.Op.sub q6 q2 q3
       let q11 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => std (Nat.cast (Nat.factorial m))) (Tropic.fork q6 3 (fun h => q2) fun h => q10)) }
       have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q11 0 q7 13 rfl rfl)
       let q13 := Tropic.Step.two q6
       have q14 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q12)
       have q15 := Tropic.spot_intro q6 q11 2 (std (Nat.cast (Nat.factorial m))) 13 rfl rfl
       have q18 := Tropic.Lin.radd q6 q11 q10 (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q6 q11 4 q10 13 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q6 q11 1 q3 13 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 13 3))
         (Tropic.spot_intro q6 q11 3 q2 13 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
       have q19 := Tropic.Lin.rzNeg q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) q18
       have q31 := fun (q29 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) this (Tropic.Step.of_zero q6 q3 true q29)
       have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q40 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q3 q7) (Iff.refl (¬Grow 2 q3 1)) hn
       have q41 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl
       have q43 := fun (q1 : ¬q2 ≤ q3) => have q23 := (fun (q21 : ¬Tropic.Good q6 true false q10) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q3) (@Tropic.Step.sign_cover q6 q10 q21)) :); have q24 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _
         (Tropic.spot_intro q6 q11 4 q10 13 rfl rfl) (Classical.byContradiction q23) :); have q28 := (fun (q17 : ¬Tropic.Cmp q6 q13 q3 q2) => have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _
         (Tropic.spot_intro q6 q11 3 q2 13 rfl rfl) q17 :); have q25 := (Tropic.Lin.plus q6 q11 true q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q20 (Tropic.Pack.spot (Nat.pow 13 4)) q24 :);
         have q26 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q19) _ q25 :); (Tropic.Lin.finish q6 q11 true q3 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q6 q11 1 q3 13 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 13 3))) (Tropic.Pack.spot (Nat.pow 13 4)))) q26 0 (@Tropic.checked q6 q11 _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q3) this) :) :); have q33 := (fun (q16 : Tropic.Good q6 false false (std (Nat.cast
         (Nat.factorial m)))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q31 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 _ q2 1 rfl) q16) :); have q34 := (Tropic.Mag.ofPow _ _ _ _ q15 _ _
         (Tropic.spot_intro q6 q11 3 q2 13 rfl rfl) _ (@Eq.refl (Hy ℝ) q2) q33 :); have q35 := (Tropic.Mag.plus _ _ _ _ q14 _ (Tropic.Mag.ofUnit _ _ q13 _ q34) :); have q36 := (Tropic.Mag.weak _ _ _ q13 _ _ q15 _ _
         (Tropic.spot_intro q6 q11 0 q7 13 rfl rfl) (@And.left _ _ (@trop_std _)) q33 (Tropic.Mag.rootMark q6 q13) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 1 q3 13 rfl rfl) _ _
         (Tropic.spot_intro q6 q11 3 q2 13 rfl rfl) (Classical.byContradiction q28) q31 (Tropic.Mag.rootMark q6 q13) :); have q38 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q36 2) _ q37 :);
         have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q3 13 rfl rfl) q40 q9 _ (Tropic.Mag.plus _ _ _ _ q35 _ q38) q41 :); (Tropic.Mag.finish _ _ q42 :)
       exact Classical.byContradiction q43))
  exact ⟨k, by (set_option backward.isDefEq.respectTransparency false in
                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                let q3 : (Hy ℝ) := hnatCast n
                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                let q7 := Tropic.Step.one q6
                have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                let q11 := Tropic.Step.two q6
                have q13 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q3 q7) (Iff.refl (¬Grow 2 q3 1)) hn
                let q14 := fact k ^ 2
                let q15 := Tropic.Op.sub q6 q14 q3
                let q16 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => fact k) (Tropic.fork q6 3 (fun h => q14) fun h => q15)) }
                have q22 := @Iff.mp _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 q14 q3) hk
                have q23 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q16 4 q15 13 rfl rfl) q22
                have q36 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 13 0)) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                  (Tropic.Pack.spot (Nat.pow 13 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
                have q38 := fun (q1 : ¬Much 2 (fact k) q3) => have q12 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 (fact k)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q17 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q6 q16 1 q3 13 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 (fact k) 13 rfl rfl) (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rootMark q6 q11) :);
                  have q18 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 13 rfl rfl))) _ (Tropic.Mag.times _ _ _ _ q17 2) :); have q19 := (Tropic.Mag.ofUnit _ _ q11 _
                  (@Tropic.Mag.negUnit q6 q16 _ (@Tropic.Mag.ofPow q6 q16 _ _ (Tropic.spot_intro q6 q16 2 (fact k) 13 rfl rfl) q14 _ (@Tropic.spot_intro q6 q16 3 q14 13 rfl rfl) 2 rfl (@Tropic.Step.cmp_link q6 q11 q3 _
                  (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q13)))) :); have q28 := (fun (q26 : Tropic.Good q6 true true q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q13)
                  (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q14 1 rfl) (@Tropic.Step.sign_zero q6 q14 (@Tropic.Step.pow_even q6 _ q14 1 rfl) q26)) :); have q30 := (fun (q20 : ¬Tropic.Cmp q6 q11 q14 q3) =>
                  have q21 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q16 1 q3 13 rfl rfl) q20 :); have q24 := (Tropic.Lin.plus q6 q16 true q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q21 (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 13 4))) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ q14 _ (@Tropic.Lin.radd q6 q16 q15 _ (@Tropic.spot_intro q6 q16 4 q15 13 rfl rfl) q3 _
                  (Tropic.spot_intro q6 q16 1 q3 13 rfl rfl) q14 _ (Tropic.spot_intro q6 q16 3 q14 13 rfl rfl) (@Tropic.Op.subRow q6 q14 q3))) _ q24 :); (Tropic.Lin.finish q6 q16 true q14 true (Tropic.Pack.spot (Nat.pow 13 3))
                  (Tropic.spot_intro q6 q16 3 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))
                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q25 0 (@Tropic.checked q6 q16 _ 13 rfl rfl) q28 :) :); have q33 := (fun
                  (q31 : Tropic.Good q6 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q13) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q14 1 rfl) q31) :);
                  have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 3 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q3 13 rfl rfl) (Classical.byContradiction q30) q33 (Tropic.Mag.rootMark q6 q11) :);
                  have q35 := (Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q19 _ q34) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q7 13 rfl rfl) _ _
                  (Tropic.spot_intro q6 q16 1 q3 13 rfl rfl) q13 q9 _ q35 q36 :); (Tropic.Mag.finish _ _ q37 :)
                exact Classical.byContradiction q38), hm⟩

set_option maxHeartbeats 4000000 in
private theorem approx_exp (hn : 1 ≺ (n : ℝˢ)) (a : ℝ) :
    ∃ y : ℝˢ, HasSt (y / n) a ∧ ∀ q : ℚ, ∃ z : ℤˢ, (z : ℝˢ) = q • y := by
  obtain ⟨k,hk,hm⟩ := factorial_small hn
  have hf : 0 < fact k := by (suffices q0 : ∀ (x7 : ℕ), @LT.lt ℝ _ 0 (Nat.cast (Nat.factorial x7)) from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5 k q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q6
                                   (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Nat.factorial ρ.2)) _ (fixed ℝ) _ q8 (@Transfer.tr_std q5 Type ℝ) :);
                                   (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type ℕ) q10 :)
                                 have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q19 := (fun
                                   (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                   have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (fact k) _ (fun i => Nat.cast (Nat.factorial
                                   (q2 i))) q4 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q2 q17)) :);
                                   (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                 exact Transfer.doneClose _ _ q21); clear k hk hm; intro k); exact_mod_cast Nat.factorial_pos _
  obtain ⟨z,hz⟩ : ∃ z : ℤˢ, |(z : ℝˢ)*fact k - std a*n| ≤ fact k := by
    (suffices q0 : ∀ (x8 : ℕ), (@LT.lt ℝ _ 0 (Nat.cast (Nat.factorial x8))) → ∀ {x10 : ℕ}, @Exists ℤ (fun (z : ℤ) => @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Int.cast z * Nat.cast
       (Nat.factorial x8) - a * Nat.cast x10)) (Nat.cast (Nat.factorial x8))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6 k q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q7 (@Transfer.Prog.models_empty q6) q8 :);
          have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Nat.factorial ρ.2)) _ q4 _ q9 (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q10 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℕ) q11 :)
        let q16 := fact k
        let q31 := std a * hnatCast n
        have q46 := @instMulHy._proof_1 ℝ Real.instMul (std a) (hnatCast n)
        have q69 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q67 := (fun (q2 : ShelfModel.Sample → ℕ)
          (q3 : Rep q1 k q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q16 _ (fun i => Nat.cast (Nat.factorial (q2 i))) q5 q15 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q17 :); have q66 := (fun (q19 : Reidx q1)
          (q20 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (Nat.factorial (q2 (q19.run i))))) => have q64 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q19.stage n q21) => have q59 := (fun (q23 : Obj.El (fixed ℤ))
          (q24 : Reidx q19.stage) (q25 : ShelfModel.Sample → ℤ) (q26 : Rep q24.stage q23 q25) => let q30 := (hintCast q23 * q16 :); let q32 := (q30 - q31 :); have q37 := (fun (q27 : ShelfModel.Stage) => have q35 := (fun
          (q28 : ShelfModel.Sample → ℝ) (q29 : Rep q27 q32 q28) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q32 _ q28 (@Transfer.Prog.models_empty q27) q29 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
          |ρ.2|) _ q4 _ q33 (@Transfer.tr_std q27 Type ℝ) :); (Transfer.doneBase q27 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 Type ℝ) q35 :) :); have q38 := (@instMulHy._proof_1 ℝ Real.instMul
          (hintCast q23) q16 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q23 _ q25 (@Transfer.Prog.models_empty q24.stage) q26 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hintCast._proof_1 ℝ Real.instIntCast q23) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hintCast q23) _ (fun i => Int.cast (q25 i)) (@Transfer.Prog.models_empty q24.stage) q40 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q19.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q3 q19) q24) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q13) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q16 _ (fun i => Nat.cast (Nat.factorial (q2 (q19.run (q24.run i))))) q41 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ q30 _ (fun i => Int.cast (q25 i) * Nat.cast (Nat.factorial (q2 (q19.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q44) :); have q47 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ (std a) _ (fun i => a) (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage ℝ a) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q21 (q24.run i))
          (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q22 q24) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
          (hnatCast n) _ (fun i => Nat.cast (q21 (q24.run i))) q47 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q31 _ (fun i => a * Nat.cast (q21 (q24.run i))) q45 (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q50) :);
          have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q30 q31) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q32 _ (fun i => Int.cast (q25 i) * Nat.cast (Nat.factorial (q2
          (q19.run (q24.run i)))) - a * Nat.cast (q21 (q24.run i))) (@Transfer.Prog.models_empty q24.stage) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q53 :); have q55 := (Transfer.rep_rewrite _ _ _
          (@internal_abs ℝ _ _ _) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q32|) _ (fun i => |Int.cast (q25 i) * Nat.cast (Nat.factorial (q2 (q19.run (q24.run i)))) - a * Nat.cast (q21 (q24.run i))|)
          (@Transfer.Prog.models_empty q24.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q16 _ (fun i => Nat.cast (Nat.factorial (q2 (q19.run (q24.run i))))) q56 q43 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q57 :) :); have q60 := (@Transfer.tr_ex q19.stage (fixed ℤ) (fun i => ℤ) (fun z => |hintCast z * q16 - q31| ≤ q16) (fun i z => |Int.cast z * Nat.cast (Nat.factorial (q2 (q19.run i))) - a * Nat.cast
          (q21 i)| ≤ Nat.cast (Nat.factorial (q2 (q19.run i)))) (@Transfer.tr_std q19.stage Type ℤ) q59 :); have q62 := (fun (q61 : ShelfModel.Sample) => @q0 _ (q20 q61) (q21 q61) :); (Transfer.doneBase q19.stage _
          (Transfer.finish _ _ q60 q62) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage Type ℕ) q64 :) :); (Transfer.dischargeProof _ _ _ hf _ q18 q66 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :)
        exact Transfer.doneClose _ _ q69); clear n approx_exp hn k hk hm hf; intro k hf n)
    generalize a * (n : ℝ) = x, (k.factorial : ℝ) = y at *
    refine ⟨⌊x/y⌋, ?_⟩
    have := (le_div_iff₀ hf).mp (Int.floor_le (x/y))
    have := (div_lt_iff₀ hf).mp (Int.lt_floor_add_one (x/y))
    rw [abs_le]; constructor <;> linarith
  refine ⟨_, (HasSt.of_std a).of_approx (y := z * fact k / n) ?_, ?_⟩
  · have e : std a = std a*n/(n : ℝˢ) := by rw [mul_div_cancel_right₀ _ (Op.cast_pos hn).ne']
    rw [e, AlmostEq, ←sub_div]; (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q3 := fact k
                                 let q4 := hintCast z * q3 - std a * hnatCast n
                                 let q5 := q4 / hnatCast n
                                 have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                 let q9 := Tropic.Step.two q8
                                 have q12 := fun (q10 : Tropic.Good q8 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q3) hf (Tropic.Step.of_zero q8 q3 true q10)
                                 have q13 := @Iff.mp _ (¬Tropic.Cmp q8 q9 (hnatCast n) q3) (@Iff.refl _) hk
                                 let q14 := |hintCast z * q3 - std a * hnatCast n|
                                 let q15 := Tropic.Op.sub q8 q14 q3
                                 let q16 := Tropic.Step.one q8
                                 let q17 := Tropic.Op.sub q8 q14 (Tropic.Op.neg q8 q4)
                                 let q18 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q3) (Tropic.fork q8 1 (fun h => q4) fun h => q15)) (Tropic.fork q8 3 (fun h => hnatCast n)
                                                                    (Tropic.fork q8 4 (fun h => q16) fun h => Tropic.Op.inv q8 (hnatCast n)))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h =>
                                   Tropic.Op.neg q8 q4) fun h => Tropic.Step.zero q8)) (Tropic.fork q8 9 (fun h => q17) (Tropic.fork q8 10 (fun h => q14) fun h => Tropic.Op.sub q8 q14 q4))) }
                                 have q19 := Tropic.spot_intro q8 q18 3 (hnatCast n) 23 rfl rfl
                                 have q20 := Tropic.spot_intro q8 q18 5 (Tropic.Op.inv q8 (hnatCast n)) 23 rfl rfl
                                 have q21 := Tropic.Mag.ofInv _ _ _ _ q19 _ _ q20 (@Eq.refl (Hy ℝ) (Tropic.Op.inv q8 (hnatCast n))) (Tropic.Step.cmp_z _ _ _ _ q13)
                                 have q22 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q21)
                                 have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q9 _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 4 _ 23 rfl rfl))) _ q22
                                 have q28 := fun (q26 : Tropic.Good q8 false false q16) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q26)
                                 have q38 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))))) 23 rfl rfl
                                 have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q18 q17 _ (@Tropic.spot_intro q8 q18 9 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 7 _ 23 rfl rfl) q14 _
                                   (@Tropic.spot_intro q8 q18 10 q14 23 rfl rfl) (@Tropic.Op.subRow q8 q14 _)) _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q15 _ (Tropic.spot_intro q8 q18 2 q15 23 rfl rfl) q3 _
                                   (Tropic.spot_intro q8 q18 0 q3 23 rfl rfl) q14 _ (@Tropic.spot_intro q8 q18 10 q14 23 rfl rfl) (@Tropic.Op.subRow q8 q14 q3)))
                                 have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 7 _ 23 rfl rfl) q4 _ (Tropic.spot_intro q8 q18 1 q4 23 rfl rfl) _ _
                                   (@Tropic.spot_intro q8 q18 8 _ 23 rfl rfl) (@Tropic.Op.negRow q8 q4))) _ q42
                                 have q44 := Tropic.spot_intro q8 q18 8 (Tropic.Step.zero q8) 23 rfl rfl
                                 have q45 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q43) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofGood _ _ false q4 true _ _ q44 rfl)
                                 have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 7 _ 23 rfl rfl) q4 _ (Tropic.spot_intro q8 q18 1 q4 23 rfl rfl) _ _ q44 (@Tropic.Op.negRow q8 q4)) _
                                   (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 11 _ 23 rfl rfl) q4 _ (Tropic.spot_intro q8 q18 1 q4 23 rfl rfl) q14 _ (@Tropic.spot_intro q8 q18 10 q14 23 rfl rfl)
                                   (@Tropic.Op.subRow q8 q14 q4)))
                                 have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q17 _ (Tropic.spot_intro q8 q18 9 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 7 _ 23 rfl rfl) q14 _
                                   (@Tropic.spot_intro q8 q18 10 q14 23 rfl rfl) (@Tropic.Op.subRow q8 q14 _))) _ (@Tropic.Lin.rzTimes q8 q18 _ (@Tropic.Lin.radd q8 q18 q15 _ (Tropic.spot_intro q8 q18 2 q15 23 rfl rfl) q3 _
                                   (Tropic.spot_intro q8 q18 0 q3 23 rfl rfl) q14 _ (@Tropic.spot_intro q8 q18 10 q14 23 rfl rfl) (@Tropic.Op.subRow q8 q14 q3)) 2)
                                 have q52 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q50 _ q51)
                                 have q53 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q8))
                                 have q54 := Tropic.Lin.plus _ _ _ _ _ q52 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q44 q53)
                                 have q57 := @Iff.mp _ (Tropic.Good q8 true true q15) (Tropic.Op.leSub q8 q14 q3) hz
                                 have q58 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q8 q18 2 q15 23 rfl rfl) q57
                                 have q59 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q58 2
                                 have q60 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q8 q18 11 _ 23 rfl rfl) (@Tropic.Op.maxX q8 q4 _)
                                 have q61 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q60 _ q59
                                 have q81 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q8 q18 9 q17 23 rfl rfl) (@Tropic.Op.maxY q8 q4 _)
                                 have q82 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q8 q18 11 _ 23 rfl rfl) (@Tropic.Op.maxX q8 q4 _)
                                 have q83 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q82 (Tropic.Pack.spot (Nat.pow 23 9)) q81
                                 have q84 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q18 _ q15 _ (Tropic.Lin.rzPlus _ _ _ q50 _ q51)) (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q44 q53)
                                 have q93 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 23 2)))))) 23 rfl rfl
                                 have q95 := fun (q1 : ¬Much 2 q5 1) => have q25 := (fun (q24 : ¬Tropic.Cmp q8 q9 q16 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q29 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q25) q28 :); have q30 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q18 1 q4 23 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro q8 q18 6 q5 23 rfl rfl) (Tropic.Op.divRow q8 q4
                                   (hnatCast n)) q29 :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 4 q16 23 rfl rfl) _ _ (Tropic.spot_intro q8 q18 6 q5 23 rfl rfl) (Classical.byContradiction q25) q28
                                   (Tropic.Mag.rootMark q8 q9) :); have q35 := (fun (q32 : Tropic.Good q8 false false q4) => have q33 := (Tropic.Step.prod_left q8 q4 (Tropic.Op.inv q8 (hnatCast n)) q5 (Tropic.Op.divRow q8 q4
                                   (hnatCast n)) q32 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q28 q33 :) :); have q40 := (fun (q6 : Tropic.Cmp q8 q9 q4 q3) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q8 q18 1 q4 23 rfl rfl) _ _ (Tropic.spot_intro q8 q18 0 q3 23 rfl rfl) q6 q35 (Tropic.Mag.rootMark q8 q9) :); have q37 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q30) _
                                   (Tropic.Mag.plus _ _ _ _ q31 _ q36) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q3 23 rfl rfl) _ _ q19 q13 q12 _ (Tropic.Mag.plus _ _ _ _ q23 _ q37) q38 :);
                                   (Tropic.Mag.finish _ _ q39 :) :); have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q18 0 q3 23 rfl rfl) q40 :); have q70 := (fun (q47 : Tropic.Cmp q8 q9 q4 q17) =>
                                   have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 1 q4 23 rfl rfl) _ _ (Tropic.spot_intro q8 q18 9 q17 23 rfl rfl) q47 q35 (Tropic.Mag.rootMark q8 q9) :); have q65 := (fun
                                   (q63 : Tropic.Good q8 true true q17) => have q64 := (Tropic.Step.sign_zero _ q17 (@Tropic.Op.maxY q8 q4 _) q63 :); (Tropic.Step.cmp_link _ _ _ _ q47 q35 q64 :) :); have q67 := (fun
                                   (q49 : ¬Tropic.Cmp q8 q9 q17 q3) => have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 0 q3 23 rfl rfl) q49 :); have q56 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 23 0))) q55 2 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q54 _ (Tropic.Lin.plus _ _ _ _ _ q56 _ q61) :); (Tropic.Lin.finish q8 q18 true q17 true (Tropic.Pack.spot (Nat.pow 23 9))
                                   (Tropic.spot_intro q8 q18 9 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
                                   (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 23 10)))) 2))) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 2) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 23 11)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 2)))) q62 0 (@Tropic.checked q8 q18 _ 23 rfl rfl) q65 :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q8 q18 9 q17 23 rfl rfl) _ _ (Tropic.spot_intro q8 q18 0 q3 23 rfl rfl) (Classical.byContradiction q67) (Tropic.Step.cmp_link _ _ _ _ q47 q35) (Tropic.Mag.rootMark q8 q9) :);
                                   have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q3 23 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q4 23 rfl rfl) q40 q12 _ (Tropic.Mag.plus _ _ _ _ q48 _ q68)
                                   (@Tropic.checked q8 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q18 9 q17 23 rfl rfl) q70 :); have q76 := (fun
                                   (q41 : ¬Tropic.Cmp q8 q9 q4 q15) => have q72 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q18 2 q15 23 rfl rfl) q41 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 23 9))) q71 (Tropic.Pack.spot (Nat.pow 23 2)) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q46 _ q73 :); (Tropic.Lin.finish q8 q18 false q4 true
                                   (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q8 q18 1 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
                                   (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot
                                   (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q74) 0 (@Tropic.checked q8 q18 _ 23 rfl rfl) q35 :) :);
                                   have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 1 q4 23 rfl rfl) _ _ (Tropic.spot_intro q8 q18 2 q15 23 rfl rfl) (Classical.byContradiction q76) q35 (Tropic.Mag.rootMark q8 q9) :);
                                   have q88 := (fun (q86 : Tropic.Good q8 true false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) q35 (Tropic.Step.sign_zero _ _ q86 q57) :); have q90 := (fun
                                   (q78 : ¬Tropic.Cmp q8 q9 q15 q3) => have q79 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 0 q3 23 rfl rfl) q78 :); have q80 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 23 0))) q79 2 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ q84 _ (Tropic.Lin.plus _ _ _ _ _ q80 _ q83) :); (Tropic.Lin.finish q8 q18 true q15 false (Tropic.Pack.spot
                                   (Nat.pow 23 2)) (Tropic.spot_intro q8 q18 2 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                                   (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot
                                   (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
                                   (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) 2))) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 2) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 9))))) q85 1 (@Tropic.checked q8 q18 _ 23 rfl rfl) q88 :) :); have q91 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q76) q35 :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 2 q15 23 rfl rfl) _ _ (Tropic.spot_intro q8 q18 0 q3 23 rfl rfl)
                                   (Classical.byContradiction q90) q91 (Tropic.Mag.rootMark q8 q9) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q3 23 rfl rfl) _ _
                                   (Tropic.spot_intro q8 q18 1 q4 23 rfl rfl) q40 q12 _ (Tropic.Mag.plus _ _ _ _ q77 _ q92) q93 :); (Tropic.Mag.finish _ _ q94 :)
                                 exact Classical.byContradiction q95)
  intro q
  have he := hm q.den
  simp only [Rat.smul_def]
  (suffices qqq0 : ∀ (x12 : ℕ), (q.den ≤ x12) → ∀ (x14 : ℤ), @Exists ℤ (fun (x15 : ℤ) => @Eq ℝ (Int.cast x15) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Real.instDivisionRing.toMonoidWithZero.toMulOneClass.toMul)
     (@Rat.cast ℝ Real.instDivisionRing.toRatCast q) (Int.cast x14 * Nat.cast (Nat.factorial x12)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq17 := @instMulHy._proof_1 ℝ Real.instDivisionRing.toMonoidWithZero.toMulOneClass.toMul (Rat.cast q) (hintCast z * fact k)
      have qq19 := @instMulHy._proof_1 ℝ Real.instMul (hintCast z) (fact k)
      have qq30 := fun (qq23 : ShelfModel.Stage) => have qq28 := (fun (qq24 : ShelfModel.Sample → ℕ) (qq25 : Rep qq23 k qq24) => have qq26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ qq24
        (@Transfer.Prog.models_empty qq23) qq25 :); have qq27 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Nat.factorial ρ.2)) _ (fixed ℝ) _ qq26 (@Transfer.tr_std qq23 Type ℝ) :); (Transfer.doneBase qq23 _ qq27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq23 Type ℕ) qq28 :)
      have qq46 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std q.den) _ (fun i => q.den) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℕ q.den) :); have qq44 := (fun
        (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 k qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ qq2 qq4 qq3 :); have qq6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq5 :);
        have qq43 := (fun (qq7 : Reidx qq1) (qq8 : ∀ (i : ShelfModel.Sample), q.den ≤ qq2 (qq7.run i)) => have qq41 := (fun (qq9 : ShelfModel.Sample → ℤ) (qq10 : Rep qq7.stage z qq9) => have qq36 := (fun (qq11 : Obj.El (fixed ℤ))
        (qq12 : Reidx qq7.stage) (qq13 : ShelfModel.Sample → ℤ) (qq14 : Rep qq12.stage qq11 qq13) => have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qq11 _ qq13 (@Transfer.Prog.models_empty qq12.stage) qq14 :);
        have qq16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast qq11) _ qq15 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Rat.cast q) _ (fun i => Rat.cast q)
        (@Transfer.Prog.models_empty qq12.stage) (@Transfer.tr_std qq12.stage ℝ (Rat.cast q)) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ z _ (fun i => qq9 (qq12.run i)) (@Transfer.Prog.models_empty qq12.stage)
        (Rep.reidx qq10 qq12) :); have qq21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast z) _ qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast z) _ (fun i => Int.cast (qq9
        (qq12.run i))) (@Transfer.Prog.models_empty qq12.stage) qq21 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => qq2 (qq7.run (qq12.run i))) (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx
        (Rep.reidx qq3 qq7) qq12) :); have qq32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq30) _ qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (fact k) _ (fun i => Nat.cast (Nat.factorial
        (qq2 (qq7.run (qq12.run i))))) qq22 qq32 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast z * fact k) _ (fun i => Int.cast (qq9 (qq12.run i)) * Nat.cast (Nat.factorial (qq2 (qq7.run
        (qq12.run i))))) qq18 (Transfer.Prog.rep_read _ _ _ _ _ qq19 _ qq33) :); (Transfer.tr_eq _ _ (hintCast qq11) _ _ _ qq16 (Transfer.Prog.rep_read _ _ _ _ _ qq17 _ qq34) :) :); have qq37 := (@Transfer.tr_ex qq7.stage (fixed ℤ)
        (fun i => ℤ) (fun z_1 => hintCast z_1 = Rat.cast q * (hintCast z * fact k)) (fun (i : ShelfModel.Sample) (z : ℤ) => Int.cast z = Rat.cast q * HMul.hMul (α := ℝ) (Int.cast (qq9 i)) (Nat.cast (Nat.factorial (qq2 (qq7.run i)))))
        (@Transfer.tr_std qq7.stage Type ℤ) qq36 :); have qq39 := (fun (qq38 : ShelfModel.Sample) => qqq0 _ (qq8 qq38) (qq9 qq38) :); (Transfer.doneBase qq7.stage _ (Transfer.finish _ _ qq37 qq39) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std qq7.stage Type ℤ) qq41 :) :); (Transfer.dischargeProof _ _ _ he _ qq6 qq43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq44 :)
      exact Transfer.doneClose _ _ qq46); clear k hk hm hf z hz he; intro k he z)
  obtain ⟨d, hd⟩ := Nat.dvd_factorial q.den_pos he
  refine ⟨z * d * q.num, ?_⟩
  rw [Rat.cast_def, hd]
  push_cast
  field_simp

private theorem approx_linear (hn : 1 ≺ (n : ℝˢ)) :
    ∃ f : ℝ →ₗ[ℚ] ℝˢ, ∀ d : ℝ, HasSt (f d / n) d ∧
      ∀ q : ℚ, ∃ z : ℤˢ, (z : ℝˢ) = q • f d := by
  let b := Module.Free.chooseBasis ℚ ℝ
  choose y hy he using fun i => approx_exp hn (b i)
  let f := b.constr ℚ y
  refine ⟨f, fun d => ?_⟩
  have h : d ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
  induction h using Submodule.span_induction with
  | mem d h =>
    obtain ⟨i,rfl⟩ := h
    rw [show f (b i) = y i from b.constr_basis ..]
    exact ⟨hy i, he i⟩
  | zero =>
    rw [map_zero, zero_div]
    exact ⟨HasSt.zero, fun q => ⟨0, by rw [smul_zero]; (suffices qqq0 : @Eq Real (@Int.cast Real Real.instIntCast (@OfNat.ofNat Int (nat_lit 0) (@Zero.toOfNat0 Int (@MulZeroClass.toZero Int
                                                          (@instMulZeroClassOfSemiring Int Int.instSemiring))))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have qq1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                           have qq2 := Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) qq1 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                                                           have qq3 := Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast 0) _ qq2
                                                           have qq4 := Transfer.tr_eq _ _ (hintCast 0) _ _ _ qq3 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                                                           exact Transfer.finish _ _ qq4 (fun (qq5 : ShelfModel.Sample) => qqq0))); simp⟩⟩
  | add d e _ _ hd he =>
    rw [map_add, add_div]
    refine ⟨hd.1.add he.1, fun q => ?_⟩
    obtain ⟨x,hx⟩ := hd.2 q
    obtain ⟨y,hy⟩ := he.2 q
    exact ⟨x+y, by rw [smul_add, ←hx, ←hy]; (suffices qqq0 : ∀ (x20 : ℤ), ∀ (x21 : ℤ), @Eq ℝ (Int.cast (x20 + x21)) (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Real.instAddMonoid.toAdd) (Int.cast x20) (Int.cast x21)) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have qq11 := @instAddHy._proof_1 ℝ Real.instAddMonoid.toAdd (hintCast x) (hintCast y)
                                                have qq25 := fun (qq1 : ShelfModel.Stage) => have qq23 := (fun (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 x qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ qq2
                                                  (@Transfer.Prog.models_empty qq1) qq3 :); have qq12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast x) _ qq6 :); have qq13 := (Transfer.Prog.models_push _
                                                  (fun ρ => ℝ) (fixed ℝ) _ (hintCast x) _ (fun i => Int.cast (qq2 i)) (@Transfer.Prog.models_empty qq1) qq12 :); have qq21 := (fun (qq4 : ShelfModel.Sample → ℤ) (qq5 : Rep qq1 y qq4) =>
                                                  have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ qq4 qq6 qq5 :); have qq8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd x y) _ qq7 :);
                                                  have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (x + y) _ (fun i => qq2 i + qq4 i) (@Transfer.Prog.models_empty qq1) qq8 :); have qq10 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (@hintCast._proof_1 ℝ Real.instIntCast (x + y)) _ qq9 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :);
                                                  have qq15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast y) _ qq14 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast y) _
                                                  (fun i => Int.cast (qq4 i)) qq13 qq15 :); have qq17 := (Transfer.tr_eq _ _ (hintCast (x + y)) _ _ _ qq10 (Transfer.Prog.rep_read _ _ _ _ _ qq11 _ qq16) :); have qq19 := (fun
                                                  (qq18 : ShelfModel.Sample) => qqq0 (qq2 qq18) (qq4 qq18) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq17 qq19) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                  (@Transfer.tr_std qq1 Type ℤ) qq21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq23 :)
                                                exact Transfer.doneClose _ _ qq25); clear x hx y hy; intro x y); simp⟩
  | smul q d _ hd =>
    rw [map_smul]
    refine ⟨?_, fun r => by rw [smul_smul]; exact hd.2 _⟩
    rw [Rat.smul_def, Rat.smul_def, mul_div_assoc]
    exact (HasSt.ratCast q).mul hd.1

theorem qExponent_hasSt (hn : 1 ≺ (n : ℝˢ)) (p : Nat.Primes) :
    ∀ d, HasSt ((qExponent n p d : ℝˢ) / n) (d / Real.log p.val) := by
  obtain ⟨f,hf⟩ := approx_linear hn
  have lift (d : ℝ) : ∃ z : ℤˢ, (z : ℝˢ) = f (d / Real.log p.val) := by
    simpa using (hf (d / Real.log p.val)).2 1
  choose z hz using lift
  have inj : Function.Injective (fun x : ℤˢ => (x : ℝˢ)) := by
    intro x y h; (suffices qqq0 : ∀ ⦃x y : ℤ⦄, Eq (α := ℝ) (Int.cast x) (Int.cast y) → x = y from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have qq22 := fun (qq1 : ShelfModel.Stage) => have qq20 := (fun (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 x qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ qq2
                       (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast x) _ qq6 :); have qq18 := (fun (qq4 : ShelfModel.Sample → ℤ) (qq5 : Rep qq1 y qq4) =>
                       have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast y) _ qq8 :);
                       have qq10 := (Transfer.tr_eq _ _ (hintCast x) (hintCast y) _ _ qq7 qq9 :); have qq17 := (fun (qq11 : Reidx qq1) (qq12 : ∀ (i : ShelfModel.Sample), Eq (α := ℝ) (Int.cast (qq2 (qq11.run i))) (Int.cast (qq4
                       (qq11.run i)))) => have qq13 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx qq3 qq11) (Rep.reidx qq5 qq11) :); have qq15 := (fun (qq14 : ShelfModel.Sample) => @qqq0 _ _ (qq12 qq14) :); (Transfer.doneBase qq11.stage _
                       (Transfer.finish _ _ qq13 qq15) :) :); (Transfer.dischargeProof _ _ _ h _ qq10 qq17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq18 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq20 :)
                     exact Transfer.doneClose _ _ qq22); clear x y h; intro x y h); exact_mod_cast h
  let g : ℝ →+ ℤˢ :=
    { toFun := z
      map_zero' := by
        apply inj; dsimp; rw [hz, zero_div, map_zero]; (suffices qqq0 : @Eq Real (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Int.cast Real Real.instIntCast (@OfNat.ofNat Int (nat_lit 0) (@Zero.toOfNat0 Int
                                                          (@AddZero.toZero Int (@AddZeroClass.toAddZero Int (@AddMonoid.toAddZeroClass Int Int.instAddMonoid)))))) from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have qq1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                           have qq2 := Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) qq1 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                                                           have qq3 := Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast 0) _ qq2
                                                           have qq4 := Transfer.tr_eq _ _ _ (hintCast 0) _ _ (@Transfer.tr_std ShelfModel.Stage.first ℝ 0) qq3
                                                           exact Transfer.finish _ _ qq4 (fun (qq5 : ShelfModel.Sample) => qqq0))); simp
      map_add' := fun x y => by
        apply inj; dsimp; rw [hz, add_div, map_add, ←hz, ←hz]; (suffices qqq0 : ∀ (capture : ℤ), ∀ (x12 : ℤ), @Eq ℝ (Int.cast capture + Int.cast x12) (@Int.cast ℝ _ (@HAdd.hAdd ℤ ℤ ℤ (@instHAdd ℤ Int.instAddMonoid.toAdd) capture x12)) from
                                                                  (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   have qq6 := @instAddHy._proof_1 ℝ Real.instAdd (hintCast (z x)) (hintCast (z y))
                                                                   have qq13 := @hintCast._proof_1 ℝ Real.instIntCast (z x + z y)
                                                                   have qq14 := @instAddHy._proof_1 ℤ Int.instAddMonoid.toAdd (z x) (z y)
                                                                   have qq25 := fun (qq1 : ShelfModel.Stage) => have qq23 := (fun (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 (z x) qq2) => have qq7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     ℤ) (fixed ℤ) _ (z x) _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (z x)) _ qq7 :);
                                                                     have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (z x)) _ (fun i => Int.cast (qq2 i)) (@Transfer.Prog.models_empty qq1) qq8 :);
                                                                     have qq21 := (fun (qq4 : ShelfModel.Sample → ℤ) (qq5 : Rep qq1 (z y) qq4) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (z y) _ qq4
                                                                     (@Transfer.Prog.models_empty qq1) qq5 :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (z y)) _ qq10 :);
                                                                     have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (z y)) _ (fun i => Int.cast (qq4 i)) qq9 qq11 :);
                                                                     have qq15 := (Transfer.Prog.rep_read _ _ _ _ _ qq14 _ (@Transfer.Prog.models_push qq1 _ _ _ _ _ _ qq4 qq7 qq5) :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                                     (fixed ℤ) _ (z x + z y) _ (fun i => qq2 i + qq4 i) (@Transfer.Prog.models_empty qq1) qq15 :); have qq17 := (Transfer.tr_eq _ _ _ (hintCast (z x + z y)) _ _
                                                                     (Transfer.Prog.rep_read _ _ _ _ _ qq6 _ qq12) (Transfer.Prog.rep_read _ _ _ _ _ qq13 _ qq16) :); have qq19 := (fun (qq18 : ShelfModel.Sample) => qqq0 (qq2 qq18)
                                                                     (qq4 qq18) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq17 qq19) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq21 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq23 :)
                                                                   exact Transfer.doneClose _ _ qq25); intro capture capture); simp }
  exact Classical.epsilon_spec (p := fun g : ℝ →+ ℤˢ =>
      ∀ d, HasSt ((g d : ℝˢ) / n) (d / Real.log p.val))
    ⟨g, fun d => by change HasSt ((z d : ℝˢ) / n) _; rw [hz]; exact (hf _).1⟩

theorem prime_log_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

theorem hasSt_lt {x y : ℝˢ} {a b : ℝ}
    (h : HasSt x a) (k : HasSt y b) (e : a < b) : x < y :=
  lt_of_not_ge fun he => e.not_ge ((k.le h).mpr (.of_le he))

theorem qExponent_strictMono (hn : 1 ≺ (n : ℝˢ)) (p : Nat.Primes) :
    StrictMono (qExponent n p) := by
  intro d e h
  have le := hasSt_lt (qExponent_hasSt hn p d) (qExponent_hasSt hn p e)
    ((div_lt_div_iff_of_pos_right (prime_log_pos p)).mpr h)
  have le := (div_lt_div_iff_of_pos_right (Op.cast_pos hn)).mp le
  generalize qExponent n p d = x, qExponent n p e = y at *
  (suffices qqq0 : ∀ (x11 : ℤ), ∀ (x12 : ℤ), (@LT.lt ℝ Real.partialOrder.toLT (Int.cast x11) (Int.cast x12)) → @LT.lt ℤ ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.toLT x11 x12 from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq26 := fun (qq1 : ShelfModel.Stage) => have qq24 := (fun (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 x qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :);
        have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast x) _ qq6 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast x) _ (fun i => Int.cast (qq2 i))
        (@Transfer.Prog.models_empty qq1) qq7 :); have qq22 := (fun (qq4 : ShelfModel.Sample → ℤ) (qq5 : Rep qq1 y qq4) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :);
        have qq10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast y) _ qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast y) _ (fun i => Int.cast (qq4 i)) qq8 qq10 :);
        have qq12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq11 :); have qq21 := (fun (qq13 : Reidx qq1) (qq14 : ∀ (i : ShelfModel.Sample), LT.lt (α := ℝ) (Int.cast (qq2 (qq13.run i))) (Int.cast (qq4 (qq13.run i)))) =>
        have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ (fun i => qq2 (qq13.run i)) (@Transfer.Prog.models_empty qq13.stage) (Rep.reidx qq3 qq13) :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ y _ (fun i => qq4 (qq13.run i)) qq15 (Rep.reidx qq5 qq13) :); have qq17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq16 :); have qq19 := (fun (qq18 : ShelfModel.Sample) => qqq0 _ _ (qq14 qq18) :);
        (Transfer.doneBase qq13.stage _ (Transfer.finish _ _ qq17 qq19) :) :); (Transfer.dischargeProof _ _ _ le _ qq12 qq21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq22 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq24 :)
      exact Transfer.doneClose _ _ qq26); rename_i qqc0; clear x y qqc0 le; intro x y le)
  exact_mod_cast le

theorem qExponent_nonneg (hn : 1 ≺ (n : ℝˢ)) (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ qExponent n p d := by simpa using (qExponent_strictMono hn p).monotone hd

def qLog (n : ℕˢ) (p : Nat.Primes) (d : ℝ) : ℝˢ :=
  (qExponent n p d : ℝˢ) * std (Real.log p.val)

theorem qLog_hasSt (hn : 1 ≺ (n : ℝˢ)) (p : Nat.Primes) (d : ℝ) :
    HasSt (qLog n p d / n) d := by
  unfold qLog
  rw [mul_div_right_comm]
  simpa [div_mul_cancel₀ _ (prime_log_pos p).ne'] using
    (qExponent_hasSt hn p d).mul (HasSt.of_std (Real.log p.val))

@[simp] theorem qLog_neg (n : ℕˢ) (p : Nat.Primes) (d : ℝ) : qLog n p (-d) = -qLog n p d := by
  rw [qLog, qLog, map_neg]
  (suffices qqq0 : ∀ (capture : ℤ), @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _ (@Int.cast ℝ _ (@Neg.neg ℤ (@NegZeroClass.toNeg ℤ (@SubNegZeroMonoid.toNegZeroClass ℤ (@SubtractionMonoid.toSubNegZeroMonoid ℤ
     (@AddGroup.toSubtractionMonoid ℤ Int.instAddCommGroup.toAddGroup)))) capture)) (Real.log (Nat.cast p.val))) (-(Int.cast capture * Real.log (Nat.cast p.val))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq4 := DFunLike.coe (qExponent n p) d
      let qq5 := -qq4
      let qq6 : (Hy ℝ) := hintCast qq5
      let qq7 := std (Real.log (Nat.cast p.val))
      have qq8 := @instNegHy._proof_1 ℤ SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg qq4
      let qq16 : (Hy ℝ) := hintCast qq4
      let qq17 := qq16 * qq7
      have qq29 := fun (qq1 : ShelfModel.Stage) => have qq13 := (@Transfer.tr_std qq1 ℝ (Real.log (Nat.cast p.val)) :); have qq27 := (fun (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 ((qExponent n p).toFun d) qq2) =>
        have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qq4 _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qq5 _ (fun i => -qq2 i)
        (@Transfer.Prog.models_empty qq1) (Transfer.Prog.rep_read _ _ _ _ _ qq8 _ qq9) :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast qq5) _ qq10 :); have qq12 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ qq6 _ (fun i => Int.cast (-qq2 i)) (@Transfer.Prog.models_empty qq1) qq11 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ qq7 _ (fun i => Real.log (Nat.cast p.val)) qq12 qq13 :);
        have qq15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul qq6 qq7) _ qq14 :); have qq18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast qq4) _ qq9 :);
        have qq19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ qq16 _ (fun i => Int.cast (qq2 i)) (@Transfer.Prog.models_empty qq1) qq18 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ qq7 _ (fun i =>
        Real.log (Nat.cast p.val)) qq19 qq13 :); have qq21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul qq16 qq7) _ qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ qq17 _ (fun i =>
        Int.cast (qq2 i) * Real.log (Nat.cast p.val)) (@Transfer.Prog.models_empty qq1) qq21 :); have qq23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg qq17) _ qq22 :); have qq25 := (fun
        (qq24 : ShelfModel.Sample) => qqq0 (qq2 qq24) :); have qq26 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ qq15 qq23) qq25 :); (Transfer.doneBase qq1 _ qq26 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq27 :)
      exact Transfer.doneClose _ _ qq29); intro capture); simp

theorem qLog_nonneg (hn : 1 ≺ (n : ℝˢ)) (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ qLog n p d := by
  have h := qExponent_nonneg hn p hd
  unfold qLog
  (suffices qqq0 : ∀ (capture : ℤ), 0 ≤ capture → 0 ≤ Int.cast capture * Real.log (Nat.cast p.val) from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq5 := DFunLike.coe (qExponent n p) d
      let qq11 : (Hy ℝ) := hintCast qq5
      let qq12 := std (Real.log (Nat.cast p.val))
      have qq27 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℤ 0) :); have qq25 := (fun
        (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 ((qExponent n p).toFun d) qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qq5 _ qq2 qq4 qq3 :); have qq7 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ qq6 :); have qq24 := (fun (qq8 : Reidx qq1) (qq9 : ∀ (i : ShelfModel.Sample), 0 ≤ qq2 (qq8.run i)) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty qq8.stage) (@Transfer.tr_std qq8.stage ℝ 0) :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qq5 _ (fun i => qq2 (qq8.run i)) (@Transfer.Prog.models_empty qq8.stage)
        (Rep.reidx qq3 qq8) :); have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast qq5) _ qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ qq11 _ (fun i => Int.cast (qq2
        (qq8.run i))) (@Transfer.Prog.models_empty qq8.stage) qq14 :); have qq16 := (@Transfer.tr_std qq8.stage ℝ (Real.log (Nat.cast p.val)) :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ qq12 _ (fun i => Real.log
        (Nat.cast p.val)) qq15 qq16 :); have qq18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul qq11 qq12) _ qq17 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (qq11 * qq12) _ (fun i =>
        Int.cast (qq2 (qq8.run i)) * Real.log (Nat.cast p.val)) qq10 qq18 :); have qq20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq19 :); have qq22 := (fun (qq21 : ShelfModel.Sample) => qqq0 _ (qq9 qq21) :);
        (Transfer.doneBase qq8.stage _ (Transfer.finish _ _ qq20 qq22) :) :); (Transfer.dischargeProof _ _ _ h _ qq7 qq24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq25 :)
      exact Transfer.doneClose _ _ qq27); clear h; intro capture h)
  exact mul_nonneg (by exact_mod_cast h) (prime_log_pos p).le

end OAI.NumberTheory.ShaFiniteness
