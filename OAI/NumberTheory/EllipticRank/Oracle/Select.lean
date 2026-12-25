-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Oracle.Realize

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

/-!
## Selecting a winner

A general menu selection lemma underlying the exact residue maximum.
-/

variable {S : Site} {G : Scale}

theorem precision_ge : 2 ≤ precision :=
  le_max_left ..

theorem ceiling_ge : 2 * precision ≤ ceiling := by
  have e (x : ℝˢ) (hx : 0 ≤ x) : 2*x ≤ hexp x := by
    (suffices q0 : ∀ (x : ℝ), OfNat.ofNat (nat_lit 0) ≤ x → Nat.cast (nat_lit 2) * x ≤ Real.exp x from (by
        set_option backward.isDefEq.respectTransparency false in
        have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q19 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q18 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q7.run i)) => have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std _ ℝ _)) (@Rep.reidx q1 _ _ x q2 q3 q7)) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (2 * x) _
          (fun i => Nat.cast 2 * q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
          (Rep.reidx q3 q7) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 x) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp x) _ (fun i => Real.exp (q2 (q7.run i))) q11 q13 :);
          have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (Transfer.finish _ _ q15 (fun (q16 : ShelfModel.Sample) => q0 _ (q8 q16)) :); (Transfer.doneBase q7.stage _ q17 :) :);
          (Transfer.dischargeProof _ _ _ hx _ q6 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q19 :)
        exact Transfer.doneClose _ _ q21); clear x hx; intro x hx)
    calc
      2*x ≤ (x/2 + 1)^2 := by nlinarith [sq_nonneg (x/2 - 1)]
      _ ≤ (Real.exp (x/2))^2 :=
        pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _
      _ = _ := by rw [sq,← Real.exp_add, add_halves]
  exact e _ (by (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                 let q4 := Tropic.Step.one q3
                 have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 precision) fun h => precision) }) 0 2 11 rfl rfl
                 have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 precision) fun h => precision) }) 1 q4 11 rfl rfl
                 have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                 have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 precision)
                 have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                 have q11 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 precision) fun h => precision) }) 3 precision 11 rfl rfl
                 have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 precision) fun h => precision) }) 2
                   (Tropic.Op.sub q3 2 precision) 11 rfl rfl
                 have q14 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 precision)) (Tropic.Op.leSub q3 2 precision) precision_ge
                 have q17 := fun (q1 : ¬0 ≤ precision) => have q12 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q11 (Tropic.Step.sign_cover q3 precision q1) :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 11 3))) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 q14) :);
                   (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 precision) fun h => precision) }) true q4 true (Tropic.Pack.spot
                      (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                      (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q15) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                 exact Classical.byContradiction q17))

theorem Low.thin {x : ℝˢ} (h : Low G) (m : G.Mod x) : Thin x := by (set_option backward.isDefEq.respectTransparency false in
                                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                    let q5 := Tropic.Step.one q4
                                                                    have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                    let q11 := Tropic.Step.cost q4 x
                                                                    have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    let q13 := Tropic.Op.sub q4 2 precision
                                                                    let q14 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q5) (Tropic.fork q4 2 (fun h => x) fun h =>
                                                                                                       precision)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => ceiling) fun h => q13) (Tropic.fork q4 6 (fun h => 2) (Tropic.fork q4 7
                                                                      (fun h => 2 * precision) fun h => Tropic.Op.sub q4 (2 * precision) ceiling))) }
                                                                    have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q14 6 2 27 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 27 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
                                                                    have q16 := Tropic.spot_intro q4 q14 7 (2 * precision) 27 rfl rfl
                                                                    have q17 := Tropic.Op.scaleMul q4 2 precision (2 * precision) 1 2 rfl (Tropic.Op.castRow q4 2)
                                                                    have q18 := Tropic.Lin.rscale _ _ _ _ q16 _ _ (Tropic.spot_intro q4 q14 3 precision 27 rfl rfl) _ _ q17
                                                                    have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q15 2) _ q18
                                                                    have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 8 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 4 _ 27 rfl rfl) _ _ q16
                                                                      (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzTimes q4 q14 _ (@Tropic.Lin.radd q4 q14 q13 _ (@Tropic.spot_intro q4 q14 5 q13 27 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q14 3 precision 27 rfl rfl) _ _ (Tropic.spot_intro q4 q14 6 2 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)) 2)
                                                                    have q21 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
                                                                    have q24 := @Iff.mp _ (Tropic.Good q4 true true q13) (Tropic.Op.leSub q4 2 precision) precision_ge
                                                                    have q25 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q14 5 q13 27 rfl rfl) q24
                                                                    have q26 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q25 2
                                                                    have q27 := Tropic.spot_intro q4 q14 8 (Tropic.Op.sub q4 (2 * precision) ceiling) 27 rfl rfl
                                                                    have q28 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (2 * precision) ceiling)) (Tropic.Op.leSub q4 (2 * precision) ceiling) ceiling_ge
                                                                    have q29 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q27 q28) _ q26
                                                                    have q31 := fun (q10 : ¬Tropic.Promo q4 true q5 ceiling) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 4 ceiling 27 rfl rfl) q10 :);
                                                                      have q23 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) q22 :);
                                                                      (Tropic.Lin.finish q4 q14 true q5 true (Tropic.Pack.spot (Nat.pow 27 1)) (@Tropic.spot_intro q4 _ 1 q5 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                         (Nat.pow 27 1)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                         (Nat.pow 27 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 3)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 27 8))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) 2))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q29) 3
                                                                         (@Tropic.checked q4 q14 _ 27 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                    have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                                                    let q33 := Tropic.Step.two q4
                                                                    have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q14 1 q5 27 rfl rfl)
                                                                    have q35 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q34)
                                                                    have q39 := fun (q37 : Tropic.Good q4 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                                                                    have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q14 _ q15) _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q13 _
                                                                      (Tropic.spot_intro q4 q14 5 q13 27 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 precision 27 rfl rfl) _ _ (Tropic.spot_intro q4 q14 6 2 27 rfl rfl)
                                                                      (@Tropic.Op.subRow q4 _ _)))
                                                                    have q46 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) precision q5) (Iff.refl (¬Grow (Scale.v G) precision 1)) h
                                                                    have q49 := fun (q45 : Tropic.Cmp q4 q33 precision q5) => have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 3 precision 27 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q14 1 q5 27 rfl rfl) q45 (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                      (Tropic.spot_intro q4 q14 1 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 precision 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q7 _ q47
                                                                      (@Tropic.checked q4 q14 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :)
                                                                    have q50 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q14 1 q5 27 rfl rfl) q49
                                                                    have q51 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) q50 2
                                                                    have q56 := fun (q43 : ¬Tropic.Cmp q4 q33 precision q13) => have q52 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q14 5 q13 27 rfl rfl) q43 :);
                                                                      have q53 := (Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.spot (Nat.pow 27 5)) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _
                                                                      (Tropic.Lin.ofZero _ _ false precision _ q44) _ q53 :);
                                                                      (Tropic.Lin.finish q4 q14 false precision true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q4 q14 3 precision 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                         (Nat.pow 27 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) 2) (Tropic.Pack.spot
                                                                         (Nat.pow 27 5)))) q54 0 (@Tropic.checked q4 q14 _ 27 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q46) :)
                                                                    have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 3 precision 27 rfl rfl) _ _ (Tropic.spot_intro q4 q14 5 q13 27 rfl rfl) (Classical.byContradiction q56)
                                                                      (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q4 (Scale.v G))
                                                                    have q61 := fun (q59 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q59)
                                                                    have q62 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q14 1 q5 27 rfl rfl) (Classical.byContradiction q61)
                                                                    have q63 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 1)) q62 4
                                                                    have q64 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ q13 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)) _ q63
                                                                    have q69 := fun (q67 : Tropic.Good q4 true false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) (Tropic.Step.cmp_z _ _ _ _ q46)
                                                                      (Tropic.Step.sign_zero _ _ q67 q24)
                                                                    have q71 := fun (q58 : ¬Tropic.Cmp q4 q33 q13 ceiling) => have q65 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q14 4 ceiling 27 rfl rfl) q58 :);
                                                                      have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))
                                                                      (@Tropic.Lin.ofGood q4 q14 _ q13 _ _ _ q27 q28) :); (Tropic.Lin.finish q4 q14 true q13 false (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro q4 q14 5 q13 27 rfl rfl)
                                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                             (Nat.pow 27 1)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1) (Tropic.Pack.swap
                                                                                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                             (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                             (Nat.pow 27 7)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5))
                                                                                                                             (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) 2))) (Tropic.Pack.times
                                                                                                                             (Tropic.Pack.spot (Nat.pow 27 1)) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))
                                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q66) 1
                                                                                                                             (@Tropic.checked q4 q14 _ 27 rfl rfl) q69 :)
                                                                    have q72 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) (Tropic.Step.cmp_z _ _ _ _ q46)
                                                                    have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 5 q13 27 rfl rfl) _ _ (Tropic.spot_intro q4 q14 4 ceiling 27 rfl rfl) (Classical.byContradiction q71) q72
                                                                      (Tropic.Mag.twoMark q4 (Scale.v G))
                                                                    have q84 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 27 5))))))) 27 rfl rfl
                                                                    have q86 := fun (q1 : ¬Thin x) => have q9 := (fun (q8 : ¬Tropic.Cmp q4 x ceiling q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :); have q76 := (fun
                                                                      (q36 : Tropic.Cmp q4 q33 q11 q5) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q11 27 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q14 1 q5 27 rfl rfl) q36 q39 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                      (Tropic.spot_intro q4 q14 0 q11 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q40) (@Tropic.checked q4 q14 _ 27 rfl rfl) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                      (Tropic.spot_intro q4 q14 4 ceiling 27 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 27 rfl rfl) (Classical.byContradiction q9)
                                                                      (Tropic.Step.cmp_link _ q33 _ _ q32 q7) q41 :); have q74 := (Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q57 _ q73) :);
                                                                      have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 precision 27 rfl rfl) (@Iff.mp _ _
                                                                      (@Iff.refl _) h) q7 _ q74 (@Tropic.checked q4 q14 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Mag.weak _ _ _ q33 _ _
                                                                      (Tropic.spot_intro q4 q14 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 x 27 rfl rfl) (Tropic.Step.cost_ub _ _ q76) q39 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                                                      have q78 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.cost_ub _ _ q76) q39 :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 2 x 27 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q14 1 q5 27 rfl rfl) m q78 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q80 := (Tropic.Mag.plus _ _ _ _ q35 _
                                                                      (Tropic.Mag.plus _ _ _ _ q77 _ q79) :); have q81 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q11 27 rfl rfl) _ q80
                                                                      (@Tropic.checked q4 q14 _ 27 rfl rfl) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 4 ceiling 27 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q14 1 q5 27 rfl rfl) (Classical.byContradiction q9) (Tropic.Step.cmp_link _ q33 _ _ q32 q7) q81 :); have q83 := (Tropic.Mag.plus _ _ _ _ q82 _
                                                                      (Tropic.Mag.plus _ _ _ _ q57 _ q73) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q5 27 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q14 3 precision 27 rfl rfl) q46 q7 _ q83 q84 :); (Tropic.Mag.finish _ _ q85 :)
                                                                    exact Classical.byContradiction q86)

theorem Wins.res {x y : ℝˢ} (w : Wins x y) (h : Low G) (m : G.Mod y) :
    y ≤ₐ[G.v] x := by
  have d : y - x ≤ 1/precision^2 * (precision - y) := by unfold Wins at w; linarith
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
   let q8 := y - x
   let q9 := max q8 0
   let q10 := precision ^ 2
   let q11 := 1 / q10
   let q12 := precision - y
   let q13 := q11 * q12
   let q14 := Tropic.Step.zero q4
   let q15 := Tropic.Op.sub q4 q9 q14
   let q16 := Tropic.Op.sub q4 q8 q13
   have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q18 := Tropic.Op.sub q4 2 precision
   let q19 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => precision) (Tropic.fork q4 2 (fun h => q9) fun h => q10)) (Tropic.fork q4 5
                                      (Tropic.fork q4 4 (fun h => Tropic.Op.inv q4 q10) fun h => q11) (Tropic.fork q4 6 (fun h => q12) fun h => q13))) (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q15) fun h =>
     Tropic.Op.sub q4 q9 q8) (Tropic.fork q4 10 (fun h => q8) fun h => q14)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => q16) fun h => y) (Tropic.fork q4 14 (fun h => 2) fun h => q18))) }
   have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl)
   have q21 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q20) 2
   have q25 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) precision q5) (Iff.refl (¬Grow (Scale.v G) precision 1)) h
   have q26 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 3 q10 27 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q25)
   have q27 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q26)
   have q30 := fun (q28 : Tropic.Good q4 false false q10) => Tropic.Step.cmp_z _ _ _ _ q25 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q10 1 rfl) q28)
   have q31 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q19 3 q10 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 4 _ 27 rfl rfl) rfl q30
   have q32 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q31)
   have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q19 12 q16 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 7 q13 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 10 q8 27 rfl rfl) (Tropic.Op.subRow q4 q8 q13)
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 q15 _ (Tropic.spot_intro q4 q19 8 q15 27 rfl rfl) q14 _ (@Tropic.spot_intro q4 q19 11 q14 27 rfl rfl) q9 _
     (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) (@Tropic.Op.subRow q4 q9 q14))) _ q35
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 9 _ 27 rfl rfl) q8 _ (@Tropic.spot_intro q4 q19 10 q8 27 rfl rfl) q9 _ (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl)
     (@Tropic.Op.subRow q4 q9 q8)) _ q36
   have q38 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q14)
   have q39 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q19 11 q14 27 rfl rfl) q38
   have q40 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q37) (Tropic.Pack.spot (Nat.pow 27 11)) q39
   have q42 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 q15 _ (Tropic.spot_intro q4 q19 8 q15 27 rfl rfl) q14 _ (Tropic.spot_intro q4 q19 11 q14 27 rfl rfl) q9 _
     (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) (@Tropic.Op.subRow q4 q9 q14)))
   have q43 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q4 q19 11 q14 27 rfl rfl) rfl
   have q52 := @Iff.mp _ (Tropic.Good q4 true true q16) (Tropic.Op.leSub q4 q8 q13) d
   have q53 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q19 12 q16 27 rfl rfl) q52
   let q68 := Tropic.Step.two q4
   have q73 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q4 q19 q11 _ (Tropic.spot_intro q4 q19 5 q11 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 4 _ 27 rfl rfl) 1 1 (@Tropic.Op.scaleMul q4 q5 _ q11 1 1 (@Tropic.Op.divRow q4 q5 q10)
     (@Tropic.Op.oneRow q4)))
   have q79 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q19 6 q12 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 13 y 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) (Tropic.Op.subRow q4 precision y)
   have q80 := Tropic.Lin.rzPlus _ _ _ q79 _ (@Tropic.Lin.rzPlus q4 q19 _ (@Tropic.Lin.rscale q4 q19 _ _ (@Tropic.spot_intro q4 q19 14 _ 27 rfl rfl) q5 _ (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
     (@Tropic.Lin.radd q4 q19 q18 _ (Tropic.spot_intro q4 q19 15 q18 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 14 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q83 := fun (q81 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q81)
   have q84 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) (Classical.byContradiction q83)
   have q85 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 0)) q84 2
   have q86 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q80) _ q85
   have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.rscale q4 q19 _ _ (@Tropic.spot_intro q4 q19 14 _ 27 rfl rfl) q5 _ (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2))) _
     (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 q18 _ (Tropic.spot_intro q4 q19 15 q18 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 14 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q92 := fun (q90 : Tropic.Cmp q4 q68 precision q5) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q19 _ _ q5 _ (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) q25 q7 _
     (@Tropic.Mag.weak q4 q19 _ q68 _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) q5 _ (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) q90 (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q4 (Scale.v G)))
     (@Tropic.checked q4 q19 _ 27 rfl rfl))
   have q93 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) q92
   have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q93 2
   have q99 := fun (q88 : ¬Tropic.Cmp q4 q68 precision q18) => have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q19 15 q18 27 rfl rfl) q88 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q94 (Tropic.Pack.spot
     (Nat.pow 27 15)) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false precision _ q89) _ q96 :);
     (Tropic.Lin.finish q4 q19 false precision true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 27 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot
        (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) 2) (Tropic.Pack.spot (Nat.pow 27 15)))) q97 0
        (@Tropic.checked q4 q19 _ 27 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q25) :)
   have q100 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) (Tropic.Step.cmp_z _ _ _ _ q25)
   have q105 := fun (q87 : Tropic.Promo q4 true q18 y) => have q101 := (Tropic.Step.cmp_link _ q68 _ _ (Tropic.Step.promo_cmp _ _ _ _ q87) q100 :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 13 y 27 rfl rfl) _ _
     (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) m q101 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q103 := (Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.plus q4 q19 _ _ (@Tropic.Mag.weak q4 q19 _ q68 _ _
     (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) q18 _ (Tropic.spot_intro q4 q19 15 q18 27 rfl rfl) (Classical.byContradiction q99) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q4 (Scale.v G))) _
     (@Tropic.Mag.weak q4 q19 _ q68 q18 _ (Tropic.spot_intro q4 q19 15 q18 27 rfl rfl) y _ (Tropic.spot_intro q4 q19 13 y 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q87) q100 (Tropic.Mag.twoMark q4 (Scale.v G)))) :);
     have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) q25 q7 _ q103 (@Tropic.checked q4 q19 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :)
   have q106 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q19 13 y 27 rfl rfl) q105
   have q112 := fun (q109 : Tropic.Good q4 true false q18) => have q110 := (Tropic.Step.sign_zero _ _ q109 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ _) precision_ge) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) (Tropic.Step.cmp_z _ _ _ _ q25) q110 :)
   have q114 := fun (q78 : ¬Tropic.Promo q4 true q18 q12) => have q107 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q19 6 q12 27 rfl rfl) q78 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 13))) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q107 :); (Tropic.Lin.finish q4 q19 true q18 false (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro q4 q19 15 q18 27 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 13)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 14)) 1)
                                                                                             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15))
                                                                                             (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 27 0)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q86 _ q108) 0 (@Tropic.checked q4 q19 _ 27 rfl rfl) q112 :)
   have q116 := fun (q77 : ¬Tropic.Good q4 true false q12) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q114) (Tropic.Step.sign_cover _ _ q77)
   have q129 := Tropic.checked q4 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))) 27 rfl rfl
   have q137 := fun (q135 : Tropic.Cmp q4 q68 q18 y) => have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) q25 q7 _ (@Tropic.Mag.plus q4 q19 _ _
     (@Tropic.Mag.weak q4 q19 _ _ y _ (Tropic.spot_intro q4 q19 13 y 27 rfl rfl) q5 _ (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) m (@Tropic.Step.cmp_link q4 q68 q18 y q135 q100) (Tropic.Mag.rootMark q4 (Scale.v G))) _
     (@Tropic.Mag.plus q4 q19 _ _ (@Tropic.Mag.weak q4 q19 _ q68 _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) q18 _ (Tropic.spot_intro q4 q19 15 q18 27 rfl rfl) (Classical.byContradiction q99) (Tropic.Step.cmp_z _ _ _ _ q25)
     (Tropic.Mag.twoMark q4 (Scale.v G))) _ (@Tropic.Mag.weak q4 q19 _ q68 q18 _ (Tropic.spot_intro q4 q19 15 q18 27 rfl rfl) y _ (Tropic.spot_intro q4 q19 13 y 27 rfl rfl) q135 q100 (Tropic.Mag.twoMark q4 (Scale.v G)))))
     (@Tropic.checked q4 q19 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q136 :)
   have q138 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q114)
   have q143 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzPlus q4 q19 _ (@Tropic.Lin.rscale q4 q19 _ _ (@Tropic.spot_intro q4 q19 14 _ 27 rfl rfl) q5 _ (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
     (@Tropic.Lin.radd q4 q19 q18 _ (Tropic.spot_intro q4 q19 15 q18 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 14 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q147 := fun (q142 : ¬Tropic.Promo q4 true q18 precision) => have q144 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) q142 :); have q145 := (Tropic.Lin.plus _ _ _ _ _ q85 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 1))) q144 :); (Tropic.Lin.finish q4 q19 true q18 false (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro q4 q19 15 q18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 2)
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Lin.plus _ _ _ _ _ q143 _ q145) 0 (@Tropic.checked q4 q19 _ 27 rfl rfl) q112 :)
   have q148 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q147)
   have q149 := Tropic.Mag.weak _ _ _ q68 _ _ (Tropic.spot_intro q4 q19 15 q18 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) q148 q100 (Tropic.Mag.twoMark q4 (Scale.v G))
   have q159 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q114)
   have q165 := Tropic.checked q4 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 27 0)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 27 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))))) 27 rfl rfl
   have q167 := fun (q1 : ¬AlmostLE (Scale.v G) y x) => have q23 := (fun (q22 : ¬Tropic.Cmp q4 (Scale.v G) q5 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) (Classical.byContradiction q23) q7 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q33 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q21 _ q24) _ (Tropic.Mag.plus _ _ _ _ q27 _ q32) :); have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q7 :); have q48 := (fun (q41 : ¬Tropic.Good q4 false false
     (Tropic.Op.sub q4 q9 q8)) => have q44 := (Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q4 q19 8 q15 27 rfl rfl) (Tropic.Op.maxComp q4 q8 q14 q41) :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 27 11)) q43 (Tropic.Pack.spot (Nat.pow 27 8)) q44 :); (Tropic.Lin.finish q4 q19 false q9 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 8))))
     (Tropic.Lin.plus _ _ _ _ _ q42 _ q45) 0 (@Tropic.checked q4 q19 _ 27 rfl rfl) q46 :) :); have q49 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q48) :); have q50 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
     (@Tropic.spot_intro q4 q19 9 _ 27 rfl rfl) q49 :); have q61 := (fun (q56 : Tropic.Good q4 true true q15) => have q57 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q4 q8 q14) q56 :);
     have q58 := (Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q4 q19 8 q15 27 rfl rfl) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 11)) q43 (Tropic.Pack.spot (Nat.pow 27 8)) q58 :);
     (Tropic.Lin.finish q4 q19 false q9 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8))
     (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q59) 0
     (@Tropic.checked q4 q19 _ 27 rfl rfl) q46 :) :); have q63 := (fun (q34 : ¬Tropic.Promo q4 true q15 q13) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q19 7 q13 27 rfl rfl) q34 :);
     have q54 := (Tropic.Lin.plus q4 q19 true q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 9))) q50 _ q54 :); (Tropic.Lin.finish q4 q19 true q15 true (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro q4 q19 8 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))))) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q55) 0 (@Tropic.checked q4 q19 _ 27 rfl rfl) q61 :) :); have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :);
     have q67 := (fun (q65 : Tropic.Good q4 false false q15) => Tropic.Lin.finish q4 q19 false q9 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 8))))
     (@Tropic.Lin.plus q4 q19 _ q9 _ q42 _ (@Tropic.Lin.plus q4 q19 _ q9 _ q43 _ (@Tropic.Lin.ofGood q4 q19 _ q9 _ q15 _ (Tropic.spot_intro q4 q19 8 q15 27 rfl rfl) q65))) 0 (@Tropic.checked q4 q19 _ 27 rfl rfl) q46 :);
     have q69 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q19 5 q11 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 6 q12 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 7 q13 27 rfl rfl) rfl (Tropic.Step.cmp_link _ q68 _ _ q64 q67) :);
     have q70 := (Tropic.Mag.weak _ _ _ q68 _ _ (Tropic.spot_intro q4 q19 8 q15 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 7 q13 27 rfl rfl) q64 q67 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q71 := (Tropic.Mag.ofUnit _ _
     (Scale.v G) _ q69 :); have q119 := (fun (q76 : Tropic.Good q4 true true q11) => have q117 := (Tropic.Step.prod_sign q4 q11 q12 q13 rfl true false q76 (Classical.byContradiction q116) :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q63) q117 :) :); have q121 := (fun (q72 : ¬Tropic.Cmp q4 q68 q11 (Tropic.Op.inv q4 q10)) => have q74 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q4 q19 4 _ 27 rfl rfl) q72 :);
     have q75 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q73) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) q74 :); (Tropic.Lin.finish q4 q19 true q11 true (Tropic.Pack.spot (Nat.pow 27 5))
     (Tropic.spot_intro q4 q19 5 q11 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 1))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) q75 0 (@Tropic.checked q4 q19 _ 27 rfl rfl) q119 :) :); have q124 := (fun (q122 : Tropic.Good q4 false false q11) => Tropic.Step.cmp_link _ q68 _ _ q64 q67
     (Tropic.Step.prod_left q4 q11 q12 q13 rfl q122) :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 5 q11 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 4 _ 27 rfl rfl) (Classical.byContradiction q121) q124
     (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q131 := (fun (q126 : ¬Tropic.Cmp q4 q68 q9 q15) => have q127 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q19 8 q15 27 rfl rfl) q126 :);
     have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 11)) q43 (Tropic.Pack.spot (Nat.pow 27 8)) q127 :); (Tropic.Lin.finish q4 q19 false q9 false (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q128) 0 q129 q46 :) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 8 q15 27 rfl rfl) (Classical.byContradiction q131) q46 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q154 := (fun (q134 : Tropic.Promo q4 false q12 y) =>
     have q139 := (Tropic.Step.cmp_link _ q68 _ _ (Tropic.Step.promo_cmp _ _ _ _ q134) (Tropic.Step.cmp_link _ q68 _ _ q138 q100) :); have q140 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q19 13 y 27 rfl rfl) _ _
     (Tropic.spot_intro q4 q19 15 q18 27 rfl rfl) q137 q139 :); have q141 := (Tropic.Mag.plus _ _ _ _ q140 _ (@Tropic.Mag.plus q4 q19 _ _ q70 _ q125) :); have q150 := (Tropic.Mag.weak _ _ _ q68 _ _
     (Tropic.spot_intro q4 q19 6 q12 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 13 y 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q134) (Tropic.Step.cmp_link _ q68 _ _ q138 q100) (Tropic.Mag.twoMark q4 (Scale.v G)) :);
     have q151 := (Tropic.Mag.plus _ _ _ _ q132 _ (Tropic.Mag.plus _ _ _ _ q149 _ q150) :); have q152 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q19 _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q24) _ (@Tropic.Mag.plus q4 q19 _ _ q27 _
     (@Tropic.Mag.plus q4 q19 _ _ q32 _ q71))) _ (Tropic.Mag.plus _ _ _ _ q141 _ q151) :); have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) _ _
     (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) q25 q7 _ q152 (@Tropic.checked q4 q19 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q153 :) :); have q155 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q19 13 y 27 rfl rfl) q154 :); have q161 := (fun (q133 : ¬Tropic.Cmp q4 q68 q12 precision) => have q156 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) q133 :);
     have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 13)) q155 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q19 _ q12 _
     (@Tropic.Lin.rzNeg q4 q19 _ q79)) _ q157 :); (Tropic.Lin.finish q4 q19 true q12 true (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q4 q19 6 q12 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 1))))) q158 0 (@Tropic.checked q4 q19 _ 27 rfl rfl) q159 :) :); have q162 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 6 q12 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl)
     (Classical.byContradiction q161) (Tropic.Step.cmp_link _ q68 _ _ q138 q100) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q163 := (Tropic.Mag.plus _ _ _ _ q125 _ (Tropic.Mag.plus _ _ _ _ q132 _ q162) :);
     have q164 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q71 _ q70) _ q163 :); have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q19 0 q5 27 rfl rfl) _ _
     (Tropic.spot_intro q4 q19 1 precision 27 rfl rfl) q25 q7 _ (Tropic.Mag.plus _ _ _ _ q33 _ q164) q165 :); (Tropic.Mag.finish _ _ q166 :)
   exact Classical.byContradiction q167)

/-- A menu with safe leaves, bounded-above values at the scale,
and some moderate value. Moderation may be pointwise. -/
structure Viable (S : Site) (G : Scale) (m : Menu) : Prop where
  safe : ∀ f ∈ m, Safe S G f
  upper : ∀ f ∈ m, G.Mod (max (master.eval f) 0)
  has : ∃ f ∈ m, G.Mod (master.eval f)

structure Winner (G : Scale) (m : Menu) (f : Read) : Prop where
  mem : f ∈ m
  mod : G.Mod (master.eval f)
  beats : ∀ g ∈ m, master.eval g ≤ₐ[G.v] master.eval f

variable {m : Menu} {x : G.R} {f : Read}

theorem Offers.viable (o : Offers S m x) : Viable S G m where
  safe := o.safe
  upper g hg := by (set_option backward.isDefEq.respectTransparency false in
                    let q2 := master.eval g
                    let q3 := max q2 0
                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                    let q7 := Tropic.Step.zero q6
                    let q8 := Tropic.Op.sub q6 q3 q7
                    let q9 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3) (Tropic.fork q6 2 (fun h => max (q2 - Scale.R.val x) 0) (Tropic.fork q6 3
                                                      (fun h => q8) fun h => Tropic.Op.sub q6 q3 q2))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q2) fun h => q7) (Tropic.fork q6 7 (fun h => q2 - Scale.R.val x) (Tropic.fork q6 8
                      (fun h => Scale.R.val x) fun h => Tropic.Op.sub q6 (max (q2 - Scale.R.val x) 0) (q2 - Scale.R.val x)))) }
                    have q10 := Tropic.spot_intro q6 q9 4 (Tropic.Op.sub q6 q3 q2) 19 rfl rfl
                    have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q6 q9 5 q2 19 rfl rfl) _ _ (Tropic.spot_intro q6 q9 1 q3 19 rfl rfl) (Tropic.Op.subRow q6 q3 q2)
                    have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q9 3 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q9 6 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q9 1 q3 19 rfl rfl) (Tropic.Op.subRow q6 q3 q7)
                    have q13 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzNeg _ _ _ q12)
                    have q14 := Tropic.spot_intro q6 q9 7 (q2 - Scale.R.val x) 19 rfl rfl
                    have q15 := Tropic.spot_intro q6 q9 8 (Scale.R.val x) 19 rfl rfl
                    have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q6 q9 5 q2 19 rfl rfl) (Tropic.Op.subRow q6 q2 (Scale.R.val x))
                    have q17 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzNeg q6 q9 _ (@Tropic.Lin.radd q6 q9 _ _ (@Tropic.spot_intro q6 q9 9 _ 19 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q6 q9 2 _ 19 rfl rfl)
                      (@Tropic.Op.subRow q6 _ _)))
                    have q18 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q17)
                    have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q7)
                    have q20 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q9 6 q7 19 rfl rfl) q19
                    let q23 := Tropic.Step.two q6
                    have q25 := Tropic.Lin.ofGood _ _ false q3 false _ _ (Tropic.spot_intro q6 q9 6 q7 19 rfl rfl) rfl
                    have q29 := Tropic.checked q6 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1))) 19 rfl rfl
                    have q37 := Tropic.spot_intro q6 q9 0 (Tropic.Step.one q6) 19 rfl rfl
                    have q45 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q9 9 _ 19 rfl rfl) (Tropic.Op.maxX q6 (q2 - Scale.R.val x) q7)
                    have q56 := Tropic.spot_intro q6 q9 2 (max (q2 - Scale.R.val x) 0) 19 rfl rfl
                    have q57 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) (Tropic.Step.one q6) (max (q2 - Scale.R.val x) 0)) (@Iff.refl _) (le o _ hg)
                    have q60 := Tropic.checked q6 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))) 19 rfl rfl
                    have q62 := fun (q1 : ¬Scale.Mod G q3) => have q24 := (Tropic.Step.cmp_z q6 (Scale.v G) q3 (Tropic.Step.one q6) q1 :); have q31 := (fun (q22 : ¬Tropic.Cmp q6 q23 q3 q8) =>
                      have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q9 3 q8 19 rfl rfl) q22 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q25 (Tropic.Pack.spot
                      (Nat.pow 19 3)) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q9 _ q3 _ (Tropic.Lin.rzNeg _ _ _ q12)) _ q27 :); (Tropic.Lin.finish q6 q9 false q3 false (Tropic.Pack.spot (Nat.pow 19 1))
                      (Tropic.spot_intro q6 q9 1 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3)))) q28 0 q29 q24 :) :); have q33 := (fun (q21 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q3 q2)) =>
                      Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q24 (Tropic.Op.maxComp q6 q2 q7 q21) :); have q34 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q33) :); have q35 := (Tropic.Lin.plus _ _ _ _
                      (Tropic.Pack.spot (Nat.pow 19 6)) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q10 q34) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
                      (Classical.byContradiction q31) q24 :); have q43 := (fun (q36 : Tropic.Promo q6 true q8 (Scale.R.val x)) => have q39 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q38 :);
                      have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q37 (@Scale.R.mod G x) q39 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q41 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.plus q6 q9 _ _
                      (@Tropic.Mag.weak q6 q9 _ q23 q3 _ (Tropic.spot_intro q6 q9 1 q3 19 rfl rfl) q8 _ (Tropic.spot_intro q6 q9 3 q8 19 rfl rfl) (Classical.byContradiction q31) q24 (@Tropic.Mag.twoMark q6 _)) _
                      (@Tropic.Mag.weak q6 q9 _ q23 q8 _ (Tropic.spot_intro q6 q9 3 q8 19 rfl rfl) _ _ q15 (Tropic.Step.promo_cmp _ _ _ _ q36) q38 (@Tropic.Mag.twoMark q6 _))) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _
                      (Tropic.spot_intro q6 q9 1 q3 19 rfl rfl) q1 (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@le S G m x o g hg))) _ q41 (@Tropic.checked q6 q9 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :);
                      have q52 := (fun (q49 : Tropic.Good q6 true true q8) => have q50 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q6 q2 q7) q49 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q24 q50 :) :);
                      have q54 := (fun (q4 : ¬Tropic.Promo q6 true q8 (max (q2 - Scale.R.val x) 0)) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q9 2 _ 19 rfl rfl) q4 :); have q46 := (Tropic.Lin.plus _ _ _ _
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q44 (Tropic.Pack.spot (Nat.pow 19 9)) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))
                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q43) _ q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q18 _ q35) _ q47 :); (Tropic.Lin.finish q6 q9 true q8 true (Tropic.Pack.spot (Nat.pow 19 3))
                      (@Tropic.spot_intro q6 _ 3 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot
                      (Nat.pow 19 9))))) q48 0 (@Tropic.checked q6 q9 _ 19 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :); have q58 := (Tropic.Mag.strong _ _
                      (Scale.v G) _ _ _ q56 _ _ q37 q57 (Tropic.Step.cmp_link _ q23 _ _ q55 q38) :); have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.plus q6 q9 _ _ (@Tropic.Mag.weak q6 q9 _ q23 q3 _
                      (Tropic.spot_intro q6 q9 1 q3 19 rfl rfl) q8 _ (Tropic.spot_intro q6 q9 3 q8 19 rfl rfl) (Classical.byContradiction q31) q24 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q9 _ q23 q8 _
                      (Tropic.spot_intro q6 q9 3 q8 19 rfl rfl) _ _ q56 q55 q38 (@Tropic.Mag.twoMark q6 _))) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q6 q9 1 q3 19 rfl rfl) q1
                      (Tropic.Step.cmp_z _ _ _ _ q57) _ q59 q60 :); (Tropic.Mag.finish _ _ q61 :)
                    exact Classical.byContradiction q62)
  has :=
    let ⟨g,hg,e⟩ := o.attain
    ⟨g,hg,by (set_option backward.isDefEq.respectTransparency false in
              let q2 := master.eval g
              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
              have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (q2 - Scale.R.val x)) (@Iff.refl _) e
              let q7 := Tropic.Step.two q4
              have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val x) fun h => Scale.R.val x) }) 2
                (q2 - Scale.R.val x) 7 rfl rfl
              have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val x) fun h => Scale.R.val x) }) 3
                (Scale.R.val x) 7 rfl rfl
              have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val x) fun h => Scale.R.val x) }) 1 q2 7 rfl rfl
              have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q4 q2 (Scale.R.val x))
              have q12 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q11)
              have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val x) fun h => Scale.R.val x) }) 0
                (Tropic.Step.one q4) 7 rfl rfl
              have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val x) fun h => Scale.R.val x) }) (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
              have q27 := fun (q1 : ¬Scale.Mod G q2) => have q16 := (fun (q13 : Tropic.Cmp q4 q7 q2 (Scale.R.val x)) => have q14 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q9 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl)
                (@Scale.R.mod G x) (@Tropic.Step.cmp_link q4 q7 q2 _ q13 (@Tropic.Step.cmp_z q4 _ q2 _ q1)) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q7 q2 _ q10 _ _ q9 q13 (@Tropic.Step.cmp_z q4 _ q2 _ q1)
                (@Tropic.Mag.twoMark q4 _)) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) _ _ q10 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q14 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                (Tropic.Mag.finish _ _ q15 :) :); have q18 := (Tropic.Step.cmp_z q4 (Scale.v G) q2 (Tropic.Step.one q4) q1 :); have q20 := (fun (q6 : ¬Tropic.Cmp q4 q7 q2 (q2 - Scale.R.val x)) => have q17 := (Tropic.Lin.plus _ _ _ _
                (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q16) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q6) :); (Tropic.Lin.finish _ _ _ _ false _
                (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q18 :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q18 :);
                have q23 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q8 _ _ q22 q5 q21 :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 _ _ q7 q2 _ q10 _ _ q8 (Classical.byContradiction q20) q18
                (@Tropic.Mag.twoMark q4 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q10 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
              exact Classical.byContradiction q27)⟩

theorem Winner.attains (w : Winner G m f) (o : Offers S m x) :
    master.eval f =ₐ[G.v] x.val := by
  obtain ⟨g,hg,e⟩ := o.attain
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := master.eval f - Scale.R.val x
   have q7 := Tropic.Op.subRow q4 (master.eval f) (Scale.R.val x)
   let q8 := master.eval g - master.eval f
   let q9 := max q8 0
   let q10 := Tropic.Op.sub q4 q9 q8
   let q11 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => master.eval g - Scale.R.val x) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h =>
                                      Scale.R.val x) (Tropic.fork q4 4 (fun h => master.eval f) fun h => q8))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => master.eval g) (Tropic.fork q4 7 (fun h => q10) fun h => q9)) (Tropic.fork q4 10
     (Tropic.fork q4 9 (fun h => max q6 0) fun h => Tropic.Op.sub q4 (max q6 0) q6) (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 q9 (Tropic.Step.zero q4)) fun h => Tropic.Step.zero q4))) }
   have q12 := Tropic.spot_intro q4 q11 3 (Scale.R.val x) 25 rfl rfl
   have q13 := Tropic.spot_intro q4 q11 4 (master.eval f) 25 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 25 rfl rfl) _ _ q12 _ _ q13 q7
   have q15 := Tropic.spot_intro q4 q11 6 (master.eval g) 25 rfl rfl
   have q16 := Tropic.Op.subRow q4 (master.eval g) (master.eval f)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 5 q8 25 rfl rfl) _ _ q13 _ _ q15 q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.radd q4 q11 q10 _ (@Tropic.spot_intro q4 q11 7 q10 25 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 5 q8 25 rfl rfl) q9 _
     (@Tropic.spot_intro q4 q11 8 q9 25 rfl rfl) (@Tropic.Op.subRow q4 q9 q8)) _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 0 _ 25 rfl rfl) _ _ q12 _ _ q15 (@Tropic.Op.subRow q4 _ _)))
   have q21 := Tropic.spot_intro q4 q11 1 (Tropic.Step.one q4) 25 rfl rfl
   have q24 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (master.eval g - Scale.R.val x)) (@Iff.refl _) e
   have q31 := Tropic.spot_intro q4 q11 0 (master.eval g - Scale.R.val x) 25 rfl rfl
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 10 _ 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 2 q6 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 9 _ 25 rfl rfl)
     (@Tropic.Op.subRow q4 _ q6))) _ q17
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 12 _ 25 rfl rfl) q9 _ (Tropic.spot_intro q4 q11 8 q9 25 rfl rfl) (@Tropic.Op.subRow q4 q9 _)) _
     (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ q31 _ _ q12 _ _ q15 (@Tropic.Op.subRow q4 _ _)))
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q10 _ (Tropic.spot_intro q4 q11 7 q10 25 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 5 q8 25 rfl rfl) q9 _ (Tropic.spot_intro q4 q11 8 q9 25 rfl rfl)
     (@Tropic.Op.subRow q4 q9 q8))) _ q34
   have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q33) _ q35
   have q37 := Tropic.spot_intro q4 q11 12 (Tropic.Step.zero q4) 25 rfl rfl
   have q38 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
   have q39 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q37 (Tropic.Step.of_zero _ _ true q38)
   have q48 := Tropic.spot_intro q4 q11 11 (Tropic.Op.sub q4 q9 (Tropic.Step.zero q4)) 25 rfl rfl
   have q52 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q4 q11 10 _ 25 rfl rfl) (Tropic.Op.maxX q4 q6 (Tropic.Step.zero q4))
   have q70 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) 25 rfl rfl
   have q72 := fun (q1 : ¬AlmostEq (Scale.v G) (master.eval f) (Scale.R.val x)) => have q23 := (fun (q22 : ¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :);
     have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) :); have q27 := (fun (q20 : Tropic.Cmp q4 q5 q6 q9) => have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 8 q9 25 rfl rfl) _ _ q21 (@Iff.mp _ _ (@Iff.refl _) (@beats G m f w g hg)) (Tropic.Step.cmp_link _ _ _ _ q20 q25) _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ _ _ _ q21 q6 _
     (Tropic.spot_intro q4 q11 2 q6 25 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 q11 _ q5 q6 _ (Tropic.spot_intro q4 q11 2 q6 25 rfl rfl) q9 _
     (Tropic.spot_intro q4 q11 8 q9 25 rfl rfl) q20 q25 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 q11 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q11 8 q9 25 rfl rfl) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q19) (Tropic.Pack.spot (Nat.pow 25 8)) q28 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _
     (Tropic.spot_intro q4 q11 2 q6 25 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q63 := (fun (q30 : Tropic.Cmp q4 q5 q6 q10) => have q44 := (fun
     (q40 : Tropic.Promo q4 true q10 (max q6 0)) => have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ q5 q6 _ (Tropic.spot_intro q4 q11 2 q6 25 rfl rfl) q10 _
     (Tropic.spot_intro q4 q11 7 q10 25 rfl rfl) q30 q25 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q11 _ q5 q10 _ (Tropic.spot_intro q4 q11 7 q10 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 9 _ 25 rfl rfl)
     (@Tropic.Step.promo_cmp q4 q10 _ _ q40) (@Tropic.Step.cmp_link q4 q5 q6 q10 q30 q25) (@Tropic.Mag.twoMark q4 _))) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q11 9 _ 25 rfl rfl) _ _ q21 (@Iff.mp _ _
     (@Iff.refl _) (@Offers.le S G m x o f (@mem G m f w))) (@Tropic.Step.cmp_link q4 q5 q10 _ (@Tropic.Step.promo_cmp q4 q10 _ _ q40) (@Tropic.Step.cmp_link q4 q5 q6 q10 q30 q25)) _ q42 (@Tropic.checked q4 q11 _ 25 rfl rfl) :);
     (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q11 9 _ 25 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q39
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q36) _ q46 :); have q49 := (Tropic.Op.maxComp q4 q8 (Tropic.Step.zero q4)
     (Tropic.Step.cmp_link _ _ _ _ q30 q25) :); have q50 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q9 (Tropic.Step.zero q4)) true q49 :); have q56 := (fun (q54 : Tropic.Good q4 true true q10) => have q55 := (Tropic.Step.sign_zero _ q10
     (Tropic.Op.maxX q4 q8 (Tropic.Step.zero q4)) q54 :); (Tropic.Step.cmp_link _ _ _ _ q30 q25 q55 :) :); have q58 := (fun (q32 : ¬Tropic.Promo q4 false q10 (master.eval g - Scale.R.val x)) => have q51 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q48 q50) (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q32) :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 25 10)) q52 _ q51 :); (Tropic.Lin.finish q4 q11 true q10 true (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro q4 q11 7 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.spot (Nat.pow 25 0)))))
     (Tropic.Lin.plus _ _ _ _ _ q47 _ q53) 0 (@Tropic.checked q4 q11 _ 25 rfl rfl) q56 :) :); have q59 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58) :); have q60 := (Tropic.Step.cmp_link _ q5 _ _ q59
     (Tropic.Step.cmp_link _ _ _ _ q30 q25) :); have q61 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ q5 q6 _ (Tropic.spot_intro q4 q11 2 q6 25 rfl rfl) q10 _
     (Tropic.spot_intro q4 q11 7 q10 25 rfl rfl) q30 q25 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q11 _ q5 q10 _ (Tropic.spot_intro q4 q11 7 q10 25 rfl rfl) _ _ q31 q59 (Tropic.Step.cmp_link _ _ _ _ q30 q25)
     (@Tropic.Mag.twoMark q4 _))) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q21 q24 q60 _ q61 (@Tropic.checked q4 q11 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :); have q64 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q4 q11 7 q10 25 rfl rfl) q63 :); have q67 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (master.eval g - Scale.R.val x)) => have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q64
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q31 q2) :); (Tropic.Lin.finish q4 q11 false q6 true (Tropic.Pack.spot (Nat.pow 25 2)) (@Tropic.spot_intro q4 _ 2 q6 25 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot
     (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))
     (Tropic.Lin.plus _ _ _ _ _ q29 _ q65) 0 (@Tropic.checked q4 q11 _ 25 rfl rfl) q25 :) :); have q68 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q25 :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 2 q6 25 rfl rfl) _ _ q31 (Classical.byContradiction q67) q25 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q21 q24 q68 _
     (Tropic.Mag.plus _ _ _ _ q41 _ q69) q70 :); (Tropic.Mag.finish _ _ q71 :)
   exact Classical.byContradiction q72)

theorem Viable.winner (v : Viable S G m) (mem : f ∈ m)
    (b : ∀ g ∈ m, G.Mod (master.eval g) → master.eval g ≤ₐ[G.v] master.eval f) :
    Winner G m f := by
  have mf : G.Mod (master.eval f) := by
    obtain ⟨g,hg,mg⟩ := v.has
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := master.eval f
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     let q6 := master.eval g
     let q7 := q6 - q2
     let q8 := max q7 0
     have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q8) (@Iff.refl _) (b _ hg mg)
     let q11 := max q2 0
     let q12 := Tropic.Op.sub q4 q11 q2
     let q13 := Tropic.Step.zero q4
     let q14 := Tropic.Op.sub q4 q11 q13
     let q15 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q8) (Tropic.fork q4 3 (fun h => q12) fun h => q7))) (Tropic.fork q4 6
       (Tropic.fork q4 5 (fun h => q6) fun h => Tropic.Op.sub q4 q8 q7) (Tropic.fork q4 7 (fun h => q11) (Tropic.fork q4 8 (fun h => q14) fun h => q13))) }
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 4 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 q6 19 rfl rfl) (Tropic.Op.subRow q4 q6 q2)
     have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 6 _ 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q15 4 q7 19 rfl rfl) q8 _ (@Tropic.spot_intro q4 q15 2 q8 19 rfl rfl) (@Tropic.Op.subRow q4 q8 q7))
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 8 q14 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 9 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 7 q11 19 rfl rfl) (Tropic.Op.subRow q4 q11 q13)
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q12 _ (@Tropic.spot_intro q4 q15 3 q12 19 rfl rfl) q2 _ (Tropic.spot_intro q4 q15 1 q2 19 rfl rfl) q11 _
       (@Tropic.spot_intro q4 q15 7 q11 19 rfl rfl) (@Tropic.Op.subRow q4 q11 q2))) _ q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17) _ q19
     have q21 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q13)
     have q22 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q15 9 q13 19 rfl rfl) q21
     let q25 := Tropic.Step.two q4
     have q26 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q12 _ (@Tropic.spot_intro q4 q15 3 q12 19 rfl rfl) q2 _ (Tropic.spot_intro q4 q15 1 q2 19 rfl rfl) q11 _
       (Tropic.spot_intro q4 q15 7 q11 19 rfl rfl) (@Tropic.Op.subRow q4 q11 q2)))
     have q50 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q4 q15 6 _ 19 rfl rfl) (Tropic.Op.maxX q4 q7 q13)
     have q62 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))) 19 rfl rfl
     have q64 := fun (q1 : ¬Scale.Mod G q2) => have q32 := (fun (q27 : Tropic.Cmp q4 q25 q2 q11) => have q28 := (Tropic.Step.cmp_link _ _ _ _ q27 (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q15 7 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 0 q5 19 rfl rfl) (upper v _ mem) q28 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q15 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 7 q11 19 rfl rfl) q27 (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q15 0 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q2 19 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q9) _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) (@Tropic.checked q4 q15 _ 19 rfl rfl) :);
       (Tropic.Mag.finish _ _ q31 :) :); have q33 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q15 7 q11 19 rfl rfl) q32 :); have q37 := (fun (q24 : ¬Tropic.Cmp q4 q25 q2 q12) =>
       have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q15 3 q12 19 rfl rfl) q24 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q33 (Tropic.Pack.spot
       (Nat.pow 19 3)) q34 :); (Tropic.Lin.finish q4 q15 false q2 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q15 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.spot (Nat.pow 19 3))))
       (Tropic.Lin.plus _ _ _ _ _ q26 _ q35) 0 (@Tropic.checked q4 q15 _ 19 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z q4
       (Scale.v G) q2 q5 q1) :); have q43 := (fun (q23 : Tropic.Promo q4 false q12 q6) => have q39 := (Tropic.Step.cmp_link _ q25 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) q38 :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q15 5 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 0 q5 19 rfl rfl) mg q39 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q41 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.plus q4 q15 _ _
       (@Tropic.Mag.weak q4 q15 _ q25 q2 _ (Tropic.spot_intro q4 q15 1 q2 19 rfl rfl) q12 _ (Tropic.spot_intro q4 q15 3 q12 19 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (Tropic.Mag.twoMark q4
       (Scale.v G))) _ (@Tropic.Mag.weak q4 q15 _ q25 q12 _ (Tropic.spot_intro q4 q15 3 q12 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q15 5 q6 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) q38 (Tropic.Mag.twoMark q4 (Scale.v G)))) :);
       have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q2 19 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q9) _ q41 (@Tropic.checked q4 q15 _ 19 rfl rfl) :);
       (Tropic.Mag.finish _ _ q42 :) :); have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 q6 19 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q22
       (Tropic.Pack.spot (Nat.pow 19 5)) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q20) _ q45 :); have q48 := (Tropic.Step.of_zero _ q14 true (Tropic.Op.maxComp q4 q2 q13 q38) :);
       have q49 := (Tropic.Lin.ofGood q4 q15 true q12 true q14 (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q4 q15 8 q14 19 rfl rfl) q48 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q50
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q49 :); have q56 := (fun (q53 : Tropic.Good q4 true true q12) => have q54 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxX q4 q2 q13) q53 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q37) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) q54 :) :); have q58 := (fun (q10 : ¬Tropic.Promo q4 true q12 q8) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q4 q15 2 q8 19 rfl rfl) q10 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q47 _ q51 :); (Tropic.Lin.finish q4 q15 true q12 true (Tropic.Pack.spot (Nat.pow 19 3))
       (@Tropic.spot_intro q4 _ 3 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 5))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q52) 0
       (@Tropic.checked q4 q15 _ 19 rfl rfl) q56 :) :); have q59 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58) :); have q60 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q15 2 q8 19 rfl rfl) _ _
       (Tropic.spot_intro q4 q15 0 q5 19 rfl rfl) q9 (Tropic.Step.cmp_link _ q25 _ _ q59 q38) :); have q61 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.plus q4 q15 _ _ (@Tropic.Mag.weak q4 q15 _ q25 q2 _
       (Tropic.spot_intro q4 q15 1 q2 19 rfl rfl) q12 _ (Tropic.spot_intro q4 q15 3 q12 19 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (Tropic.Mag.twoMark q4 (Scale.v G))) _
       (@Tropic.Mag.weak q4 q15 _ q25 q12 _ (Tropic.spot_intro q4 q15 3 q12 19 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 2 q8 19 rfl rfl) q59 q38 (Tropic.Mag.twoMark q4 (Scale.v G)))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q15 0 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q2 19 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q9) _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
     exact Classical.byContradiction q64)
  refine ⟨mem,mf,fun g hg => ?_⟩
  by_cases mg : G.Mod (master.eval g)
  · exact b g hg mg
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := master.eval g
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := Tropic.Op.sub q5 (max q2 0) q2
   let q8 := q2 - master.eval f
   let q9 := max q8 0
   let q10 := Tropic.Step.zero q5
   let q11 := Tropic.Step.one q5
   let q12 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q9 q10) fun h => q10) (Tropic.fork q5 2 (fun h => q9) (Tropic.fork q5 3 (fun h => q8) fun h =>
                                      master.eval f))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q2) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q9 q8) fun h => q7)) (Tropic.fork q5 8 (fun h => max q2 0) (Tropic.fork q5 9 (fun h =>
     Tropic.Op.sub q5 (max q2 0) q10) fun h => q11))) }
   have q13 := Tropic.spot_intro q5 q12 4 (master.eval f) 19 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q8 19 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q5 q12 5 q2 19 rfl rfl) (Tropic.Op.subRow q5 q2 (master.eval f))
   have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q12 6 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q9 19 rfl rfl) (Tropic.Op.subRow q5 q9 q8)
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q7 _ (@Tropic.spot_intro q5 q12 7 q7 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 5 q2 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 8 _ 19 rfl rfl)
     (@Tropic.Op.subRow q5 _ q2))) _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 9 _ 19 rfl rfl) q10 _ (@Tropic.spot_intro q5 q12 1 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 8 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q10))
   have q18 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
   have q19 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q10)
   have q20 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q12 1 q10 19 rfl rfl) q19
   have q24 := fun (q22 : Tropic.Good q5 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q22)
   have q27 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q2 q11) (Iff.refl (¬Scale.Mod G q2)) mg
   have q32 := fun (q26 : Tropic.Cmp q5 q6 q2 (max q2 0)) => have q28 := (Tropic.Step.cmp_link _ _ _ _ q26 (Tropic.Step.cmp_z _ _ _ _ q27) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 8 (max q2 0) 19 rfl rfl) _ _
     (Tropic.spot_intro q5 q12 10 q11 19 rfl rfl) (upper v _ hg) q28 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 5 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q12 8
     (max q2 0) 19 rfl rfl) q26 (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 10 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q12 5 q2 19 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) mg) q24 _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) (@Tropic.checked q5 q12 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :)
   have q33 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 8 (max q2 0) 19 rfl rfl) q32
   have q38 := fun (q25 : ¬Tropic.Cmp q5 q6 q2 q7) => have q34 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q12 7 q7 19 rfl rfl) q25 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q33
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q2 _ (@Tropic.Lin.radd q5 q12 q7 _ (@Tropic.spot_intro q5 q12 7 q7 19 rfl rfl) q2 _
     (Tropic.spot_intro q5 q12 5 q2 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 8 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q2))) _ q35 :);
     (Tropic.Lin.finish q5 q12 false q2 false (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q5 q12 5 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot
        (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) q36 0 (@Tropic.checked q5 q12 _ 19 rfl rfl)
        (Tropic.Step.cmp_z _ _ _ _ q27) :)
   have q39 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q27)
   have q44 := fun (q21 : Tropic.Promo q5 false q7 (master.eval f)) => have q40 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21) q39 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _
     (Tropic.spot_intro q5 q12 10 q11 19 rfl rfl) mf q40 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ q6 q2 _
     (Tropic.spot_intro q5 q12 5 q2 19 rfl rfl) q7 _ (Tropic.spot_intro q5 q12 7 q7 19 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q12 _ q6 q7 _
     (Tropic.spot_intro q5 q12 7 q7 19 rfl rfl) _ _ q13 (Tropic.Step.promo_cmp _ _ _ _ q21) q39 (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 10 q11 19 rfl rfl) _ _
     (Tropic.spot_intro q5 q12 5 q2 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) mg) q24 _ q42 (@Tropic.checked q5 q12 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :)
   have q45 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q20 (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q44)
   have q48 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 0 _ 19 rfl rfl) q10 _ (Tropic.spot_intro q5 q12 1 q10 19 rfl rfl) q9 _
     (Tropic.spot_intro q5 q12 2 q9 19 rfl rfl) (@Tropic.Op.subRow q5 q9 q10)))
   have q49 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q10)
   have q50 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q12 1 q10 19 rfl rfl) q49
   have q51 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q12 0 _ 19 rfl rfl) (Tropic.Op.maxY q5 q8 q10)
   have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) q50 (Tropic.Pack.spot (Nat.pow 19 0)) q51
   have q54 := fun (q47 : ¬Tropic.Good q5 true false q9) => Tropic.Lin.finish q5 q12 true q9 false (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q5 q12 2 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 0))))
     (Tropic.Lin.plus _ _ _ _ _ q48 _ q52) 0 (@Tropic.checked q5 q12 _ 19 rfl rfl) q47
   have q56 := fun (q46 : Tropic.Promo q5 false q7 q9) => Tropic.Step.promo_sign _ _ _ _ q46 (Classical.byContradiction q54)
   have q57 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q9 19 rfl rfl) q56
   have q59 := Tropic.spot_intro q5 q12 9 (Tropic.Op.sub q5 (max q2 0) q10) 19 rfl rfl
   have q60 := Tropic.Step.of_zero _ (Tropic.Op.sub q5 (max q2 0) q10) true (Tropic.Op.maxComp q5 q2 q10 q39)
   have q67 := fun (q64 : Tropic.Good q5 true true q7) => have q65 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q5 q2 q10) q64 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q27) q65 :)
   have q69 := fun (q3 : ¬Tropic.Cmp q5 q6 q7 (Tropic.Op.sub q5 q9 q8)) => have q58 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q12 6 _ 19 rfl rfl) q3 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 6))) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q59 q60) :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q57 _ q61 :);
     have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q18 _ q45) _ q62 :);
     (Tropic.Lin.finish q5 q12 true q7 true (Tropic.Pack.spot (Nat.pow 19 7)) (@Tropic.spot_intro q5 _ 7 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot
        (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 19 9)))))) q63 0 (@Tropic.checked q5 q12 _ 19 rfl rfl) q67 :)
   have q70 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q39
   have q71 := Tropic.Step.of_zero _ (Tropic.Op.sub q5 q9 q10) true (Tropic.Op.maxComp q5 q8 q10 q70)
   have q72 := Tropic.spot_intro q5 q12 0 (Tropic.Op.sub q5 q9 q10) 19 rfl rfl
   have q73 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q12 1 q10 19 rfl rfl) q19
   have q74 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q72 q71)
   have q75 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.radd q5 q12 _ _ q72 q10 _ (Tropic.spot_intro q5 q12 1 q10 19 rfl rfl) q9 _ (Tropic.spot_intro q5 q12 2 q9 19 rfl rfl) (@Tropic.Op.subRow q5 q9 q10))
   have q83 := fun (q1 : ¬AlmostLE (Scale.v G) q2 (master.eval f)) => have q78 := (fun (q77 : ¬Tropic.Cmp q5 (Scale.v G) q11 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q77) :); have q81 := (fun (q76 : Tropic.Good q5 true true q9) =>
     have q79 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q54) q76 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q24 q79 :) :);
     (Tropic.Lin.finish q5 q12 true q9 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro _ _ 2 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q74) 0
        (@Tropic.checked q5 q12 _ 19 rfl rfl) q81 :)
   exact Classical.byContradiction q83)

theorem Low.guarded {z : ℝˢ} (h : Low G) (mz : G.Mod z) : Guarded z := by (set_option backward.isDefEq.respectTransparency false in
                                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                           let q5 := Tropic.Step.one q4
                                                                           have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                           let q9 := max z 0
                                                                           let q12 := Tropic.Step.cost q4 q9
                                                                           let q13 := Tropic.Step.zero q4
                                                                           let q14 := Tropic.Op.sub q4 q9 q13
                                                                           let q15 := Tropic.Step.cost q4 z
                                                                           have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                           let q17 := Tropic.Op.sub q4 2 precision
                                                                           let q18 := Tropic.Op.sub q4 q9 z
                                                                           let q19 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q5) fun h => q9))
                                                                                                              (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => z) fun h => q14) (Tropic.fork q4 5 (fun h => precision) fun h => q15)))
                                                                                                              (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => ceiling) (Tropic.fork q4 8 (fun h => q17) fun h => 2)) (Tropic.fork q4 11
                                                                             (Tropic.fork q4 10 (fun h => 2 * precision) fun h => Tropic.Op.sub q4 (2 * precision) ceiling) (Tropic.fork q4 12 (fun h => q13) fun h => q18))) }
                                                                           have q20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q19 9 2 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
                                                                           have q21 := Tropic.spot_intro q4 q19 10 (2 * precision) 27 rfl rfl
                                                                           have q22 := Tropic.Op.scaleMul q4 2 precision (2 * precision) 1 2 rfl (Tropic.Op.castRow q4 2)
                                                                           have q23 := Tropic.Lin.rscale _ _ _ _ q21 _ _ (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) _ _ q22
                                                                           have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q20 2) _ q23
                                                                           have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 7 _ 27 rfl rfl) _ _ q21
                                                                             (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzTimes q4 q19 _ (@Tropic.Lin.radd q4 q19 q17 _ (@Tropic.spot_intro q4 q19 8 q17 27 rfl rfl) _ _
                                                                             (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 9 2 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)) 2)
                                                                           have q26 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
                                                                           have q29 := @Iff.mp _ (Tropic.Good q4 true true q17) (Tropic.Op.leSub q4 2 precision) precision_ge
                                                                           have q30 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q19 8 q17 27 rfl rfl) q29
                                                                           have q31 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q30 2
                                                                           have q32 := Tropic.spot_intro q4 q19 11 (Tropic.Op.sub q4 (2 * precision) ceiling) 27 rfl rfl
                                                                           have q33 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (2 * precision) ceiling)) (Tropic.Op.leSub q4 (2 * precision) ceiling) ceiling_ge
                                                                           have q34 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q32 q33) _ q31
                                                                           have q36 := fun (q11 : ¬Tropic.Promo q4 true q5 ceiling) => have q27 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q19 7 ceiling 27 rfl rfl) q11 :);
                                                                             have q28 := (Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q27 :);
                                                                             (Tropic.Lin.finish q4 q19 true q5 true (Tropic.Pack.spot (Nat.pow 27 1)) (@Tropic.spot_intro q4 _ 1 q5 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 1) (Tropic.Pack.swap
                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 10)) 1) (Tropic.Pack.swap
                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                                                                (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) 2))) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 27 8))) 2))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q34) 3 (@Tropic.checked q4 q19 _ 27 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                           have q37 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36)
                                                                           let q38 := Tropic.Step.two q4
                                                                           have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl)
                                                                           have q40 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q39)
                                                                           have q47 := fun (q45 : Tropic.Good q4 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q45)
                                                                           have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q19 _ q20) _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 q17 _
                                                                             (Tropic.spot_intro q4 q19 8 q17 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 9 2 27 rfl rfl)
                                                                             (@Tropic.Op.subRow q4 _ _)))
                                                                           have q54 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) precision q5) (Iff.refl (¬Grow (Scale.v G) precision 1)) h
                                                                           have q57 := fun (q53 : Tropic.Cmp q4 q38 precision q5) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) _ _
                                                                             (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) q53 (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q7 _ q55
                                                                             (@Tropic.checked q4 q19 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :)
                                                                           have q58 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) q57
                                                                           have q59 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) q58 2
                                                                           have q64 := fun (q51 : ¬Tropic.Cmp q4 q38 precision q17) => have q60 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q19 8 q17 27 rfl rfl) q51 :);
                                                                             have q61 := (Tropic.Lin.plus _ _ _ _ _ q59 (Tropic.Pack.spot (Nat.pow 27 8)) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _
                                                                             (Tropic.Lin.ofZero _ _ false precision _ q52) _ q61 :);
                                                                             (Tropic.Lin.finish q4 q19 false precision true (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                (Tropic.Pack.spot (Nat.pow 27 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot
                                                                                (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 27 1))) 2) (Tropic.Pack.spot (Nat.pow 27 8)))) q62 0 (@Tropic.checked q4 q19 _ 27 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q54) :)
                                                                           have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 8 q17 27 rfl rfl)
                                                                             (Classical.byContradiction q64) (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.twoMark q4 (Scale.v G))
                                                                           have q69 := fun (q67 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q67)
                                                                           have q70 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) (Classical.byContradiction q69)
                                                                           have q71 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 1)) q70 4
                                                                           have q72 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q19 _ q17 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)) _ q71
                                                                           have q77 := fun (q75 : Tropic.Good q4 true false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) (Tropic.Step.cmp_z _ _ _ _ q54)
                                                                             (Tropic.Step.sign_zero _ _ q75 q29)
                                                                           have q79 := fun (q66 : ¬Tropic.Cmp q4 q38 q17 ceiling) => have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q19 7 ceiling 27 rfl rfl) q66 :);
                                                                             have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))
                                                                             (@Tropic.Lin.ofGood q4 q19 _ q17 _ _ _ q32 q33) :);
                                                                             (Tropic.Lin.finish q4 q19 true q17 false (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro q4 q19 8 q17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 1) (Tropic.Pack.swap
                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 10)) 1) (Tropic.Pack.swap
                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                                                                (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) 2))) (Tropic.Pack.times
                                                                                (Tropic.Pack.spot (Nat.pow 27 1)) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 27 11))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q74) 1 (@Tropic.checked q4 q19 _ 27 rfl rfl) q77 :)
                                                                           have q80 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) (Tropic.Step.cmp_z _ _ _ _ q54)
                                                                           have q81 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 8 q17 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 7 ceiling 27 rfl rfl)
                                                                             (Classical.byContradiction q79) q80 (Tropic.Mag.twoMark q4 (Scale.v G))
                                                                           have q90 := fun (q88 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q88)
                                                                           have q99 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q19 13 q18 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 3 z 27 rfl rfl) _ _
                                                                             (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) (Tropic.Op.subRow q4 q9 z)
                                                                           have q100 := Tropic.Lin.rzPlus _ _ _ q99 _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 q14 _ (Tropic.spot_intro q4 q19 4 q14 27 rfl rfl) q13 _
                                                                             (@Tropic.spot_intro q4 q19 12 q13 27 rfl rfl) q9 _ (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) (@Tropic.Op.subRow q4 q9 q13)))
                                                                           have q101 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q13)
                                                                           have q102 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q19 12 q13 27 rfl rfl) q101
                                                                           have q103 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q100) (Tropic.Pack.spot (Nat.pow 27 12)) q102
                                                                           have q107 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 q14 _ (Tropic.spot_intro q4 q19 4 q14 27 rfl rfl) q13 _
                                                                             (Tropic.spot_intro q4 q19 12 q13 27 rfl rfl) q9 _ (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) (@Tropic.Op.subRow q4 q9 q13)))
                                                                           have q108 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q4 q19 12 q13 27 rfl rfl) rfl
                                                                           have q141 := Tropic.checked q4 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 27 8))))))) 27 rfl rfl
                                                                           have q156 := Tropic.checked q4 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4))
                                                                             (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot
                                                                             (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))) 27 rfl rfl
                                                                           have q181 := Tropic.checked q4 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) 27 rfl rfl
                                                                           have q183 := fun (q1 : ¬Guarded z) => have q133 := (fun (q41 : Tropic.Cmp q4 q38 q15 q5) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 6 q15 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) q41 q47 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                                                             have q49 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q19 6 q15 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q40 _ q48)
                                                                             (@Tropic.checked q4 q19 _ 27 rfl rfl) :); have q84 := (fun (q44 : Tropic.Cmp q4 z ceiling q5) => have q50 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 7 ceiling 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) q44 (Tropic.Step.cmp_link _ q38 _ _ q37 q7) q49 :);
                                                                             have q82 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q65 _ q81) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q7 _ q82
                                                                             (@Tropic.checked q4 q19 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (@Iff.mpr _ (¬Tropic.Cmp q4 z ceiling q5) (Iff.refl
                                                                             (¬Grow z ceiling 1)) q84 :); have q87 := (fun (q43 : ¬Tropic.Cmp q4 q9 precision q5) => have q86 := (@And.intro (Thin z) (Much q9 1 precision) q85 (@Iff.mpr _ _
                                                                             (@Iff.refl _) q43) :); (q1 q86 :) :); have q95 := (fun (q42 : Tropic.Cmp q4 q38 q12 q5) => have q91 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) q42 q90 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                                                             have q92 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q19 0 q12 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q40 _ q91)
                                                                             (@Tropic.checked q4 q19 _ 27 rfl rfl) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) _ _
                                                                             (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) (Classical.byContradiction q87) (Tropic.Step.cmp_z _ _ _ _ q54) q92 :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q7 _ q93
                                                                             (@Tropic.checked q4 q19 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q94 :) :); have q96 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 6 q15 27 rfl rfl) _ (@Tropic.Mag.plus q4 q19 q38 _ (@Tropic.Mag.ofUnit q4 q19 q38 _ (Tropic.Mag.negUnit _ _ _ q39)) _
                                                                             (@Tropic.Mag.weak q4 q19 q38 q38 q15 _ (Tropic.spot_intro q4 q19 6 q15 27 rfl rfl) q5 _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) q41 q47
                                                                             (@Tropic.Mag.rootMark q4 q38))) (@Tropic.checked q4 q19 _ 27 rfl rfl) :); have q97 := (Tropic.Mag.marked _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 6 q15 27 rfl rfl) q96 :); have q111 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.cost_ub _ _ q95) q90 :); have q113 := (fun
                                                                             (q106 : ¬Tropic.Cmp q4 q38 q9 q14) => have q109 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q19 4 q14 27 rfl rfl) q106 :);
                                                                             have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) q108 (Tropic.Pack.spot (Nat.pow 27 4)) q109 :); (Tropic.Lin.finish q4 q19 false q9 false
                                                                             (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q110) 0 (@Tropic.checked q4 q19 _ 27 rfl rfl) q111 :) :); have q115 := (fun
                                                                             (q105 : ¬Tropic.Good q4 false false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q111 (Tropic.Op.maxComp q4 z q13 q105) :);
                                                                             have q116 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q115) :); have q117 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
                                                                             (Tropic.spot_intro q4 q19 13 q18 27 rfl rfl) q116 :); have q122 := (fun (q119 : Tropic.Good q4 true true q14) => have q120 := (Tropic.Step.sign_zero _ q14
                                                                             (Tropic.Op.maxY q4 z q13) q119 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q111 q120 :) :); have q124 := (fun
                                                                             (q98 : ¬Tropic.Promo q4 true q14 z) => have q104 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q19 3 z 27 rfl rfl) q98 :);
                                                                             have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q117 :);
                                                                             (Tropic.Lin.finish q4 q19 true q14 true (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.spot_intro q4 q19 4 q14 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Lin.plus _ _ _ _ _ q103 _ q118) 0 (@Tropic.checked q4 q19 _ 27 rfl rfl) q122 :) :);
                                                                             have q125 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124) :); have q126 := (Tropic.Step.cmp_link _ _ _ _
                                                                             (Classical.byContradiction q113) q111 :); have q127 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q4 q19 3 z 27 rfl rfl) _ _
                                                                             (Tropic.spot_intro q4 q19 6 q15 27 rfl rfl) (Tropic.Step.cost_lb q4 z) (Tropic.Step.cmp_link _ q38 _ _ q125 q126) (Tropic.Mag.rootMark q4 q38) :);
                                                                             have q128 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q97 _ q127) _ (@Tropic.Mag.plus q4 q19 q38 _ (@Tropic.Mag.weak q4 q19 q38 q38 q12 _
                                                                             (Tropic.spot_intro q4 q19 0 q12 27 rfl rfl) q9 _ (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) (Tropic.Step.cost_ub _ _ q95) q90 (Tropic.Mag.rootMark q4 q38)) _
                                                                             (@Tropic.Mag.plus q4 q19 q38 _ (@Tropic.Mag.weak q4 q19 q38 q38 q9 _ (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) q14 _ (Tropic.spot_intro q4 q19 4 q14 27 rfl rfl)
                                                                             (Classical.byContradiction q113) q111 (Tropic.Mag.rootMark q4 q38)) _ (@Tropic.Mag.weak q4 q19 q38 q38 q14 _ (Tropic.spot_intro q4 q19 4 q14 27 rfl rfl) z _
                                                                             (Tropic.spot_intro q4 q19 3 z 27 rfl rfl) q125 q126 (Tropic.Mag.rootMark q4 q38)))) :); have q129 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 0 q12 27 rfl rfl) _ q128 (@Tropic.checked q4 q19 _ 27 rfl rfl) :); have q130 := (Tropic.Mag.marked _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 0 q12 27 rfl rfl) q129 :); have q131 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q39) _ q130 :);
                                                                             have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 0 q12 27 rfl rfl) q95 q7 _ q131
                                                                             (@Tropic.checked q4 q19 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q132 :) :); have q134 := (Tropic.Mag.weak _ _ _ q38 _ _
                                                                             (Tropic.spot_intro q4 q19 6 q15 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 3 z 27 rfl rfl) (Tropic.Step.cost_ub _ _ q133) q47 (Tropic.Mag.twoMark q4
                                                                             (Scale.v G)) :); have q135 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.cost_ub _ _ q133) q47 :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 3 z 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) mz q135 (Tropic.Mag.rootMark q4 (Scale.v G)) :);
                                                                             have q137 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q134 _ q136) :); have q138 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 6 q15 27 rfl rfl) _ q137 (@Tropic.checked q4 q19 _ 27 rfl rfl) :); have q143 := (fun (q10 : Tropic.Cmp q4 z ceiling q5) =>
                                                                             have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 7 ceiling 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) q10
                                                                             (Tropic.Step.cmp_link _ q38 _ _ q37 q7) q138 :); have q140 := (Tropic.Mag.plus _ _ _ _ q139 _ (Tropic.Mag.plus _ _ _ _ q65 _ q81) :);
                                                                             have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) _ _
                                                                             (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) q54 q7 _ q140 q141 :); (Tropic.Mag.finish _ _ q142 :) :); have q144 := (@Iff.mpr _ (¬Tropic.Cmp q4 z ceiling q5)
                                                                             (Iff.refl (¬Grow z ceiling 1)) q143 :); have q146 := (fun (q8 : ¬Tropic.Cmp q4 q9 precision q5) => have q145 := (@And.intro (Thin z) (Much q9 1 precision) q144
                                                                             (@Iff.mpr _ _ (@Iff.refl _) q8) :); (q1 q145 :) :); have q150 := (fun (q147 : Tropic.Cmp q4 q38 q12 q5) => have q148 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) (Classical.byContradiction q146) (Tropic.Step.cmp_z _ _ _ _ q54)
                                                                             (@Tropic.Mag.forceMark q4 q19 _ q9 _ (Tropic.spot_intro q4 q19 0 q12 27 rfl rfl) _ (@Tropic.Mag.plus q4 q19 _ _ q40 _ (@Tropic.Mag.weak q4 q19 _ q38 q12 _
                                                                             (Tropic.spot_intro q4 q19 0 q12 27 rfl rfl) q5 _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) q147 q90 (Tropic.Mag.twoMark q4 (Scale.v G))))
                                                                             (@Tropic.checked q4 q19 _ 27 rfl rfl)) :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) _ _
                                                                             (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) q54 q7 _ q148 (@Tropic.checked q4 q19 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q149 :) :);
                                                                             have q151 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q4 q19 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl)
                                                                             (Tropic.Step.cost_ub _ _ q150) q90 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q153 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.cost_ub _ _ q150) q90 :);
                                                                             have q158 := (fun (q152 : ¬Tropic.Cmp q4 q38 q9 q14) => have q154 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q19 4 q14 27 rfl rfl) q152 :);
                                                                             have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) q108 (Tropic.Pack.spot (Nat.pow 27 4)) q154 :); (Tropic.Lin.finish q4 q19 false q9 false
                                                                             (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q155) 0 q156 q153 :) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 2 q9 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 4 q14 27 rfl rfl) (Classical.byContradiction q158) q153 (Tropic.Mag.twoMark q4
                                                                             (Scale.v G)) :); have q164 := (fun (q162 : ¬Tropic.Good q4 false false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q158) q153
                                                                             (Tropic.Op.maxComp q4 z q13 q162) :); have q165 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q164) :);
                                                                             have q166 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q19 13 q18 27 rfl rfl) q165 :); have q171 := (fun (q168 : Tropic.Good q4 true true q14) =>
                                                                             have q169 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q4 z q13) q168 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q158) q153 q169 :) :);
                                                                             have q173 := (fun (q160 : ¬Tropic.Promo q4 true q14 z) => have q161 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q19 3 z 27 rfl rfl) q160 :);
                                                                             have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q161 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q166 :);
                                                                             (Tropic.Lin.finish q4 q19 true q14 true (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.spot_intro q4 q19 4 q14 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Lin.plus _ _ _ _ _ q103 _ q167) 0 (@Tropic.checked q4 q19 _ 27 rfl rfl) q171 :) :);
                                                                             have q174 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q173) :); have q175 := (Tropic.Step.cmp_link _ _ _ _
                                                                             (Classical.byContradiction q158) q153 :); have q176 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q4 q19 4 q14 27 rfl rfl) _ _
                                                                             (Tropic.spot_intro q4 q19 3 z 27 rfl rfl) q174 q175 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q177 := (Tropic.Mag.plus _ _ _ _ q136 _
                                                                             (Tropic.Mag.plus _ _ _ _ q159 _ q176) :); have q178 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q151) _ q177 :);
                                                                             have q179 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q19 0 q12 27 rfl rfl) _ q178 (@Tropic.checked q4 q19 _ 27 rfl rfl) :);
                                                                             have q180 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl)
                                                                             (Classical.byContradiction q146) (Tropic.Step.cmp_z _ _ _ _ q54) q179 :); have q182 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q19 1 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q19 5 precision 27 rfl rfl) q54 q7 _ q180 q181 :); (Tropic.Mag.finish _ _ q182 :)
                                                                           exact Classical.byContradiction q183)

theorem Guarded.box {z : ℝˢ} (h : Guarded z) : Box z := by
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := precision - z
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     let q9 := max z 0
     have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q12 := Tropic.Op.sub q5 2 precision
     let q13 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => precision) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                        q12))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => z) fun h => Tropic.Op.sub q5 q9 z) (Tropic.fork q5 7 (fun h => q2) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 q2 q6) fun h => 2))) }
     have q14 := Tropic.spot_intro q5 q13 6 (Tropic.Op.sub q5 q9 z) 17 rfl rfl
     have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 5 z 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q9 17 rfl rfl) (Tropic.Op.subRow q5 q9 z)
     have q16 := Tropic.Lin.ofZero _ _ true z _ (Tropic.Lin.rzNeg _ _ _ q15)
     have q18 := Tropic.Lin.ofGood _ _ true z false _ _ q14 (Tropic.Op.maxX q5 z (Tropic.Step.zero q5))
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.radd q5 q13 q2 _ (@Tropic.spot_intro q5 q13 7 q2 17 rfl rfl) z _ (Tropic.spot_intro q5 q13 5 z 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 1 _ 17 rfl rfl)
       (@Tropic.Op.subRow q5 _ z)) _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 8 _ 17 rfl rfl) q6 _ (@Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) q2 _ (@Tropic.spot_intro q5 q13 7 q2 17 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _
       (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.rscale q5 q13 _ _ (@Tropic.spot_intro q5 q13 9 _ 17 rfl rfl) q6 _ (@Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q13 q12 _
       (Tropic.spot_intro q5 q13 4 q12 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 1 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 9 _ 17 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q24 := fun (q22 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q22)
     have q25 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) (Classical.byContradiction q24)
     have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q21) (Tropic.Pack.spot (Nat.pow 17 0)) q25
     let q36 := Tropic.Step.two q5
     have q37 := Tropic.Lin.ofZero _ _ false precision _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.rscale q5 q13 _ _ (@Tropic.spot_intro q5 q13 9 _ 17 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
       (@Tropic.Lin.radd q5 q13 q12 _ (Tropic.spot_intro q5 q13 4 q12 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 precision 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 9 _ 17 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q9 precision q6) (@Iff.refl _) (@And.right _ _ h)
     have q42 := fun (q38 : Tropic.Cmp q5 q36 precision q6) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 precision 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) q38 (Tropic.Step.cmp_z _ _ _ _ q39)
       (Tropic.Mag.twoMark q5 q9) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 precision 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ h)) q8 _ q40
       (@Tropic.checked q5 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :)
     have q43 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) q42
     have q44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) q43 2
     have q48 := fun (q35 : ¬Tropic.Cmp q5 q36 precision q12) => have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q13 4 q12 17 rfl rfl) q35 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ q44 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 4))) q45 :); (Tropic.Lin.finish q5 q13 false precision false (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q5 q13 1 precision 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 2)
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q46) 0 (@Tropic.checked q5 q13 _ 17 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q39) :)
     have q51 := fun (q34 : Tropic.Good q5 true false q12) => have q49 := (Tropic.Step.sign_zero _ _ q34 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ _) precision_ge) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q39) q49 :)
     have q59 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q39)
     have q61 := Tropic.spot_intro q5 q13 2 (Tropic.Step.cost q5 q9) 17 rfl rfl
     have q66 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))))) 17 rfl rfl
     have q68 := fun (q1 : ¬1 < q2) => have q30 := (fun (q28 : ¬Tropic.Op.le q5 q2 q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 q6 q2) q28) :); have q31 := (@Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6))
       (Tropic.Op.leSub q5 q2 q6) (Classical.byContradiction q30) :); have q32 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q13 8 _ 17 rfl rfl) q31 :); have q53 := (fun (q20 : ¬Tropic.Promo q5 true q12 z) =>
       have q27 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 5 z 17 rfl rfl) q20 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q27 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 8))) q32 :); (Tropic.Lin.finish q5 q13 true q12 false (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q5 q13 4 q12 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot
       (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 17 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))))) (Tropic.Pack.spot (Nat.pow 17 0)))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q33) 0 (@Tropic.checked q5 q13 _ 17 rfl rfl) q51 :) :);
       have q54 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q53) :); have q56 := (fun (q10 : ¬Tropic.Promo q5 true z q9) => have q17 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 3 q9 17 rfl rfl) q10 :);
       have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q17 (Tropic.Pack.spot (Nat.pow 17 6)) q18 :); (Tropic.Lin.finish q5 q13 true z true (Tropic.Pack.spot (Nat.pow 17 5))
       (@Tropic.spot_intro q5 _ 5 z 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q19) 0 (@Tropic.checked q5 q13 _ 17 rfl rfl) q54 :) :);
       have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q58 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53) :); have q60 := (Tropic.Step.cmp_link _ q36 _ _ q57
       (Tropic.Step.cmp_link _ q36 _ _ q58 q59) :); have q62 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q13 3 q9 17 rfl rfl) _ _ q61 (Tropic.Step.cost_lb q5 q9) q60 (Tropic.Mag.twoMark q5 q9) :);
       have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 17 rfl rfl) (@Tropic.Mag.rootMark q5 _)) _ q62 :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _
       (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 17 rfl rfl))) _ q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.plus q5 q13 q9 _ (@Tropic.Mag.weak q5 q13 q9 q36 _ _
       (Tropic.spot_intro q5 q13 1 precision 17 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 4 q12 17 rfl rfl) (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q5 q9)) _ (@Tropic.Mag.plus q5 q13 q9 _
       (@Tropic.Mag.weak q5 q13 q9 q36 q12 _ (Tropic.spot_intro q5 q13 4 q12 17 rfl rfl) z _ (Tropic.spot_intro q5 q13 5 z 17 rfl rfl) q58 q59 (Tropic.Mag.twoMark q5 q9)) _ (@Tropic.Mag.weak q5 q13 q9 q36 z _
       (Tropic.spot_intro q5 q13 5 z 17 rfl rfl) q9 _ (Tropic.spot_intro q5 q13 3 q9 17 rfl rfl) q57 (Tropic.Step.cmp_link _ q36 _ _ q58 q59) (Tropic.Mag.twoMark q5 q9)))) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q13 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 precision 17 rfl rfl) q39 q8 _ q65 q66 :); (Tropic.Mag.finish _ _ q67 :)
     exact Classical.byContradiction q68)
  · have t : |z| < ceiling / 2 := by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q3 := ceiling / 2
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := Tropic.Step.one q6
                                      have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                      let q10 := Tropic.Op.neg q6 z
                                      let q11 := Tropic.Step.zero q6
                                      let q12 := Tropic.Op.sub q6 |z| q10
                                      let q13 := Tropic.Op.inv q6 2
                                      let q14 := 2 * precision
                                      let q15 := Tropic.Op.sub q6 q14 ceiling
                                      let q16 := Tropic.Op.sub q6 2 precision
                                      let q17 := Tropic.Op.sub q6 |z| z
                                      let q18 : (Tropic.Basis q6) := { base := 71, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => z) (Tropic.fork q6 2 (fun h => q11) fun h => q12))
                                                                         (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => |z|) fun h => 2) (Tropic.fork q6 6 (fun h => q7) fun h => q13))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8
                                        (fun h => q3) fun h => ceiling) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q3 |z|) fun h => q14)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => precision) fun h => q15) (Tropic.fork q6 14
                                        (fun h => q16) (Tropic.fork q6 15 (fun h => q17) fun h => Tropic.Step.cost q6 z)))) }
                                      have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 6 q7 71 rfl rfl)
                                      have q20 := Tropic.spot_intro q6 q18 16 (Tropic.Step.cost q6 z) 71 rfl rfl
                                      have q21 := Tropic.Mag.marked _ _ _ _ _ q20 (Tropic.Mag.rootMark q6 z)
                                      have q22 := Tropic.Mag.ofUnit q6 q18 z (Tropic.Pack.spot (Nat.pow 71 6)) q19
                                      have q24 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q10 _ (@Tropic.spot_intro q6 q18 0 q10 71 rfl rfl) z _ (Tropic.spot_intro q6 q18 1 z 71 rfl rfl) q11 _
                                        (@Tropic.spot_intro q6 q18 2 q11 71 rfl rfl) (@Tropic.Op.negRow q6 z))) 2
                                      have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzTimes q6 q18 _ (@Tropic.Lin.radd q6 q18 q12 _ (@Tropic.spot_intro q6 q18 3 q12 71 rfl rfl) q10 _ (@Tropic.spot_intro q6 q18 0 q10 71 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 q18 4 _ 71 rfl rfl) (@Tropic.Op.subRow q6 _ q10)) 2)
                                      have q26 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                      have q27 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q18 7 q13 71 rfl rfl) _ _ (Tropic.spot_intro q6 q18 6 q7 71 rfl rfl) _ _ q26
                                      have q28 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) 4
                                      have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q18 _ (@Tropic.Lin.rscale q6 q18 _ _ (@Tropic.spot_intro q6 q18 5 _ 71 rfl rfl) q7 _ (Tropic.spot_intro q6 q18 6 q7 71 rfl rfl) 1 2
                                        (@Tropic.Op.castRow q6 2)) 2) _ q28
                                      have q30 := Tropic.Op.flipMul q6 ceiling q13 q3 (Tropic.Op.divRow q6 ceiling 2)
                                      have q31 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q18 8 q3 71 rfl rfl) _ _ (Tropic.spot_intro q6 q18 9 ceiling 71 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q30 q26)
                                      have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.rzTimes q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 10 _ 71 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 4 _ 71 rfl rfl) q3 _
                                        (Tropic.spot_intro q6 q18 8 q3 71 rfl rfl) (@Tropic.Op.subRow q6 q3 _)) 2)
                                      have q33 := Tropic.Op.scaleMul q6 2 precision q14 1 2 rfl (Tropic.Op.castRow q6 2)
                                      have q34 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q18 11 q14 71 rfl rfl) _ _ (Tropic.spot_intro q6 q18 12 precision 71 rfl rfl) _ _ q33
                                      have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 13 q15 71 rfl rfl) _ _ (Tropic.spot_intro q6 q18 9 ceiling 71 rfl rfl) _ _ (Tropic.spot_intro q6 q18 11 q14 71 rfl rfl)
                                        (Tropic.Op.subRow q6 q14 ceiling)
                                      have q36 := Tropic.Lin.rzPlus _ _ _ q35 _ (@Tropic.Lin.rzTimes q6 q18 _ (@Tropic.Lin.radd q6 q18 q16 _ (Tropic.spot_intro q6 q18 14 q16 71 rfl rfl) _ _
                                        (Tropic.spot_intro q6 q18 12 precision 71 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 5 _ 71 rfl rfl) (@Tropic.Op.subRow q6 _ _)) 2)
                                      have q37 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q36)
                                      have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q29) _ q37
                                      have q39 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q11)
                                      have q40 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q18 2 q11 71 rfl rfl) q39
                                      have q41 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))) q40 2
                                      let q46 := Tropic.Step.two q6
                                      have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q18 _ (@Tropic.Lin.radd q6 q18 q17 _ (@Tropic.spot_intro q6 q18 15 q17 71 rfl rfl) z _ (Tropic.spot_intro q6 q18 1 z 71 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 q18 4 _ 71 rfl rfl) (@Tropic.Op.subRow q6 _ z)) 2) _ (@Tropic.Lin.rzTimes q6 q18 _ (@Tropic.Lin.rscale q6 q18 _ _ (@Tropic.spot_intro q6 q18 5 _ 71 rfl rfl) q7 _
                                        (Tropic.spot_intro q6 q18 6 q7 71 rfl rfl) 1 2 (Tropic.Op.castRow q6 2)) 2)
                                      have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (@Tropic.Lin.rzPlus q6 q18 _ q28 _ q31)
                                      have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 10 _ 71 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 4 _ 71 rfl rfl) q3 _
                                        (Tropic.spot_intro q6 q18 8 q3 71 rfl rfl) (@Tropic.Op.subRow q6 q3 _)) 2) _ q34
                                      have q50 := Tropic.Lin.rzPlus _ _ _ q48 _ (Tropic.Lin.rzPlus _ _ _ q49 _ q36)
                                      have q53 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.rscale q6 q18 _ _ (@Tropic.spot_intro q6 q18 5 _ 71 rfl rfl) q7 _ (Tropic.spot_intro q6 q18 6 q7 71 rfl rfl) 1 2
                                        (Tropic.Op.castRow q6 2))) 2
                                      have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzTimes q6 q18 _ q27 4)
                                      have q55 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q16 _ (Tropic.spot_intro q6 q18 14 q16 71 rfl rfl) _ _ (Tropic.spot_intro q6 q18 12 precision 71 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 q18 5 _ 71 rfl rfl) (@Tropic.Op.subRow q6 _ _))) 2
                                      have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ q35) _ q55
                                      have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ q34) _ q56
                                      have q58 := Tropic.Lin.ofZero _ _ false ceiling _ (Tropic.Lin.rzPlus _ _ _ q54 _ q57)
                                      have q60 := @Iff.mp _ (¬Tropic.Cmp q6 z ceiling q7) (Iff.refl (¬Grow z ceiling 1)) (@And.left _ _ h)
                                      have q65 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 71 6)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 7))) 2))) 71 rfl rfl
                                      have q67 := fun (q62 : ¬Tropic.Cmp q6 q46 q13 q7) => have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 6 q7 71 rfl rfl) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ _
                                        (@Tropic.Lin.ofZero q6 q18 _ q13 _ (Tropic.Lin.rzNeg _ _ _ q27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6))) q63 :);
                                        (Tropic.Lin.finish q6 q18 true q13 true (Tropic.Pack.spot (Nat.pow 71 7)) (Tropic.spot_intro q6 q18 7 q13 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 71 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 6)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6)))) q64 1 q65
                                           (Tropic.Op.scalePos _ _ _ _ q26) :)
                                      have q70 := fun (q68 : Tropic.Good q6 false false q13) => Tropic.Op.scalePos _ _ _ _ q26 (Tropic.Step.of_zero _ _ true q68)
                                      have q71 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 7 q13 71 rfl rfl) _ _ (Tropic.spot_intro q6 q18 6 q7 71 rfl rfl) (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q6 z)
                                      have q73 := fun (q59 : Tropic.Cmp q6 q46 ceiling q13) => have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 9 ceiling 71 rfl rfl) _ _ (Tropic.spot_intro q6 q18 7 q13 71 rfl rfl) q59
                                        (Tropic.Step.cmp_z _ _ _ _ q60) (Tropic.Mag.twoMark q6 z) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 6 q7 71 rfl rfl) _ _
                                        (Tropic.spot_intro q6 q18 9 ceiling 71 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ h)) q9 _ (Tropic.Mag.plus _ _ _ _ q61 _ q71) (@Tropic.checked q6 q18 _ 71 rfl rfl) :);
                                        (Tropic.Mag.finish _ _ q72 :)
                                      have q74 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q18 7 q13 71 rfl rfl) q73
                                      have q75 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 7))) q74 8
                                      have q81 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q18 2 q11 71 rfl rfl) q39
                                      have q82 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))) q81 2
                                      have q99 := fun (q97 : ¬Tropic.Good q6 true false q13) => Tropic.Op.scalePos _ _ _ _ q26 (Tropic.Step.sign_cover _ _ q97)
                                      have q100 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q18 7 q13 71 rfl rfl) (Classical.byContradiction q99)
                                      have q101 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 7)) q100 8
                                      have q108 := @Iff.mp _ (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 2 precision) precision_ge
                                      have q109 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q18 14 q16 71 rfl rfl) q108
                                      have q110 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14))) q109 2
                                      have q150 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q18 7 q13 71 rfl rfl) (Classical.byContradiction q99)
                                      have q151 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 7)) q150 8
                                      have q153 := @Iff.mp _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 q14 ceiling) ceiling_ge
                                      have q154 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q18 13 q15 71 rfl rfl) q153
                                      have q173 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 71 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 16)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 71 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 1))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14)))))))) 71 rfl rfl
                                      have q175 := fun (q1 : ¬|z| < q3) => have q104 := (fun (q102 : ¬Tropic.Op.le q6 q3 |z|) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ q3) q102) :); have q105 := (@Iff.mp _ (Tropic.Good q6 true true
                                        (Tropic.Op.sub q6 q3 |z|)) (Tropic.Op.leSub q6 q3 (|z|)) (Classical.byContradiction q104) :); have q106 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q6 q18 10 _ 71 rfl rfl) q105 :);
                                        have q107 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 10))) q106 2 :); have q130 := (fun (q76 : Tropic.Cmp q6 q46 ceiling q15) =>
                                        have q84 := (Tropic.Step.cmp_link _ _ _ _ q76 (Tropic.Step.cmp_z _ _ _ _ q60) :); have q90 := (fun (q83 : Tropic.Promo q6 false q15 z) => have q85 := (Tropic.Step.cmp_link _ q46 _ _
                                        (Tropic.Step.promo_cmp _ _ _ _ q83) q84 :); have q86 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q18 1 z 71 rfl rfl) _ _ q20 (Tropic.Step.cost_lb q6 z) q85 (Tropic.Mag.twoMark q6 z) :);
                                        have q87 := (Tropic.Mag.plus _ _ _ _ q86 _ (@Tropic.Mag.plus q6 q18 z _ (@Tropic.Mag.weak q6 q18 z q46 _ _ (Tropic.spot_intro q6 q18 9 ceiling 71 rfl rfl) q15 _
                                        (Tropic.spot_intro q6 q18 13 q15 71 rfl rfl) q76 (Tropic.Step.cmp_z _ _ _ _ q60) (Tropic.Mag.twoMark q6 z)) _ (@Tropic.Mag.weak q6 q18 z q46 q15 _ (Tropic.spot_intro q6 q18 13 q15 71 rfl rfl) z _
                                        (Tropic.spot_intro q6 q18 1 z 71 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q83) q84 (Tropic.Mag.twoMark q6 z))) :); have q88 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q22 _ q21) _ q87 :);
                                        have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 6 q7 71 rfl rfl) _ _ (Tropic.spot_intro q6 q18 9 ceiling 71 rfl rfl) q60 q9 _ q88 (@Tropic.checked q6 q18 _ 71 rfl rfl) :);
                                        (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 z 71 rfl rfl) q90 :); have q92 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                        (Nat.pow 71 1)) q91 2 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q15 _ q38) _ (Tropic.Lin.plus _ _ _ _ _ q82 _ q92) :); have q115 := (fun
                                        (q112 : Tropic.Good q6 true false q15) => have q113 := (Tropic.Step.sign_zero _ _ q112 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q14 _) ceiling_ge) :); (Tropic.Step.cmp_link _ _ _ _ q76
                                        (Tropic.Step.cmp_z _ _ _ _ q60) q113 :) :); have q117 := (fun (q80 : ¬Tropic.Good q6 false false q17) => have q94 := (Tropic.Step.of_zero _ q12 true (Tropic.Op.maxComp q6 z q10 q80) :);
                                        have q95 := (Tropic.Lin.ofGood q6 q18 true q15 true q12 (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.spot_intro q6 q18 3 q12 71 rfl rfl) q94 :); have q96 := (Tropic.Lin.times q6 q18 true q15
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 3))) q95 2 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q96 _ q101) _ (Tropic.Lin.plus _ _ _ _ _ q107 _ q110) :);
                                        (Tropic.Lin.finish q6 q18 true q15 false (Tropic.Pack.spot (Nat.pow 71 13)) (Tropic.spot_intro q6 q18 13 q15 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 71 2))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.Pack.spot (Nat.pow 71 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 71 4)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 71 6)) 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 71 6)) 1)))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 71 9)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 10)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 71 8)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 12)) 2)))
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 13)) (Tropic.Pack.spot (Nat.pow 71 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 11)))) (Tropic.Pack.times
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 5)))) 2))))) (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 3))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 7)) 8)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 71 10))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q111) 0 (@Tropic.checked q6 q18 _ 71 rfl rfl) q115 :) :);
                                        have q118 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q117) :); have q119 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q18 15 q17 71 rfl rfl) q118 :);
                                        have q120 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 15))) q119 2 :); have q124 := (fun (q77 : ¬Tropic.Promo q6 true q15 z) =>
                                        have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 z 71 rfl rfl) q77 :); have q79 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1))) q78 2 :);
                                        have q121 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q15 _ q50) _ (Tropic.Lin.plus _ _ _ _ _ q79 _ q120) :); have q122 := (Tropic.Lin.plus _ _ _ _ _ q121 _
                                        (@Tropic.Lin.plus q6 q18 _ q15 _ q101 _ (Tropic.Lin.plus _ _ _ _ _ q107 _ q110)) :); (Tropic.Lin.finish q6 q18 true q15 false (Tropic.Pack.spot (Nat.pow 71 13))
                                        (Tropic.spot_intro q6 q18 13 q15 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 4)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 71 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 6)) 2))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 71 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 6)) 1)))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 8)) 2)
                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 9)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 71 10)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 11)) 1)
                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 12)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 13)) (Tropic.Pack.spot
                                        (Nat.pow 71 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 11)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.Pack.spot (Nat.pow 71 12)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 5)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 71 15))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 7)) 8) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 71 10))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14))) 2)))) q122 0 (@Tropic.checked q6 q18 _ 71 rfl rfl) q115 :) :); have q125 := (Tropic.Step.promo_cmp _ _ _ _
                                        (Classical.byContradiction q124) :); have q126 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q18 1 z 71 rfl rfl) _ _ q20 (Tropic.Step.cost_lb q6 z) (Tropic.Step.cmp_link _ q46 _ _ q125 q84)
                                        (Tropic.Mag.twoMark q6 z) :); have q127 := (Tropic.Mag.plus _ _ _ _ q126 _ (@Tropic.Mag.plus q6 q18 z _ (@Tropic.Mag.weak q6 q18 z q46 _ _ (Tropic.spot_intro q6 q18 9 ceiling 71 rfl rfl) q15 _
                                        (Tropic.spot_intro q6 q18 13 q15 71 rfl rfl) q76 (Tropic.Step.cmp_z _ _ _ _ q60) (Tropic.Mag.twoMark q6 z)) _ (@Tropic.Mag.weak q6 q18 z q46 q15 _ (Tropic.spot_intro q6 q18 13 q15 71 rfl rfl) z _
                                        (Tropic.spot_intro q6 q18 1 z 71 rfl rfl) q125 q84 (Tropic.Mag.twoMark q6 z))) :); have q128 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q22 _ q21) _ q127 :);
                                        have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 6 q7 71 rfl rfl) _ _ (Tropic.spot_intro q6 q18 9 ceiling 71 rfl rfl) q60 q9 _ q128 (@Tropic.checked q6 q18 _ 71 rfl rfl) :);
                                        (Tropic.Mag.finish _ _ q129 :) :); have q131 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 13 q15 71 rfl rfl) q130 :); have q137 := (fun
                                        (q52 : ¬Tropic.Cmp q6 q46 ceiling q16) => have q132 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 14 q16 71 rfl rfl) q52 :); have q133 := (Tropic.Lin.times _ _ _ _
                                        (Tropic.Pack.spot (Nat.pow 71 14)) q132 2 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 13)) q131 _ q133 :); have q135 := (Tropic.Lin.plus _ _ _ _ _
                                        (Tropic.Lin.plus _ _ _ _ _ q58 _ q75) _ q134 :); (Tropic.Lin.finish q6 q18 false ceiling true (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.spot_intro q6 q18 9 ceiling 71 rfl rfl) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 5)) 1) (Tropic.Pack.swap
                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 6)) 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 71 6)) 1))) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 71 12)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 13)) (Tropic.Pack.spot (Nat.pow 71 9))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 71 11))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 71 5))))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 7))) 8)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 13)) (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 71 14)) 2))) q135 0 (@Tropic.checked q6 q18 _ 71 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q60) :) :); have q138 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q137)
                                        (Tropic.Step.cmp_z _ _ _ _ q60) :); have q144 := (fun (q51 : Tropic.Promo q6 true q16 z) => have q139 := (Tropic.Step.cmp_link _ q46 _ _ (Tropic.Step.promo_cmp _ _ _ _ q51) q138 :);
                                        have q140 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q18 1 z 71 rfl rfl) _ _ q20 (Tropic.Step.cost_lb q6 z) q139 (Tropic.Mag.twoMark q6 z) :); have q141 := (Tropic.Mag.plus _ _ _ _ q140 _
                                        (@Tropic.Mag.plus q6 q18 z _ (@Tropic.Mag.weak q6 q18 z q46 _ _ (Tropic.spot_intro q6 q18 9 ceiling 71 rfl rfl) q16 _ (Tropic.spot_intro q6 q18 14 q16 71 rfl rfl) (Classical.byContradiction q137)
                                        (Tropic.Step.cmp_z _ _ _ _ q60) (Tropic.Mag.twoMark q6 z)) _ (@Tropic.Mag.weak q6 q18 z q46 q16 _ (Tropic.spot_intro q6 q18 14 q16 71 rfl rfl) z _ (Tropic.spot_intro q6 q18 1 z 71 rfl rfl)
                                        (Tropic.Step.promo_cmp _ _ _ _ q51) q138 (Tropic.Mag.twoMark q6 z))) :); have q142 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q22 _ q21) _ q141 :);
                                        have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 6 q7 71 rfl rfl) _ _ (Tropic.spot_intro q6 q18 9 ceiling 71 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ h)) q9 _ q142
                                        (@Tropic.checked q6 q18 _ 71 rfl rfl) :); (Tropic.Mag.finish _ _ q143 :) :); have q145 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 z 71 rfl rfl) q144 :);
                                        have q146 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1))) q145 2 :); have q152 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 10)))
                                        (@Tropic.Lin.ofGood q6 q18 _ q16 _ _ _ (@Tropic.spot_intro q6 q18 10 _ 71 rfl rfl) q105) 2 :); have q155 := (Tropic.Lin.plus _ _ _ _ _ q152 (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 71 13))) q154 :); have q159 := (fun (q157 : Tropic.Good q6 true false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q137) (Tropic.Step.cmp_z _ _ _ _ q60)
                                        (Tropic.Step.sign_zero _ _ q157 q108) :); have q161 := (fun (q45 : ¬Tropic.Cmp q6 q46 q16 q17) => have q147 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                        (Tropic.spot_intro q6 q18 15 q17 71 rfl rfl) q45 :); have q148 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 15))) q147 2 :); have q149 := (Tropic.Lin.plus _ _ _ _ _
                                        (Tropic.Lin.ofZero _ _ true q16 _ q50) _ (Tropic.Lin.plus _ _ _ _ _ q146 _ q148) :); have q156 := (Tropic.Lin.plus _ _ _ _ _ q149 _ (Tropic.Lin.plus _ _ _ _ _ q151 _ q155) :);
                                        (Tropic.Lin.finish q6 q18 true q16 false (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.spot_intro q6 q18 14 q16 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 4)))) 2)
                                        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 6)) 2))) 2)) (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 6)) 1)))) 4)
                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 9)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 10)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8)))) 2) (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 12)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 71 13)) (Tropic.Pack.spot (Nat.pow 71 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 11)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 71 14)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 5)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 71 1))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 15))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 7)) 8) (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 10))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 13)))))) q156 1 (@Tropic.checked q6 q18 _ 71 rfl rfl) q159 :) :);
                                        have q162 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q161) q138 :); have q163 := (Tropic.Step.of_zero _ q12 true (Tropic.Op.maxComp q6 z q10 q162) :);
                                        have q164 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q18 3 q12 71 rfl rfl) q163 :); have q165 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 71 3))) q164 2 :); have q166 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q165 _ q151) _ q155 :); have q168 := (fun (q23 : ¬Tropic.Promo q6 false q16 z) =>
                                        have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 z 71 rfl rfl) q23 :); have q43 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 1)) q42 2 :);
                                        have q44 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q38) _ (Tropic.Lin.plus _ _ _ _ _ q41 _ q43) :); (Tropic.Lin.finish q6 q18 true q16 false (Tropic.Pack.spot (Nat.pow 71 14))
                                        (Tropic.spot_intro q6 q18 14 q16 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.Pack.spot (Nat.pow 71 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 4)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 71 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 6)) 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 71 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 6)) 1)))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 71 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 9)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 71 10)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 71 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 12)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 13))
                                        (Tropic.Pack.spot (Nat.pow 71 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 11)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.Pack.spot
                                        (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 5)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))) 2) (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 71 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 3))) 2) (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 71 7)) 8)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 10))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 13))))))
                                        (Tropic.Lin.plus _ _ _ _ _ q44 _ q166) 1 (@Tropic.checked q6 q18 _ 71 rfl rfl) q159 :) :); have q169 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q168) :);
                                        have q170 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q18 1 z 71 rfl rfl) _ _ q20 (Tropic.Step.cost_lb q6 z) (Tropic.Step.cmp_link _ q46 _ _ q169 q138) (Tropic.Mag.twoMark q6 z) :);
                                        have q171 := (Tropic.Mag.plus _ _ _ _ q170 _ (@Tropic.Mag.plus q6 q18 z _ (@Tropic.Mag.weak q6 q18 z q46 _ _ (Tropic.spot_intro q6 q18 9 ceiling 71 rfl rfl) q16 _
                                        (Tropic.spot_intro q6 q18 14 q16 71 rfl rfl) (Classical.byContradiction q137) (Tropic.Step.cmp_z _ _ _ _ q60) (Tropic.Mag.twoMark q6 z)) _ (@Tropic.Mag.weak q6 q18 z q46 q16 _
                                        (Tropic.spot_intro q6 q18 14 q16 71 rfl rfl) z _ (Tropic.spot_intro q6 q18 1 z 71 rfl rfl) q169 q138 (Tropic.Mag.twoMark q6 z))) :); have q172 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.plus _ _ _ _ q22 _ q21) _ q171 :); have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 6 q7 71 rfl rfl) _ _
                                        (Tropic.spot_intro q6 q18 9 ceiling 71 rfl rfl) q60 q9 _ q172 q173 :); (Tropic.Mag.finish _ _ q174 :)
                                      exact Classical.byContradiction q175)
    linarith [ceiling_ge, (abs_lt.mp t).1]

theorem Viable.nonempty (v : Viable S G m) : ∃ f, f ∈ m :=
  let ⟨g,hg,_⟩ := v.has
  ⟨g,hg⟩

/-- A single internal selector wins any viable menu whose leaves
are evaluated as on blank. At high scales, that's every viable menu. -/
theorem select_blank :
    ∃ p : Menu ⟶ᵢ Read, ∀ (G : Scale) (m : Menu) {S : Site},
      Viable S G m → (∀ g ∈ m, master.eval g = g blank) → Winner G m (p m) := by
  obtain ⟨p,hp⟩ := optimizeBlank (1 / horizonH) (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                     let q4 := Tropic.Op.inv q3 horizonH
                                                     have q5 := Tropic.Op.divRow q3 (Tropic.Step.one q3) horizonH
                                                     have q6 := Tropic.Op.scaleMul _ _ _ (1 / horizonH) _ _ q5 (Tropic.Op.oneRow q3)
                                                     have q7 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 1 / horizonH) fun h => q4 }) 0 (1 / horizonH) 5 rfl rfl
                                                     have q8 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 1 / horizonH) fun h => q4 }) 1 q4 5 rfl rfl
                                                     have q9 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q6)
                                                     have q15 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) horizonH
                                                     have q17 := fun (q14 : Tropic.Good q3 true true q4) => @Iff.mp (0 < horizonH) (¬Tropic.Good q3 true true horizonH) q15 (And.left horizon_inf) (@Iff.mp _ _
                                                       (@Tropic.Step.inv_good q3 _ q4 rfl _ _) q14)
                                                     have q19 := fun (q1 : ¬0 < 1 / horizonH) => have q11 := (fun (q10 : ¬Tropic.Good q3 true true (1 / horizonH)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q10) :);
                                                       have q12 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q7 (Classical.byContradiction q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ q9 (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 5 0))) q12 :); (Tropic.Lin.finish q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 1 / horizonH) fun h => q4 }) true q4 true (Tropic.Pack.spot (Nat.pow 5 1))
                                                                                  (@Tropic.spot_intro _ _ 1 _ 5 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 5 0)) 1) (Tropic.Pack.swap
                                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 5 1)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) q13 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q17 :)
                                                     exact Classical.byContradiction q19))
  refine ⟨p,fun G m _ v e => ?_⟩
  have b (g) (hg : g ∈ m) : g blank ≤ horizonH := by
    rw [← e _ hg]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := master.eval g
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     let q10 := max q2 0
     let q11 := Tropic.Op.sub q5 q2 horizonH
     let q12 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => horizonH) fun h => q10)) (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => q2) fun h =>
       Tropic.Op.sub q5 q10 q2)) }
     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 horizonH 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 horizonH)
     have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 5 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 4 q2 11 rfl rfl) q10 _ (@Tropic.spot_intro q5 q12 2 q10 11 rfl rfl)
       (@Tropic.Op.subRow q5 q10 q2))
     have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
     let q22 := Tropic.Step.zero q5
     have q23 := Tropic.spot_intro q5 q12 5 (Tropic.Op.sub q5 q10 q2) 11 rfl rfl
     have q24 := Tropic.Lin.ofGood _ _ true horizonH false _ _ q23 (Tropic.Op.maxX q5 q2 q22)
     have q32 := fun (q30 : Tropic.Good q5 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) (Tropic.Op.ltNot q5 q22 horizonH) (And.left horizon_inf) (Tropic.Step.of_zero q5 horizonH true q30)
     have q36 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) horizonH q6) (Iff.refl (¬Grow (Scale.v G) horizonH 1)) (Scale.below G)
     have q37 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
     have q39 := fun (q1 : ¬q2 ≤ horizonH) => have q18 := (fun (q16 : ¬Tropic.Good q5 true false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 _) (@Tropic.Step.sign_cover q5 q11 q16)) :);
       have q19 := (Tropic.Lin.ofGood _ _ _ horizonH _ _ _ (Tropic.spot_intro q5 q12 3 q11 11 rfl rfl) (Classical.byContradiction q18) :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true horizonH _ q15) (Tropic.Pack.spot
       (Nat.pow 11 3)) q19 :); have q28 := (fun (q9 : ¬Tropic.Promo q5 true horizonH q10) => have q21 := (Tropic.Lin.ofNotPromo q5 q12 horizonH true q10 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q12 2 q10 11 rfl rfl) q9 :);
       have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q21 (Tropic.Pack.spot (Nat.pow 11 5)) q24 :); have q26 := (Tropic.Lin.plus q5 q12 true horizonH (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 3))) q20 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 5))) q25 :); (Tropic.Lin.finish q5 q12 true horizonH true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
       (Tropic.Pack.spot (Nat.pow 11 5)))) q26 0 (@Tropic.checked q5 q12 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q22 _) (@And.left _ _ horizon_inf)) :) :); have q29 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q28) :); have q33 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q29 q32 :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q10 11 rfl rfl) _ _
       (Tropic.spot_intro q5 q12 0 q6 11 rfl rfl) (Viable.upper v _ hg) q33 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q35 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ (Tropic.spot_intro q5 q12 1 horizonH 11 rfl rfl) _ _
       (Tropic.spot_intro q5 q12 2 q10 11 rfl rfl) q29 q32 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 11 rfl rfl) _ _
       (Tropic.spot_intro q5 q12 1 horizonH 11 rfl rfl) q36 q8 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) q37 :); (Tropic.Mag.finish _ _ q38 :)
     exact Classical.byContradiction q39)
  obtain ⟨mem,win⟩ := hp m v.nonempty ⟨_,b⟩
  refine v.winner mem (fun g hg _ => ?_)
  rw [e g hg,e _ mem]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ieval (ieval p m) blank
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := ieval g blank - q2
   let q8 := max q7 0
   let q9 := Tropic.Op.inv q5 horizonH
   let q11 := Tropic.Step.one q5
   have q13 := fun (q10 : Tropic.Good q5 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
   let q14 := Tropic.Op.sub q5 (ieval g blank) (q2 + 1 / horizonH)
   let q15 := Tropic.Op.sub q5 q8 q7
   let q16 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q8) fun h => q14)) (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => horizonH)
                                      fun h => q7))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => ieval g blank) fun h => q15)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 1 / horizonH) fun h =>
     q2 + 1 / horizonH) (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 q8 (Tropic.Step.zero q5)) fun h => Tropic.Step.zero q5))) }
   have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 3 q11 23 rfl rfl)
   have q18 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q17) 2
   have q23 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) horizonH
   have q24 := Tropic.Step.inv_good q5 horizonH q9 rfl true true
   have q25 := Tropic.Step.inv_good q5 horizonH q9 rfl false false
   have q28 := fun (q22 : Tropic.Good q5 false false horizonH) => have q26 := (Iff.mp q24 (Tropic.Step.of_zero _ _ true (Iff.mpr q25 q22)) :); (@Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) q23 (And.left horizon_inf) q26 :)
   have q29 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q16 4 horizonH 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q9 23 rfl rfl) rfl q28
   have q30 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q29)
   have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) horizonH q11) (Iff.refl (¬Grow (Scale.v G) horizonH 1)) (Scale.below G)
   have q35 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 23 3)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot
     (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) 23 rfl rfl
   have q40 := fun (q38 : Tropic.Good q5 false false q9) => @Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) q23 (And.left horizon_inf) (@Iff.mp _ _ q24 (@Tropic.Step.of_zero q5 q9 _ q38))
   have q42 := Tropic.spot_intro q5 q16 7 (ieval g blank) 23 rfl rfl
   have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 5 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 6 q2 23 rfl rfl) _ _ q42 (Tropic.Op.subRow q5 (ieval g blank) q2)
   have q44 := Tropic.Lin.rzPlus _ _ _ q43 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q15 _ (@Tropic.spot_intro q5 q16 8 q15 23 rfl rfl) q7 _ (Tropic.spot_intro q5 q16 5 q7 23 rfl rfl) q8 _
     (Tropic.spot_intro q5 q16 1 q8 23 rfl rfl) (@Tropic.Op.subRow q5 q8 q7)))
   have q45 := Tropic.spot_intro q5 q16 9 (1 / horizonH) 23 rfl rfl
   have q46 := Tropic.Op.scaleMul _ _ _ (1 / horizonH) _ _ (Tropic.Op.divRow q5 q11 horizonH) (Tropic.Op.oneRow q5)
   have q47 := Tropic.Lin.rscale _ _ _ _ q45 _ _ (Tropic.spot_intro q5 q16 0 q9 23 rfl rfl) _ _ q46
   have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q2 _ (Tropic.spot_intro q5 q16 6 q2 23 rfl rfl) _ _ q45 _ _ (@Tropic.spot_intro q5 q16 10 _ 23 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q16 _
     (@Tropic.Lin.radd q5 q16 q14 _ (Tropic.spot_intro q5 q16 2 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 10 _ 23 rfl rfl) _ _ q42 (@Tropic.Op.subRow q5 _ _)))
   have q49 := Tropic.Lin.rzPlus _ _ _ q44 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q48)
   have q52 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 11 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 12 _ 23 rfl rfl) q8 _
     (Tropic.spot_intro q5 q16 1 q8 23 rfl rfl) (@Tropic.Op.subRow q5 q8 _)))
   have q53 := Tropic.spot_intro q5 q16 12 (Tropic.Step.zero q5) 23 rfl rfl
   have q70 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 8 q15 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q8 23 rfl rfl) (Tropic.Op.subRow q5 q8 q7)
   have q71 := Tropic.Lin.rzPlus _ _ _ q70 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 11 _ 23 rfl rfl) _ _ q53 q8 _ (Tropic.spot_intro q5 q16 1 q8 23 rfl rfl) (@Tropic.Op.subRow q5 q8 _)))
   have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ q43) _ q71
   have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ q47) _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 q2 _ (Tropic.spot_intro q5 q16 6 q2 23 rfl rfl) _ _ q45 _ _ (@Tropic.spot_intro q5 q16 10 _ 23 rfl rfl) rfl) _
     (@Tropic.Lin.radd q5 q16 q14 _ (Tropic.spot_intro q5 q16 2 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 10 _ 23 rfl rfl) _ _ q42 (@Tropic.Op.subRow q5 _ _)))
   have q74 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q72 _ q73)
   have q75 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
   have q76 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q53 (Tropic.Step.of_zero _ _ false q75)
   have q77 := Tropic.Lin.plus _ _ _ _ _ q74 (Tropic.Pack.spot (Nat.pow 23 12)) q76
   have q81 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q5 q16 11 _ 23 rfl rfl) (Tropic.Op.maxY q5 q7 (Tropic.Step.zero q5))
   have q85 := @Iff.mp _ (Tropic.Good q5 true true q14) (@Tropic.Op.leSub q5 _ _) (win _ hg)
   have q92 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q94 := fun (q1 : ¬AlmostLE (Scale.v G) (ieval g blank) q2) => have q20 := (fun (q19 : ¬Tropic.Cmp q5 (Scale.v G) q11 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q16 3 q11 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q8 23 rfl rfl) (Classical.byContradiction q20) q13 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q20) q13 :); have q37 := (fun (q3 : Tropic.Cmp q5 q6 q8 q9) => have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q9 23 rfl rfl) q3 q31
     (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q33 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q18 _ q21) _ (Tropic.Mag.plus _ _ _ _ q30 _ q32) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q16 3 q11 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 horizonH 23 rfl rfl) q34 q13 _ q33 q35 :); (Tropic.Mag.finish _ _ q36 :) :); have q58 := (fun (q51 : ¬Tropic.Good q5 false false q15) =>
     have q54 := (Tropic.Op.maxComp q5 q7 (Tropic.Step.zero q5) q51 :); have q55 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (@Tropic.spot_intro q5 q16 11 _ 23 rfl rfl) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 23 12)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q53 rfl) (Tropic.Pack.spot (Nat.pow 23 11)) q55 :); (Tropic.Lin.finish q5 q16 false q8 false (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q5 q16 1 q8 23 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q56) 0 (@Tropic.checked q5 q16 _ 23 rfl rfl) q31 :) :); have q60 := (fun (q50 : Tropic.Cmp q5 q6 q8 q15) => Tropic.Step.cmp_link _ _ _ _ q50 q31
     (Classical.byContradiction q58) :); have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q16 8 q15 23 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q49)
     (Tropic.Pack.spot (Nat.pow 23 8)) q61 :); have q63 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q16 0 q9 23 rfl rfl) q37 :); have q67 := (fun (q41 : ¬Tropic.Cmp q5 q6 q8 q14) =>
     have q64 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q16 2 q14 23 rfl rfl) q41 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q63 (Tropic.Pack.spot (Nat.pow 23 2)) q64 :);
     (Tropic.Lin.finish q5 q16 false q8 false (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q5 q16 1 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
     (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 23 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))))) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q65) 0 (@Tropic.checked q5 q16 _ 23 rfl rfl) q31 :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q8 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q16 2 q14 23 rfl rfl) (Classical.byContradiction q67) q31 (Tropic.Mag.rootMark q5 q6) :); have q78 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q58) :);
     have q79 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q16 8 q15 23 rfl rfl) q78 :); have q87 := (fun (q84 : Tropic.Good q5 true false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q31
     (Tropic.Step.sign_zero _ _ q84 q85) :); have q89 := (fun (q69 : ¬Tropic.Cmp q5 q6 q14 q9) => have q80 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 0 q9 23 rfl rfl) q69 :); have q82 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 23 11)) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q80 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q79 _ q82 :);
     (Tropic.Lin.finish q5 q16 true q14 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q5 q16 2 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
     (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 1))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 1))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q83) 0 (@Tropic.checked q5 q16 _ 23 rfl rfl) q87 :) :); have q90 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q67) q31 :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q14 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q9 23 rfl rfl) (Classical.byContradiction q89) q90
     (Tropic.Mag.rootMark q5 q6) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q8 23 rfl rfl) q37 q40 _ (Tropic.Mag.plus _ _ _ _ q68 _ q91) q92 :);
     (Tropic.Mag.finish _ _ q93 :)
   exact Classical.byContradiction q94)

variable {I : Obj}

/-- Internal selection across Testable viable menus. -/
theorem select [Testable I] (m : I ⟶ᵢ Menu) (v : ∀ i, Viable S G (m i)) :
    ∃ p : Menu ⟶ᵢ Read, ∀ i, Winner G (m i) (p (m i)) := by
  by_cases l : Low G
  swap
  · obtain ⟨p,hp⟩ := select_blank
    exact ⟨p,fun i => hp G _ (v i) (fun g hg => ((v i).safe g hg).const l _)⟩
  obtain ⟨s,hs,h⟩ := fits_range ((Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → (World → ℝ) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → (World → ℝ) → Prop) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type _) (fun ρ => (delta% ρ.2) → (World → ℝ) → Prop) (Arr I Menu) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) m) (Arr I (fixed (Reader → Prop))) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q24 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1)
                                        (@Transfer.tr_std q1 Type World) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :);
                                        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ)
                                        (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q8 (@Transfer.tr_std q1 Type Prop) :);
                                        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q22 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type _) (GermKit.U.standard (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Menu _ (fun i =>
                                        (World → ℝ) → Prop) q4 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q21 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2
                                        (q13.run i) → (World → ℝ) → Prop) (q15 : Rep q13.stage m q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q13.run i))
                                        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Reader → Prop)) _ (fun i =>
                                        Reader → Prop) q16 (@Transfer.tr_std q13.stage Type (Reader → Prop)) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                        ρ.2 → (World → ℝ) → Prop) (Arr I Menu) _ m _ q14 q16 q15 :); have q20 := (@Transfer.Prog.fits q13.stage ((ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → (World → ℝ) → Prop)) (fun ρ =>
                                        ρ.1.2 → (World → ℝ) → Prop) (fun ρ => ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2 → (World → ℝ) → Prop) (Arr I Menu) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
                                        (GermKit.U.standard (Type _)) Transfer.Prog.empty I) m) (Arr I (fixed (Reader → Prop))) (fun i => ⟨⟨PUnit.unit, q2 (q13.run i)⟩, q14 i⟩) q19 q18 :); (Transfer.doneBase q13.stage _ q20 :) :);
                                        (Transfer.discharge _ _ (Arr I Menu) _ _ q12 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q22 :)
                                      exact Transfer.doneClose _ _ q24))) : I ⟶ᵢ fixed (Reader → Prop))
  have h' (m' : Menu) : (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Finset (Reader → Prop)) × ((World → ℝ) → Prop)) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset (Reader → Prop))
    (fun ρ => (World → ℝ) → Prop) Menu (Transfer.Prog.push PUnit.{1} (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) Transfer.Prog.empty s) m')) ↔ ∃ i, m i = m' := by
    (suffices q0 : ∀ (x12 : Finset (Reader → Prop)), ∀ {x13 : Type u_1}, ∀ (x14 : x13 → (World → ℝ) → Prop), (∀ (x : Reader → Prop), @Iff (x ∈ x12) (@Exists x13 (fun (i : x13) => @Eq (Reader → Prop)
       (x14 i) x))) → ∀ (m' : (World → ℝ) → Prop), m' ∈ x12 ↔ ∃ i, x14 i = m' from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := GermKit.U.standard Type
        let q20 := Arr I Menu
        let q25 := fixed (Reader → Prop)
        let q33 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → (World → ℝ) → Prop) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) m
        let q34 := Arr I q25
        have q58 := fun (q35 : ShelfModel.Stage) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q35) (@Transfer.tr_std q35 Type World) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q39 (@Transfer.tr_std q35 Type ℝ) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q35) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed Prop) _ (fun i => Prop) q42
          (@Transfer.tr_std q35 Type Prop) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q56 := (fun (q36 : ShelfModel.Sample → Type u_1) (q37 : Rep q35 I q36) =>
          have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q36 (@Transfer.Prog.models_empty q35) q37 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Menu _ (fun i =>
          (World → ℝ) → Prop) q38 q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q55 := (fun (q47 : Reidx q35) (q48 : (i : ShelfModel.Sample) → q36 (q47.run i) → (World → ℝ) → Prop)
          (q49 : Rep q47.stage m q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q36 (q47.run i)) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q37 q47) :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q25 _ (fun i => Reader → Prop) q50 (@Transfer.tr_std q47.stage Type (Reader → Prop)) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → (World → ℝ) → Prop) q20 _ m _ q48 q50 q49 :); have q54 := (@Transfer.Prog.fits q47.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → (World → ℝ) → Prop)) (fun ρ =>
          ρ.1.2 → (World → ℝ) → Prop) (fun ρ => ρ.2) q33 q34 (fun i => ⟨⟨PUnit.unit, q36 (q47.run i)⟩, q48 i⟩) q53 q52 :); (Transfer.doneBase q47.stage _ q54 :) :); (Transfer.discharge _ _ q20 _ _ q46 q55 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type (u_1 + 1)) (Type u_1)) q56 :)
        have q59 := Transfer.doneClose _ _ q58
        let q60 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → (World → ℝ) → Prop)) (fun ρ => ρ.1.2 → (World → ℝ) → Prop) (fun ρ => ρ.2) q33 q34 q59
        have q112 := fun (q1 : ShelfModel.Stage) => have q2 := (@Transfer.tr_std q1 Type (Finset (Reader → Prop)) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1)
          (@Transfer.tr_std q1 Type World) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q9 (@Transfer.tr_std q1 Type ℝ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
          (fixed Prop) _ (fun i => Prop) q12 (@Transfer.tr_std q1 Type Prop) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q111 := (fun (q3 : ShelfModel.Sample → Finset (Reader → Prop))
          (q4 : Rep q1 s q3) => have q109 := (fun (q5 : ShelfModel.Sample → Type u_1) (q6 : Rep q1 I q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q5
          (@Transfer.Prog.models_empty q1) q6 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Menu _ (fun i => (World → ℝ) → Prop) q7 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :);
          have q108 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → q5 (q17.run i) → (World → ℝ) → Prop) (q19 : Rep q17.stage m q18) => have q70 := (fun (q21 : Hy (Reader → Prop)) (q22 : Reidx q17.stage)
          (q23 : ShelfModel.Sample → Reader → Prop) (q24 : Rep q22.stage q21 q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) _ s _ (fun i => q3 (q17.run (q22.run i)))
          (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q4 q17) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Reader → Prop) q25 _ q21 _ q23 q26 q24 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2 ∈ ρ.1.2) _ _ q27 :); have q68 := (fun (q29 : Obj.El I) (q30 : Reidx q22.stage) (q31 : (i : ShelfModel.Sample) → q5 (q17.run (q22.run (q30.run i)))) (q32 : Rep q30.stage q29 q31) =>
          have q61 := (Transfer.Prog.rep_read _ _ _ _ _ q59 _ (@Transfer.Prog.models_push _ _ _ q20 _ m _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx
          (Rep.reidx q6 q17) q22) q30)) (@Rep.reidx _ q20 _ m _ (@Rep.reidx _ q20 _ m q18 q19 q22) q30)) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q5 (q17.run (q22.run
          (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q22) q30) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q25 _ (fun i => Reader → Prop) q62
          (@Transfer.tr_std q30.stage Type (Reader → Prop)) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q34 _ q60 _ (fun i => q18 (q22.run (q30.run i))) q63 q61 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) I _ q29 _ q31 q64 q32 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q25 q60 q29) _ q65 :); (Transfer.tr_eq _ _ (ieval q60 q29) _ _ _ q66 (Rep.reidx q24 q30) :) :); have q69 := (Transfer.tr_ex _ _
          (fun i => ieval q60 i = q21) (fun i i_1 => q18 (q22.run i) i_1 = q23 i) (Rep.reidx (Rep.reidx q6 q17) q22) q68 :); (Transfer.tr_iff _ _ _ _ q28 q69 :) :); have q71 := (Transfer.tr_all _ _ (fun x => Transfer.Prog.readProp
          ((_ : (_ : PUnit.{1}) × Finset (Reader → Prop)) × (Reader → Prop)) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Finset (Reader → Prop)) (fun ρ => Reader → Prop) q25 (Transfer.Prog.push PUnit.{1} (fun ρ => Finset
          (Reader → Prop)) (fixed (Finset (Reader → Prop))) Transfer.Prog.empty s) x) ↔ ∃ i, ieval q60 i = x) (fun i x => x ∈ q3 (q17.run i) ↔ ∃ i_1, q18 i i_1 = x) (@Transfer.tr_std q17.stage Type (Reader → Prop)) q70 :); have q107 := (fun
          (q72 : Reidx q17.stage) (q73 : ∀ (i : ShelfModel.Sample) (x : Reader → Prop), x ∈ q3 (q17.run (q72.run i)) ↔ ∃ i_1, q18 (q72.run i) i_1 = x) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Worlds _ (fun i =>
          World) (@Transfer.Prog.models_empty q72.stage) (@Transfer.tr_std q72.stage Type World) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q74 (@Transfer.tr_std q72.stage Type ℝ) :);
          have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q72.stage) q76 :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed Prop) _ (fun i => Prop) q77 (@Transfer.tr_std q72.stage Type Prop) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :);
          have q82 := (Transfer.Prog.models_push _ (fun ρ => Finset (Reader → Prop)) (fixed (Finset (Reader → Prop))) _ s _ (fun i => q3 (q17.run (q72.run i))) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx (Rep.reidx q4 q17) q72) :);
          have q106 := (fun (q80 : ShelfModel.Sample → (World → ℝ) → Prop) (q81 : Rep q72.stage m' q80) => have q83 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ m' _ q80 q82 q81 :);
          have q84 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q83 :); have q101 := (fun (q85 : Obj.El I) (q86 : Reidx q72.stage) (q87 : (i : ShelfModel.Sample) → q5 (q17.run (q72.run (q86.run i))))
          (q88 : Rep q86.stage q85 q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q5 (q17.run (q72.run (q86.run i)))) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q6 q17) q72) q86) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q86.stage) (@Transfer.tr_std q86.stage Type World) :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q90 (@Transfer.tr_std q86.stage Type ℝ) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :);
          have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q86.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed Prop) _ (fun i =>
          Prop) q93 (@Transfer.tr_std q86.stage Type Prop) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Menu _ (fun i =>
          (World → ℝ) → Prop) q89 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q20 _ m _ (fun i => q18 (q72.run (q86.run i))) q96 (@Rep.reidx _ q20 _ m _ (@Rep.reidx _ q20 _ m q18 q19 q72) q86) :);
          have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q85 _ q87 q97 q88 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu m q85) _ q98 :); (Transfer.tr_eq _ _ (ieval m q85) _ _ _ q99
          (Rep.reidx q81 q86) :) :); have q102 := (Transfer.tr_ex _ _ (fun i => ieval m i = m') (fun i i_1 => q18 (q72.run i) i_1 = q80 i) (Rep.reidx (Rep.reidx q6 q17) q72) q101 :); have q104 := (fun (q103 : ShelfModel.Sample) => q0 _ _
          (q73 q103) (q80 q103) :); have q105 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q84 q102) q104 :); (Transfer.doneBase q72.stage _ q105 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q79 q106 :) :);
          (Transfer.dischargeProof _ _ _ h _ q71 q107 :) :); (Transfer.discharge _ _ q20 _ _ q16 q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q109 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ q2 q111 :)
        exact Transfer.doneClose _ _ q112); rename_i qc0; clear I select qc0 m v s hs h m'; intro s I m h m')
    exact h m'
  obtain ⟨p,hp⟩ := spec.opt s hs (S.often.mono (fun t ht m' hm => by
    obtain ⟨i,rfl⟩ := (h' m').mp hm
    exact ⟨(v i).nonempty,fun r hr => (((v i).safe r hr).guard l t ht).box⟩))
  refine ⟨p,fun i => ?_⟩
  obtain ⟨mem,win⟩ := hp _ ((h' _).mpr ⟨i,rfl⟩)
  exact (v i).winner mem (fun g hg mg => (win g hg).res l mg)

/-- Simultaneous internal attainment. -/
theorem attain [Testable I] {m : I ⟶ᵢ Menu} {x : I → G.R}
    (o : ∀ i, Offers S (m i) (x i)) :
    ∃ p : I ⟶ᵢ Read, ∀ i, p i ∈ m i ∧ master.eval (p i) =ₐ[G.v] (x i).val := by
  obtain ⟨p,hp⟩ := select m (fun i => (o i).viable)
  exact ⟨icomp p m,fun i => by rw [icomp_apply]; exact ⟨(hp i).mem, (hp i).attains (o i)⟩⟩

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
