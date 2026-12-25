-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Scale
public import OAI.NumberTheory.EllipticRank.Oracle.Spec
import all OAI.NumberTheory.RankCircuits.ScaleSeq

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.ScaleSeq
open NSA Growth

variable {x y : ℝˢ}

/-- Taking one log preserves Archimedean equivalence. -/
private lemma step (_ : x ≼ hexp y) (_ : hexp y ≼ x) (_ : 0 < x)
    (_ : 0 < y) (_ : 1 ≺ y) :
    hlog x ≼ y ∧ y ≼ hlog x ∧ 0 < hlog x := by
  have pos : 0 < hexp y := by (suffices q0 : ∀ {y : ℝ}, 0 < Real.exp y from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q11 := (fun
                                    (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 y q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                    have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 y) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp y) _ (fun i => Real.exp (q2 i)) q4 q6 :);
                                    have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => @q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                  exact Transfer.doneClose _ _ q13); rename_i qc4 qc3 _ qc1 qc0; clear y step qc4 qc3 qc1 qc0; intro y); exact Real.exp_pos _
  have big := hexp_fast y ‹_› ‹_›
  have l : hexp y ≤ x ^2 := by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 qi2 _ _
                                let q2 := x ^ 2
                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                have q10 := fun (q8 : Tropic.Good q5 false false x) => @Iff.mp (0 < x) (¬Tropic.Good q5 true true x) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) x) qi2 (Tropic.Step.of_zero q5 x true q8)
                                have q11 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => x) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                  Tropic.Op.sub q5 (hexp y) q2)) }) 2 x 13 rfl rfl
                                have q12 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => x) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                  Tropic.Op.sub q5 (hexp y) q2)) }) 3 q2 13 rfl rfl
                                have q13 := Tropic.Mag.ofPow _ _ _ _ q11 _ _ q12 _ (@Eq.refl (Obj.El (fixed ℝ)) q2) q10
                                have q14 := Tropic.Mag.ofUnit _ _ y _ (Tropic.Mag.negUnit _ _ _ q13)
                                have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ y _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 13 rfl rfl))) _ q14
                                have q16 := @Iff.mp _ (¬Tropic.Cmp q5 y (hexp y) (Tropic.Step.one q5)) (Iff.refl (¬Grow y (hexp y) 1)) big
                                let q17 := Tropic.Step.two q5
                                have q18 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q5 _ 1 _ 13 rfl rfl) _ _ q11 qi1 (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q5 y)
                                have q20 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 13 rfl rfl) q2 _ q12 _ _ (@Tropic.spot_intro q5 _ 1 _ 13 rfl rfl)
                                  (@Tropic.Op.subRow q5 _ q2)))
                                have q24 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => x) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                  Tropic.Op.sub q5 (hexp y) q2)) }) 4 (Tropic.Op.sub q5 (hexp y) q2) 13 rfl rfl
                                have q26 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => x) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                  Tropic.Op.sub q5 (hexp y) q2)) }) 1 (hexp y) 13 rfl rfl
                                have q31 := fun (q28 : Tropic.Good q5 true true q2) => have q29 := (Tropic.Step.of_zero q5 x true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 x q2 1 (@Eq.refl (Obj.El (fixed ℝ)) q2))
                                  (@Tropic.Step.sign_zero q5 q2 (@Tropic.Step.pow_even q5 x q2 1 (@Eq.refl (Obj.El (fixed ℝ)) q2)) q28)) :);
                                  (@Iff.mp (0 < x) (¬Tropic.Good q5 true true x) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) x) qi2 q29 :)
                                have q37 := fun (q34 : Tropic.Good q5 false false q2) => have q35 := (Tropic.Step.of_zero q5 x true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 x q2 1 (@Eq.refl (Obj.El (fixed ℝ)) q2)) q34) :);
                                  (@Iff.mp (0 < x) (¬Tropic.Good q5 true true x) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) x) qi2 q35 :)
                                have q40 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => x) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                  Tropic.Op.sub q5 (hexp y) q2)) }) 0 (Tropic.Step.one q5) 13 rfl rfl
                                have q41 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => x) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                  Tropic.Op.sub q5 (hexp y) q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus
                                  (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
                                have q43 := fun (q1 : ¬hexp y ≤ q2) => have q23 := (fun (q21 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (hexp y) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 _ q21)) :);
                                  have q25 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q24 (Classical.byContradiction q23) :); have q33 := (fun (q19 : ¬Tropic.Cmp q5 q17 q2 (hexp y)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q26 q19) (Tropic.Pack.spot (Nat.pow 13 4)) q25 :); (Tropic.Lin.finish q5
                                  ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => x) (Tropic.fork q5 3 (fun h => q2) fun h => Tropic.Op.sub q5
                                  (hexp y) q2)) }) true q2 true (Tropic.Pack.spot (Nat.pow 13 3)) q12 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot
                                  (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.spot (Nat.pow 13 4))))
                                  (Tropic.Lin.plus _ _ _ _ _ q20 _ q27) 0 (@Tropic.checked q5 _ _ 13 rfl rfl) q31 :) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q5 _ 1 _ 13 rfl rfl)
                                  (Classical.byContradiction q33) q37 (Tropic.Mag.twoMark q5 y) :); have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q18 2) _ q38 :);
                                  have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q26 q16 q7 _ (Tropic.Mag.plus _ _ _ _ q15 _ q39) q41 :); (Tropic.Mag.finish _ _ q42 :)
                                exact Classical.byContradiction q43)
  have r : x ≤ (hexp y)^2 := by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _ qi2 _ _
                                 let q2 := hexp y ^ 2
                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                 have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                 have q8 := @Iff.mp _ (¬Tropic.Cmp q5 y (hexp y) (Tropic.Step.one q5)) (Iff.refl (¬Grow y (hexp y) 1)) big
                                 have q9 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => x) fun h =>
                                   Tropic.Op.sub q5 x q2)) }) 1 (hexp y) 11 rfl rfl
                                 have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => x)
                                   fun h => Tropic.Op.sub q5 x q2)) }) 2 q2 11 rfl rfl
                                 have q11 := Tropic.Mag.ofPow _ _ _ _ q9 _ _ q10 _ (@Eq.refl (Obj.El (fixed ℝ)) q2) (Tropic.Step.cmp_z _ _ _ _ q8)
                                 have q12 := Tropic.Mag.ofUnit _ _ y _ (Tropic.Mag.negUnit _ _ _ q11)
                                 have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ y _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl))) _ q12
                                 have q16 := fun (q14 : Tropic.Good q5 false false x) => @Iff.mp (0 < x) (¬Tropic.Good q5 true true x) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) x) qi2 (Tropic.Step.of_zero q5 x true q14)
                                 let q17 := Tropic.Step.two q5
                                 have q18 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q5 _ 3 x 11 rfl rfl) _ _ q9 qi1 q16 (Tropic.Mag.twoMark q5 y)
                                 have q20 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q2 _ q10 x _ (@Tropic.spot_intro q5 _ 3 x 11 rfl rfl)
                                   (@Tropic.Op.subRow q5 x q2)))
                                 have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => x)
                                   fun h => Tropic.Op.sub q5 x q2)) }) 4 (Tropic.Op.sub q5 x q2) 11 rfl rfl
                                 have q26 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => x)
                                   fun h => Tropic.Op.sub q5 x q2)) }) 3 x 11 rfl rfl
                                 have q30 := fun (q28 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z _ _ _ _ q8 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q2 1 (@Eq.refl (Obj.El (fixed ℝ)) q2)) (@Tropic.Step.sign_zero q5 q2
                                   (@Tropic.Step.pow_even q5 _ q2 1 (@Eq.refl (Obj.El (fixed ℝ)) q2)) q28))
                                 have q35 := fun (q33 : Tropic.Good q5 false false q2) => Tropic.Step.cmp_z _ _ _ _ q8 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q2 1 (@Eq.refl (Obj.El (fixed ℝ)) q2)) q33)
                                 have q38 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => x)
                                   fun h => Tropic.Op.sub q5 x q2)) }) 0 (Tropic.Step.one q5) 11 rfl rfl
                                 have q39 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => x) fun h =>
                                   Tropic.Op.sub q5 x q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 11 2))))))) 11 rfl rfl
                                 have q41 := fun (q1 : ¬x ≤ q2) => have q23 := (fun (q21 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 x q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 x q2) (@Tropic.Step.sign_cover q5 _ q21)) :);
                                   have q25 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q24 (Classical.byContradiction q23) :); have q32 := (fun (q19 : ¬Tropic.Cmp q5 q17 q2 x) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q26 q19) (Tropic.Pack.spot (Nat.pow 11 4)) q25 :); (Tropic.Lin.finish q5
                                   ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hexp y) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => x) fun h =>
                                   Tropic.Op.sub q5 x q2)) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 2)) q10 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
                                   (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.spot (Nat.pow 11 4))))
                                   (Tropic.Lin.plus _ _ _ _ _ q20 _ q27) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q30 :) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q5 _ 3 x 11 rfl rfl)
                                   (Classical.byContradiction q32) q35 (Tropic.Mag.twoMark q5 y) :); have q37 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q18 _ q36) :);
                                   have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q9 q8 q7 _ q37 q39 :); (Tropic.Mag.finish _ _ q40 :)
                                 exact Classical.byContradiction q41)
  have a : y ≤ 2 * hlog x := by
    (suffices q0 : ∀ {y x : ℝ}, Real.exp y ≤ x ^ OfNat.ofNat (nat_lit 2) → OfNat.ofNat (nat_lit 0) < Real.exp y → y ≤ Nat.cast (nat_lit 2) * Real.log x from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        have q10 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 x
        have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 y q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 y) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hexp y) _ (fun i => Real.exp (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q37 := (fun
          (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 x q5) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (x ^ 2 :) _
          (fun i => q5 i ^ 2 :) q9 (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q11) :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q36 := (fun (q14 : Reidx q1) (q15 : (∀ (i : ShelfModel.Sample), Real.exp
          (q2 (q14.run i)) ≤ q5 (q14.run i) ^ 2 :)) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage ℝ 0) :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 y) _ q17 :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hexp y) _ (fun i => Real.exp (q2 (q14.run i))) q16 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :); have q35 := (fun
          (q21 : Reidx q14.stage) (q22 : ∀ (i : ShelfModel.Sample), 0 < Real.exp (q2 (q14.run (q21.run i)))) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ (fun i => q2 (q14.run (q21.run i)))
          (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q14) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q21.stage)
          (@Transfer.tr_std q21.stage ℝ (Nat.cast 2)) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q5 (q14.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q6 q14) q21) :);
          have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 x) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog x) _ (fun i => Real.log (q5 (q14.run (q21.run i)))) q25 q27 :);
          have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 (hlog x)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (2 * hlog x) _ (fun i => Nat.cast 2 * Real.log (q5 (q14.run
          (q21.run i)))) q23 q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q33 := (fun (q32 : ShelfModel.Sample) => q0 (q15 (q21.run q32)) (q22 q32) :); (Transfer.doneBase q21.stage _
          (Transfer.finish _ _ q31 q33) :) :); (Transfer.dischargeProof _ _ _ pos _ q20 q35 :) :); (Transfer.dischargeProof _ _ _ l _ q13 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q37 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q39 :)
        exact Transfer.doneClose _ _ q41); rename_i qc4 qc3 qc2 qc1 qc0; clear x y step qc4 qc3 qc2 qc1 qc0 pos big l r; intro y x l pos)
    simpa using Real.log_le_log pos l
  have p : 0 < x := by (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 _ _
                        exact Classical.byContradiction (fun (q1 : ¬0 < x) => q1 qi1))
  have b : hlog x ≤ 2 * y := by
    (suffices q0 : ∀ {x y : ℝ}, x ≤ Real.exp y ^ OfNat.ofNat (nat_lit 2) → OfNat.ofNat (nat_lit 0) < x → Real.log x ≤ Nat.cast (nat_lit 2) * y from (by
        set_option backward.isDefEq.respectTransparency false in
        have q7 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (hexp y)
        have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q32 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 y q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
          (hexp._proof_1 y) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp y) _ (fun i => Real.exp (q4 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (hexp y ^ 2 :) _ (fun i => Real.exp (q4 i) ^ 2 :) q6 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q10) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q31 := (fun (q13 : Reidx q1)
          (q14 : (∀ (i : ShelfModel.Sample), q2 (q13.run i) ≤ Real.exp (q4 (q13.run i)) ^ 2 :)) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q13.stage)
          (@Transfer.tr_std q13.stage ℝ 0) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q13.run i)) q15 (Rep.reidx q3 q13) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 < ρ.2) _ _ q16 :); have q30 := (fun (q18 : Reidx q13.stage) (q19 : ∀ (i : ShelfModel.Sample), 0 < q2 (q13.run (q18.run i))) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q13.run
          (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q13) q18) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 x) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (hlog x) _ (fun i => Real.log (q2 (q13.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q21 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 y) _
          (@Transfer.Prog.models_push _ _ _ _ _ y _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std _ ℝ _)) (@Rep.reidx _ _ _ y _ (@Rep.reidx q1 _ _ y q4 q5 q13) q18)) :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (2 * y) _ (fun i => Nat.cast 2 * q4 (q13.run (q18.run i))) q22 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q28 := (fun
          (q27 : ShelfModel.Sample) => q0 (q14 (q18.run q27)) (q19 q27) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeProof _ _ _ p _ q17 q30 :) :);
          (Transfer.dischargeProof _ _ _ r _ q12 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q34 :)
        exact Transfer.doneClose _ _ q36); rename_i qc4 qc3 qc2 qc1 qc0; clear x y step qc4 qc3 qc2 qc1 qc0 pos big l r a p; intro x y r p)
    simpa using Real.log_le_log p r
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   have q5 := Tropic.Op.scaleMul q4 2 y (2 * y) 1 2 rfl (Tropic.Op.castRow q4 2)
   let q6 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 2 * y) (Tropic.fork q4 1 (fun h => y) fun h => Tropic.Op.sub q4 (hlog x) (2 * y))) (Tropic.fork q4 3 (fun h => hlog x) (Tropic.fork q4 4
     (fun h => 2 * hlog x) fun h => Tropic.Op.sub q4 y (2 * hlog x))) }
   have q7 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q6 0 (2 * y) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q6 1 y 11 rfl rfl) _ _ q5
   have q8 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ (@Tropic.Lin.radd q4 q6 _ _ (@Tropic.spot_intro q4 q6 2 _ 11 rfl rfl) _ _ (Tropic.spot_intro q4 q6 0 (2 * y) 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q6 3 _ 11 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))
   have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q6 _ (@Tropic.Lin.rscale q4 q6 _ _ (@Tropic.spot_intro q4 q6 4 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q6 3 _ 11 rfl rfl) 1 2 (@Tropic.Op.scaleMul q4 _ _ _ 1 2 rfl
     (Tropic.Op.castRow q4 2)))) _ (@Tropic.Lin.radd q4 q6 _ _ (@Tropic.spot_intro q4 q6 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q6 4 _ 11 rfl rfl) y _ (Tropic.spot_intro q4 q6 1 y 11 rfl rfl) (@Tropic.Op.subRow q4 y _))
   have q14 := Tropic.spot_intro q4 q6 5 (Tropic.Op.sub q4 y (2 * hlog x)) 11 rfl rfl
   have q15 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 y (2 * hlog x))) (Tropic.Op.leSub q4 y (2 * hlog x)) a
   have q19 := fun (q10 : ¬Tropic.Promo q4 true y (hlog x)) => have q12 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q6 3 (hlog x) 11 rfl rfl) q10 :); have q13 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 3))) q12 2 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ y _ _ _ q14 q15) :); have q17 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true y _ q11) _ q16 :); (Tropic.Lin.finish q4 q6 true y true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q6 1 y 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 3))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q17 0 (@Tropic.checked q4 q6 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ y) qi1) :)
   have q20 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q19)
   have q21 := @And.intro (Grow 2 y (hlog x)) _ q20 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) (@Tropic.Step.promo_sign q4 y _ _ (Classical.byContradiction q19)))
   have q25 := Tropic.spot_intro q4 q6 2 (Tropic.Op.sub q4 (hlog x) (2 * y)) 11 rfl rfl
   have q26 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hlog x) (2 * y))) (Tropic.Op.leSub q4 (hlog x) (2 * y)) b
   have q29 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q19)
   have q31 := fun (q1 : ¬(Grow 2 (hlog x) y ∧ Grow 2 y (hlog x) ∧ 0 < hlog x)) => have q22 := (fun (q9 : Tropic.Cmp q4 (Tropic.Step.two q4) (hlog x) y) => q1 (@And.intro (Grow 2 (hlog x) y) _ q9 q21) :);
     have q23 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q6 1 y 11 rfl rfl) q22 :); have q24 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q23 2 :);
     have q27 := (Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ (hlog x) _ _ _ q25 q26) :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true
     (hlog x) _ q8) _ q27 :); (Tropic.Lin.finish q4 q6 true (hlog x) true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                 (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                 (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 2))))) q28 0 (@Tropic.checked q4 q6 _ 11 rfl rfl) q29 :)
   exact Classical.byContradiction q31)

lemma log_horizon : hlog horizonH ≼ logHorizonCore ∧
    logHorizonCore ≼ hlog horizonH ∧ 0 < hlog horizonH := by
  have p := logHorizonCore_pos
  have t := Slack_horizon_gap (show 0 < 1 from by decide)
  have pp : 0 < hexp logHorizonCore := by (suffices q0 : ∀ (capture : ℝ), 0 < Real.exp capture from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                                have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 logHorizonCore q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ logHorizonCore _ q2
                                                (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 logHorizonCore) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                (hexp logHorizonCore) _ (fun i => Real.exp (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun
                                                (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                              exact Transfer.doneClose _ _ q13); intro capture); exact Real.exp_pos _
  have b := hexp_fast _ p (by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                               have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Slack 1) logHorizonCore (Tropic.Step.one q5)) (@Iff.refl _) t
                               have q9 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => logHorizonCore }) 0 (Tropic.Step.one q5) 5 rfl rfl
                               have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => logHorizonCore }) 1 logHorizonCore 5 rfl rfl
                               have q12 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => logHorizonCore }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                               have q14 := fun (q1 : ¬Much 2 1 logHorizonCore) => have q6 := (fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) logHorizonCore (Tropic.Step.one q5)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :);
                                 have q8 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q6) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q11 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q9 (Classical.byContradiction q6)
                                 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 (Slack 1)) :); have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q10 q7 q8 _ q11 q12 :); (Tropic.Mag.finish _ _ q13 :)
                               exact Classical.byContradiction q14))
  apply step <;> (first
                  | (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     have q5 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hexp logHorizonCore) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => hexp logHorizonCore + 1) (Tropic.fork q4 3
                       (fun h => Tropic.Op.sub q4 horizonH (hexp logHorizonCore + 1)) fun h => horizonH)) }) 0 (hexp logHorizonCore) 11 rfl rfl
                     have q6 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hexp logHorizonCore) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => hexp logHorizonCore + 1) (Tropic.fork q4 3
                       (fun h => Tropic.Op.sub q4 horizonH (hexp logHorizonCore + 1)) fun h => horizonH)) }) 1 (Tropic.Step.one q4) 11 rfl rfl
                     have q7 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hexp logHorizonCore) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => hexp logHorizonCore + 1) (Tropic.fork q4 3
                       (fun h => Tropic.Op.sub q4 horizonH (hexp logHorizonCore + 1)) fun h => horizonH)) }) 2 (hexp logHorizonCore + 1) 11 rfl rfl
                     have q8 := @Eq.refl (Obj.El (fixed ℝ)) (hexp logHorizonCore + 1)
                     have q9 := Tropic.Op.subRow q4 horizonH (hexp logHorizonCore + 1)
                     have q10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q9
                     have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q8) _ q10
                     have q12 := Tropic.Lin.ofSmall _ _ true _ true _ _ q6 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ horizon_inf))
                     have q13 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true horizonH _ q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q12
                     have q14 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hexp logHorizonCore) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => hexp logHorizonCore + 1)
                       (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 horizonH (hexp logHorizonCore + 1)) fun h => horizonH)) }) 3 (Tropic.Op.sub q4 horizonH (hexp logHorizonCore + 1)) 11 rfl rfl
                     have q15 := Tropic.Op.leSub q4 horizonH (hexp logHorizonCore + 1)
                     have q16 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 horizonH (hexp logHorizonCore + 1))) q15 (@And.right _ _ horizonH_bounds)
                     have q19 := fun (q1 : ¬Grow 2 horizonH (hexp logHorizonCore)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q5 q1) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ horizonH _ _ _ q14 q16) :);
                       (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hexp logHorizonCore) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => hexp logHorizonCore + 1) (Tropic.fork q4 3
                          (fun h => Tropic.Op.sub q4 horizonH (hexp logHorizonCore + 1)) fun h => horizonH)) }) true horizonH true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q17) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _)
                       (@And.left _ _ horizon_inf)) :)
                     exact Classical.byContradiction q19)
                  | (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hexp logHorizonCore) horizonH) (Tropic.fork q4 1 (fun h => horizonH) fun h =>
                       hexp logHorizonCore) }) 1 horizonH 7 rfl rfl
                     have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hexp logHorizonCore) horizonH) (Tropic.fork q4 1 (fun h => horizonH) fun h => hexp logHorizonCore) }) 0 (Tropic.Op.sub q4
                       (hexp logHorizonCore) horizonH) 7 rfl rfl
                     have q7 := Tropic.Op.leSub q4 (hexp logHorizonCore) horizonH
                     have q8 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hexp logHorizonCore) horizonH)) q7 (@And.left _ _ horizonH_bounds)
                     have q9 := Tropic.Lin.ofGood _ _ _ (hexp logHorizonCore) _ _ _ q6 q8
                     have q11 := Tropic.Lin.ofZero _ _ true (hexp logHorizonCore) _ (@Tropic.Lin.radd q4 _ _ _ q6 _ _ q5 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                     have q13 := fun (q1 : ¬Grow 2 (hexp logHorizonCore) horizonH) => have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q5 q1) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 7 0))) q9 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hexp logHorizonCore) horizonH) (Tropic.fork q4 1 (fun h => horizonH) fun h =>
                                                                   hexp logHorizonCore) }) true (hexp logHorizonCore) true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q10) 0 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                                                   (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) pp) :)
                     exact Classical.byContradiction q13)
                  | (set_option backward.isDefEq.respectTransparency false in
                     have q2 := fun (q1 : ¬0 < horizonH) => q1 (And.left horizon_inf)
                     exact Classical.byContradiction q2)
                  | (set_option backward.isDefEq.respectTransparency false in
                     exact Classical.byContradiction (fun (q1 : ¬0 < logHorizonCore) => q1 p))
                  | (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Slack 1) logHorizonCore (Tropic.Step.one q5)) (@Iff.refl _) t
                     have q9 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => logHorizonCore }) 0 (Tropic.Step.one q5) 5 rfl rfl
                     have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => logHorizonCore }) 1 logHorizonCore 5 rfl rfl
                     have q12 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => logHorizonCore }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                     have q14 := fun (q1 : ¬Much 2 1 logHorizonCore) => have q6 := (fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) logHorizonCore (Tropic.Step.one q5)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :);
                       have q8 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q6) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q11 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q9 (Classical.byContradiction q6)
                       (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 (Slack 1)) :); have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q10 q7 q8 _ q11 q12 :); (Tropic.Mag.finish _ _ q13 :)
                     exact Classical.byContradiction q14))



lemma log2_horizon :
    hlog (hlog horizonH) ≼ (Qbits 510000000 : ℝˢ) ∧
    (Qbits 510000000 : ℝˢ) ≼ hlog (hlog horizonH) ∧
    0 < hlog (hlog horizonH) := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := hlog (hlog horizonH)
   let q4 : (Hy ℝ) := hnatCast (Qbits 510000000)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 55)
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
   let q13 : (Obj.El (fixed ℝ)) := 57 / 100000
   let q14 := hlog (Q 510000000)
   let q15 := q13 * q14
   have q16 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q7 57 100000) (Tropic.Op.castRow q7 57)
   have q17 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 100000)
   have q18 := Tropic.Op.scaleMul q7 q13 q14 q15 100000 57 rfl (Tropic.Op.chain _ _ _ _ _ _ _ q16 q17)
   let q19 : (Tropic.Basis q7) := { base := 400571, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q3) (Tropic.fork q7 1 (fun h => q4) fun h => q15)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q14) fun h => Tropic.Op.sub q7 q14 q4)
     (Tropic.fork q7 5 (fun h => 2 * q14) fun h => Tropic.Op.sub q7 q4 (2 * q14))) }
   have q20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q19 2 q15 400571 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q14 400571 rfl rfl) _ _ q18
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ (@Tropic.Lin.rzTimes q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 4 _ 400571 rfl rfl) q4 _ (@Tropic.spot_intro q7 q19 1 q4 400571 rfl rfl) q14 _
     (Tropic.spot_intro q7 q19 3 q14 400571 rfl rfl) (@Tropic.Op.subRow q7 q14 q4)) 57)
   have q24 := Tropic.spot_intro q7 q19 4 (Tropic.Op.sub q7 q14 q4) 400571 rfl rfl
   have q25 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q14 q4)) (Tropic.Op.leSub q7 q14 q4) (@And.left _ _ (@Qbits_cmp _))
   have q26 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 400571 4))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q24 q25) 57
   have q30 := fun (q28 : ¬Tropic.Promo q7 true q14 q15) => Tropic.Lin.finish q7 q19 true q14 true (Tropic.Pack.spot (Nat.pow 400571 3)) (Tropic.spot_intro q7 q19 3 q14 400571 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 400571 2)) 100000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 400571 3)) 57))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 400571 2))) 100000))
     (@Tropic.Lin.plus q7 q19 _ q14 _ (@Tropic.Lin.ofZero q7 q19 _ q14 _ q20) _ (@Tropic.Lin.times q7 q19 _ q14 _ (@Tropic.Lin.ofNotPromo q7 q19 q14 _ q15 _ (Tropic.spot_intro q7 q19 2 q15 400571 rfl rfl) q28) 100000)) 56
     (@Tropic.checked q7 q19 _ 400571 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q14) (@And.left _ _ (@logQ_large _)))
   have q31 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q30)
   have q33 := fun (q10 : ¬Tropic.Cmp q7 q8 q15 q4) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 1 q4 400571 rfl rfl) q10 :); have q23 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 400571 1))) q22 57 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q21) _ (Tropic.Lin.plus _ _ _ _ _ q23 _ q26) :);
     (Tropic.Lin.finish q7 q19 true q15 true (Tropic.Pack.spot (Nat.pow 400571 2)) (@Tropic.spot_intro q7 _ 2 q15 400571 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 400571 2)) 100000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 400571 3)) 57)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 400571 4)) (Tropic.Pack.spot
        (Nat.pow 400571 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 400571 3)))) 57)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 400571 1))) 57) (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 400571 4))) 57))) q27 99999 (@Tropic.checked q7 q19 _ 400571 rfl rfl) q31 :)
   have q38 := Tropic.spot_intro q7 ({ base := 200115, env := Tropic.fork q7 0 (fun h => q15) fun h => q14 }) 0 q15 200115 rfl rfl
   have q43 := fun (q34 : ¬0 < q15) => have q37 := (fun (q35 : ¬Tropic.Good q7 true true q15) => q34 (@Iff.mpr _ _ (@Tropic.Op.ltNot q7 _ q15) q35) :); have q39 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q38 (Classical.byContradiction q37) :);
     have q40 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 0))) q39 100000 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ q14 _ (@Tropic.Lin.rscale q7 _ q15 _
     (@Tropic.spot_intro q7 _ 0 q15 200115 rfl rfl) q14 _ (@Tropic.spot_intro q7 _ 1 q14 200115 rfl rfl) 100000 57 q18)) _ q40 :);
     (Tropic.Lin.finish q7 ({ base := 200115, env := Tropic.fork q7 0 (fun h => q15) fun h => q14 }) true q14 true (Tropic.Pack.spot (Nat.pow 200115 1)) (@Tropic.spot_intro q7 _ 1 q14 200115 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 0)) 100000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 1)) 57))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 200115 0))) 100000)) q41 56 (@Tropic.checked q7 _ _ 200115 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q14) (@And.left _ _ (@logQ_large _))) :)
   let q45 := Tropic.Step.one q7
   have q46 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q14 q45) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@logQ_large _)))
   have q49 := fun (q47 : Tropic.Good q7 false false q45) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q47)
   have q53 := Tropic.spot_intro q7 ({ base := 200115, env := Tropic.fork q7 0 (fun h => q45) (Tropic.fork q7 1 (fun h => q14) fun h => q15) }) 2 q15 200115 rfl rfl
   have q54 := Tropic.spot_intro q7 ({ base := 200115, env := Tropic.fork q7 0 (fun h => q45) (Tropic.fork q7 1 (fun h => q14) fun h => q15) }) 1 q14 200115 rfl rfl
   have q55 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rscale _ _ _ _ q53 _ _ q54 _ _ q18)
   have q58 := fun (q52 : ¬Tropic.Promo q7 true q14 q15) => have q56 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 2))) (@Tropic.Lin.ofNotPromo q7 _ q14 _ q15 _ q53 q52) 100000 :);
     (Tropic.Lin.finish q7 ({ base := 200115, env := Tropic.fork q7 0 (fun h => q45) (Tropic.fork q7 1 (fun h => q14) fun h => q15) }) true q14 true (Tropic.Pack.spot (Nat.pow 200115 1)) (@Tropic.spot_intro q7 _ 1 q14 200115 rfl rfl)
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 2)) 100000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 1)) 57))) (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 200115 2))) 100000)) (Tropic.Lin.plus _ _ _ _ _ q55 _ q56) 56 (@Tropic.checked q7 _ _ 200115 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q14) (@And.left _ _ (@logQ_large _))) :)
   have q59 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58)
   let q61 := Tropic.Step.zero q7
   have q63 := fun (q60 : Tropic.Good q7 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q7 true true q14) (Tropic.Op.ltNot q7 q61 q14) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q7 q14 true q60)
   have q64 := Tropic.spot_intro q7 ({ base := 200115, env := Tropic.fork q7 0 (fun h => q45) (Tropic.fork q7 1 (fun h => q14) fun h => q15) }) 0 q45 200115 rfl rfl
   have q67 := Tropic.checked q7 ({ base := 200115, env := Tropic.fork q7 0 (fun h => q45) (Tropic.fork q7 1 (fun h => q14) fun h => q15) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 200115 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 200115 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 200115 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 200115 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 1)))))) 200115 rfl rfl
   have q69 := fun (q44 : ¬Much 2 1 q15) => have q51 := (fun (q50 : ¬Tropic.Cmp q7 q8 q15 q45) => q44 (@Iff.mpr _ _ (@Iff.refl _) q50) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ q64 (Classical.byContradiction q51)
     (Tropic.Step.cmp_link _ q8 _ _ q59 q63) (Tropic.Mag.rootMark q7 q8) :); have q66 := (Tropic.Mag.plus _ _ _ _ q65 _ (@Tropic.Mag.weak q7 _ q8 q8 q14 _ q54 q15 _ q53 q59 q63 (Tropic.Mag.rootMark q7 q8)) :);
     have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ q64 _ _ q54 q46 q49 _ q66 q67 :); (Tropic.Mag.finish _ _ q68 :)
   have q70 := step (@And.left _ _ log_horizon) (@And.left _ _ (@And.right _ _ log_horizon)) (@And.right _ _ (@And.right _ _ log_horizon)) (Classical.byContradiction q43) (Classical.byContradiction q69)
   have q73 := fun (q71 : Tropic.Good q7 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 q61 q3) (@And.right _ _ (@And.right _ _ q70)) (Tropic.Step.of_zero q7 q3 true q71)
   have q74 := Tropic.Step.cmp_link q7 q8 q3 q15 (And.left q70) q73
   have q75 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q74
   have q77 := fun (q9 : ¬Tropic.Cmp q7 q8 q3 q4) => have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q4 400571 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 0 q3 400571 rfl rfl) q9 q75 _ (@Tropic.Mag.plus q7 q19 q8 _
     (@Tropic.Mag.weak q7 q19 q8 q8 q3 _ (@Tropic.spot_intro q7 q19 0 q3 400571 rfl rfl) q15 _ (Tropic.spot_intro q7 q19 2 q15 400571 rfl rfl) (And.left q70) q73 (Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 q19 q8 q8 q15 _
     (Tropic.spot_intro q7 q19 2 q15 400571 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 1 q4 400571 rfl rfl) (Classical.byContradiction q33) q74 (Tropic.Mag.rootMark q7 q8))) (@Tropic.checked q7 q19 _ 400571 rfl rfl) :);
     (Tropic.Mag.finish _ _ q76 :)
   have q81 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q19 2 q15 400571 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q3 400571 rfl rfl) (@And.left _ _ (@And.right _ _ q70)) q74 (Tropic.Mag.rootMark q7 q8)
   have q83 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 q19 _ _ (@Tropic.spot_intro q7 q19 5 _ 400571 rfl rfl) q14 _ (Tropic.spot_intro q7 q19 3 q14 400571 rfl rfl) 1 2 (@Tropic.Op.scaleMul q7 _ q14 _ 1 2 rfl
     (@Tropic.Op.castRow q7 2)))
   have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q83 57) _ (@Tropic.Lin.rzTimes q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 6 _ 400571 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 5 _ 400571 rfl rfl) q4 _
     (Tropic.spot_intro q7 q19 1 q4 400571 rfl rfl) (@Tropic.Op.subRow q7 q4 _)) 57)
   have q85 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q19 _ q20 2) _ q84
   have q88 := Tropic.spot_intro q7 q19 6 (Tropic.Op.sub q7 q4 (2 * q14)) 400571 rfl rfl
   have q89 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 (2 * q14))) (@Tropic.Op.leSub q7 q4 _) (@And.right _ _ (@Qbits_cmp _))
   have q90 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 400571 6))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q88 q89) 57
   have q95 := fun (q92 : Tropic.Good q7 true true q4) => have q93 := (Tropic.Step.sign_zero q7 q4 (trop_hnatCast (Qbits 510000000)) q92 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q74 q93 :)
   have q97 := fun (q82 : ¬Tropic.Cmp q7 q8 q4 q15) => have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 2 q15 400571 rfl rfl) q82 :); have q87 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 400571 2))) q86 200000 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q85) _ (Tropic.Lin.plus _ _ _ _ _ q87 _ q90) :);
     (Tropic.Lin.finish q7 q19 true q4 true (Tropic.Pack.spot (Nat.pow 400571 1)) (Tropic.spot_intro q7 q19 1 q4 400571 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 400571 2)) 100000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 400571 3)) 57))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 400571 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 400571 3)) 2)))) 57) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 400571 6)) (Tropic.Pack.spot
        (Nat.pow 400571 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 400571 1)))) 57))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 400571 2))) 200000) (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 400571 6))) 57))) q91 56 (@Tropic.checked q7 q19 _ 400571 rfl rfl) q95 :)
   have q98 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q4 400571 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q15 400571 rfl rfl) (Classical.byContradiction q97) q75 (Tropic.Mag.rootMark q7 q8)
   have q99 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 400571 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 400571 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 400571 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 400571 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 400571 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 400571 1)))))) 400571 rfl rfl
   have q101 := fun (q1 : ¬(Grow 2 q3 q4 ∧ Grow 2 q4 q3 ∧ 0 < q3)) => have q80 := (fun (q5 : Tropic.Cmp q7 q8 q4 q3) => have q78 := (@And.intro (Grow 2 q4 q3) _ q5 (@And.right _ _ (@And.right _ _ q70)) :); have q79 := (@And.intro
     (Grow 2 q3 q4) _ (Classical.byContradiction q77) q78 :); (q1 q79 :) :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q3 400571 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q4 400571 rfl rfl) q80 q73 _
     (Tropic.Mag.plus _ _ _ _ q81 _ q98) q99 :); (Tropic.Mag.finish _ _ q100 :)
   exact Classical.byContradiction q101)

lemma log3_horizon :
    (idx : ℝˢ) ≼ hlog (hlog (hlog horizonH)) ∧
    hlog (hlog (hlog horizonH)) ≼ₐ[(idx : ℝˢ)] 1 ∧
    0 < hlog (hlog (hlog horizonH)) := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast idx
   let q4 := hlog (hlog (hlog horizonH))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q8 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q7 2) (Tropic.Op.oneRow q6)
   let q9 := Tropic.Op.inv q6 2
   let q10 := hlog 2
   let q11 := Tropic.Op.sub q6 q10 q7
   let q12 := X 510000000
   let q13 := q12 * q10
   let q14 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q7) (Tropic.fork q6 2 (fun h => 1 / 2) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 (1 / 2) q10) fun h =>
                                      q10))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q11) (Tropic.fork q6 6 (fun h => q4) fun h => q12)) (Tropic.fork q6 8 (fun h => q13) (Tropic.fork q6 9 (fun h => q3) fun h =>
     Tropic.Op.sub q6 q3 q12))) }
   have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q14 2 (1 / 2) 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q9 21 rfl rfl) _ _ q8
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 21 rfl rfl) 2 1 (@Tropic.Op.scaleInv _ _ 0 1 (@Tropic.Op.castRow _ 2))) _
     (Tropic.Lin.rzTimes _ _ _ q15 2)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 5 q11 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) (Tropic.Op.subRow q6 q10 q7)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 3 _ 21 rfl rfl) q10 _ (@Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2
     (1 / 2) 21 rfl rfl) (@Tropic.Op.subRow q6 _ q10)) 2) _ q17
   have q19 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
   let q23 := Tropic.Step.two q6
   let q27 := Tropic.Step.zero q6
   have q28 := @congrArg _ Prop _ _ (fun _a => Grow 2 (hlog (hlog horizonH)) _a ∧ Grow 2 _a (hlog (hlog horizonH)) ∧ 0 < hlog (hlog horizonH)) (Eq.symm (X_exp 510000000))
   let q30 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q31 := Tropic.Step.one q30
   have q32 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q30 q31 2) (Tropic.Op.oneRow q30)
   let q33 := Tropic.Op.inv q30 2
   let q34 : (Tropic.Basis q30) := { base := 9, env := Tropic.fork q30 2 (Tropic.fork q30 0 (fun h => 1 / 2) (Tropic.fork q30 1 (fun h => q33) fun h => Tropic.Op.sub q30 (1 / 2) q10)) (Tropic.fork q30 4 (Tropic.fork q30 3 (fun h => q10)
     fun h => Tropic.Op.sub q30 q3 q12) (Tropic.fork q30 5 (fun h => q12) fun h => q3)) }
   have q35 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q30 q34 0 (1 / 2) 9 rfl rfl) _ _ (Tropic.spot_intro q30 q34 1 q33 9 rfl rfl) _ _ q32
   have q36 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q30 q34 2 _ 9 rfl rfl) _ _ (Tropic.spot_intro q30 q34 3 q10 9 rfl rfl) _ _ (Tropic.spot_intro q30 q34 0 (1 / 2) 9 rfl rfl) (Tropic.Op.subRow q30 (1 / 2) q10)
   have q37 := Tropic.Lin.ofZero _ _ true q33 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q36)
   have q42 := Tropic.spot_intro q30 q34 4 (Tropic.Op.sub q30 q3 q12) 9 rfl rfl
   have q43 := @Iff.mp _ (Tropic.Good q30 true true (Tropic.Op.sub q30 q3 q12)) (Tropic.Op.leSub q30 q3 q12) (@And.left _ _ (@X_est _))
   have q47 := fun (q40 : ¬Tropic.Promo q30 true q3 q12) => have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q30 q34 5 q12 9 rfl rfl) q40 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 5))) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q42 q43) :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q30 q34 _ q3 _ (@Tropic.Lin.radd q30 q34 _ _
     (@Tropic.spot_intro q30 q34 4 _ 9 rfl rfl) q12 _ (@Tropic.spot_intro q30 q34 5 q12 9 rfl rfl) q3 _ (Tropic.spot_intro q30 q34 6 q3 9 rfl rfl) (@Tropic.Op.subRow q30 q3 q12))) _ q44 :);
     (Tropic.Lin.finish q30 q34 true q3 true (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.spot_intro q30 q34 6 q3 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot
        (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) q45 0
        (@Tropic.checked q30 q34 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q30 _ q3) (@And.left _ _ idx_growth)) :)
   have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
   have q51 := fun (q49 : Tropic.Good q30 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q30 true true q3) (Tropic.Op.ltNot q30 (Tropic.Step.zero q30) q3) (@And.left _ _ idx_growth) (Tropic.Step.of_zero q30 q3 true q49)
   let q52 := Tropic.Step.two q30
   have q54 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q30 2)
   have q56 := fun (q53 : Tropic.Good q30 false false q33) => Tropic.Op.scalePos _ _ _ _ q54 (Tropic.Step.of_zero _ _ true q53)
   have q60 := fun (q58 : ¬Tropic.Good q30 true false q12) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q47) (Tropic.Step.sign_cover _ _ q58)
   have q71 := Tropic.spot_intro q30 q34 2 (Tropic.Op.sub q30 (1 / 2) q10) 9 rfl rfl
   have q72 := @Iff.mp _ (Tropic.Good q30 true true (Tropic.Op.sub q30 (1 / 2) q10)) (Tropic.Op.leSub q30 (1 / 2) q10) (@And.left _ _ hlog_two)
   have q75 := fun (q29 : ¬0 < q13) => have q64 := (fun (q62 : ¬Tropic.Good q30 true true q13) => q29 (@Iff.mpr _ _ (@Tropic.Op.ltNot q30 _ q13) q62) :); have q69 := (fun (q38 : Tropic.Promo q30 true q33 q10) =>
     have q57 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q38) q56 :); have q67 := (fun (q39 : Tropic.Good q30 true false q10) => have q61 := (Tropic.Step.prod_sign q30 q12 q10 q13 rfl false false
     (Classical.byContradiction q60) q39 :); have q65 := (Tropic.Step.sign_zero _ _ q61 (Classical.byContradiction q64) :); (Tropic.Step.prod_nz q30 q12 q10 q13 rfl (Tropic.Step.cmp_link _ q52 _ _ q48 q51) q57 q65 :) :);
     (Tropic.Step.promo_sign _ _ _ _ q38 (Tropic.Step.sign_cover _ _ q67) :) :); have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q30 q34 3 q10 9 rfl rfl) q69 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9 3))) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q71 q72) :);
     (Tropic.Lin.finish q30 q34 true q33 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q73) 0 (@Tropic.checked q30 q34 _ 9 rfl rfl)
        (Tropic.Op.scalePos _ _ _ _ q54) :)
   let q77 : (Tropic.Basis q30) := { base := 15, env := Tropic.fork q30 3 (Tropic.fork q30 1 (Tropic.fork q30 0 (fun h => 1 / 2) fun h => q33) (Tropic.fork q30 2 (fun h => Tropic.Op.sub q30 (1 / 2) q10) fun h => q10)) (Tropic.fork q30 5
     (Tropic.fork q30 4 (fun h => Tropic.Op.sub q30 q3 q12) fun h => q12) (Tropic.fork q30 6 (fun h => q3) (Tropic.fork q30 7 (fun h => q31) fun h => q13))) }
   have q78 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q30 q77 0 (1 / 2) 15 rfl rfl) _ _ (Tropic.spot_intro q30 q77 1 q33 15 rfl rfl) _ _ q32
   have q79 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q30 q77 2 _ 15 rfl rfl) _ _ (Tropic.spot_intro q30 q77 3 q10 15 rfl rfl) _ _ (Tropic.spot_intro q30 q77 0 (1 / 2) 15 rfl rfl) (Tropic.Op.subRow q30 (1 / 2) q10)
   have q80 := Tropic.Lin.ofZero _ _ true q33 _ (Tropic.Lin.rzPlus _ _ _ q78 _ q79)
   have q84 := fun (q82 : Tropic.Good q30 false false q31) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q82)
   have q85 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q30 q77 7 q31 15 rfl rfl)
   have q91 := fun (q86 : ¬Tropic.Promo q30 true q3 q12) => have q87 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q30 q77 5 q12 15 rfl rfl) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 5))) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (@Tropic.Lin.ofGood q30 q77 _ q3 _ _ _ (@Tropic.spot_intro q30 q77 4 _ 15 rfl rfl) q43) :); have q89 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q30 q77 _ q3 _ (@Tropic.Lin.radd q30 q77 _ _ (@Tropic.spot_intro q30 q77 4 _ 15 rfl rfl) q12 _ (Tropic.spot_intro q30 q77 5 q12 15 rfl rfl) q3 _ (Tropic.spot_intro q30 q77 6 q3 15 rfl rfl)
     (@Tropic.Op.subRow q30 q3 q12))) _ q88 :); (Tropic.Lin.finish q30 q77 true q3 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q30 q77 6 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) q89 0 (@Tropic.checked q30 q77 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q30 (Tropic.Step.zero q30) q3)
     (@And.left _ _ idx_growth)) :)
   have q92 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91)
   have q101 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q30 q77 6 q3 15 rfl rfl) _ _ (Tropic.spot_intro q30 q77 5 q12 15 rfl rfl) q92 q51 (Tropic.Mag.rootMark q30 q52)
   have q107 := Tropic.checked q30 q77 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 1)))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) 1))) 15 rfl rfl
   have q109 := fun (q103 : ¬Tropic.Cmp q30 q52 q31 q33) => have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q30 q77 1 q33 15 rfl rfl) q103 :); have q105 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 1))) q104 2 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q30 q77 _ q31 _ (@Tropic.Lin.rscale q30 q77 q33 _ (Tropic.spot_intro q30 q77 1 q33 15 rfl rfl) q31 _
     (Tropic.spot_intro q30 q77 7 q31 15 rfl rfl) 2 1 q54)) _ q105 :); (Tropic.Lin.finish q30 q77 true q31 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q30 q77 7 q31 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 1))) (Tropic.Pack.times
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2)) q106 0 q107 (Tropic.Step.pos_one q30) :)
   have q110 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q30 q77 7 q31 15 rfl rfl) _ _ (Tropic.spot_intro q30 q77 1 q33 15 rfl rfl) (Classical.byContradiction q109) q84 (Tropic.Mag.rootMark q30 q52)
   have q112 := @Iff.mp _ (¬Tropic.Cmp q30 q52 q3 q31) (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth))
   have q113 := Tropic.checked q30 q77 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))))) 15 rfl rfl
   have q119 := fun (q76 : ¬Much 2 1 q13) => have q98 := (fun (q97 : ¬Tropic.Cmp q30 q52 q13 q31) => q76 (@Iff.mpr _ _ (@Iff.refl _) q97) :); have q115 := (fun (q81 : Tropic.Promo q30 true q33 q10) =>
     have q93 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q81) q56 :); have q94 := (Tropic.Step.prod_nz q30 q12 q10 q13 rfl (Tropic.Step.cmp_link _ q52 _ _ q92 q51) q93 :); have q95 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q30 q77 5 q12 15 rfl rfl) _ _ (Tropic.spot_intro q30 q77 3 q10 15 rfl rfl) _ _ (Tropic.spot_intro q30 q77 8 q13 15 rfl rfl) rfl q94 :); have q96 := (Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q95) :);
     have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q30 q77 8 q13 15 rfl rfl) _ _ (Tropic.spot_intro q30 q77 7 q31 15 rfl rfl) (Classical.byContradiction q98) q94 (Tropic.Mag.rootMark q30 q52) :);
     have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q85) _ (Tropic.Mag.plus _ _ _ _ q96 _ q99) :); have q102 := (Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q30 q77 1 q33 15 rfl rfl) _ _
     (Tropic.spot_intro q30 q77 3 q10 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q81) q56 (Tropic.Mag.rootMark q30 q52) :); have q111 := (Tropic.Mag.plus _ _ _ _ q101 _ (Tropic.Mag.plus _ _ _ _ q102 _ q110) :);
     have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q30 q77 7 q31 15 rfl rfl) _ _ (Tropic.spot_intro q30 q77 6 q3 15 rfl rfl) q112 q84 _ (Tropic.Mag.plus _ _ _ _ q100 _ q111) q113 :); (Tropic.Mag.finish _ _ q114 :) :);
     have q116 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q30 q77 3 q10 15 rfl rfl) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q116 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 2))) (@Tropic.Lin.ofGood q30 q77 _ q33 _ _ _ (@Tropic.spot_intro q30 q77 2 _ 15 rfl rfl) q72) :);
     (Tropic.Lin.finish q30 q77 true q33 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q30 _ 1 q33 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q117) 0 (@Tropic.checked q30 q77 _ 15 rfl rfl)
        (Tropic.Op.scalePos _ _ _ _ q54) :)
   have q120 := step (And.left (Eq.mp q28 log2_horizon)) (@And.left _ _ (@And.right _ _ (Eq.mp q28 log2_horizon))) (@And.right _ _ (@And.right _ _ (Eq.mp q28 log2_horizon))) (Classical.byContradiction q75) (Classical.byContradiction q119)
   have q122 := fun (q26 : Tropic.Good q6 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q6 true true q4) (Tropic.Op.ltNot q6 q27 q4) (And.right (And.right q120)) (Tropic.Step.of_zero q6 q4 true q26)
   have q123 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl)
   have q124 := Tropic.Step.cmp_link q6 q23 q4 q13 (@And.left _ _ q120) q122
   have q125 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q14 7 q12 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 8 q13 21 rfl rfl) rfl q124
   have q126 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q125)
   have q127 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q14 8 q13 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 6 q4 21 rfl rfl) (@And.left _ _ (And.right q120)) q124 (Tropic.Mag.rootMark q6 q23)
   have q128 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q123) _ (Tropic.Mag.plus _ _ _ _ q126 _ q127)
   have q131 := Tropic.spot_intro q6 q14 10 (Tropic.Op.sub q6 q3 q12) 21 rfl rfl
   have q132 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 q12)) (Tropic.Op.leSub q6 q3 q12) (@And.left _ _ (@X_est _))
   have q136 := fun (q129 : ¬Tropic.Promo q6 true q3 q12) => have q130 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 7 q12 21 rfl rfl) q129 :); have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 7))) q130 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q131 q132) :); have q134 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ q3 _ (@Tropic.Lin.radd q6 q14 _ _
     (@Tropic.spot_intro q6 q14 10 _ 21 rfl rfl) q12 _ (Tropic.spot_intro q6 q14 7 q12 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 9 q3 21 rfl rfl) (@Tropic.Op.subRow q6 q3 q12))) _ q133 :);
     (Tropic.Lin.finish q6 q14 true q3 true (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q6 q14 9 q3 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot
        (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) q134 0
        (@Tropic.checked q6 q14 _ 21 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q27 q3) (@And.left _ _ idx_growth)) :)
   have q137 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q136)
   have q140 := fun (q138 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 q27 q3) (@And.left _ _ idx_growth) (Tropic.Step.of_zero q6 q3 true q138)
   have q141 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q14 9 q3 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 7 q12 21 rfl rfl) q137 q140 (Tropic.Mag.rootMark q6 q23)
   have q143 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
   have q144 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q14 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl) _ _ q143
   have q145 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q144) _ (@Tropic.Lin.rzNeg q6 q14 _ q17)
   have q151 := fun (q149 : Tropic.Good q6 false false q9) => Tropic.Op.scalePos _ _ _ _ q143 (Tropic.Step.of_zero _ _ true q149)
   have q157 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 1)))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) 1))) 21 rfl rfl
   have q159 := fun (q153 : ¬Tropic.Cmp q6 q23 q7 q9) => have q154 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 0 q9 21 rfl rfl) q153 :); have q155 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 0))) q154 2 :); have q156 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ q7 _ q144) _ q155 :);
     (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl) _ q156 0 q157 (Tropic.Step.pos_one q6) :)
   have q162 := fun (q160 : Tropic.Good q6 false false q12) => Tropic.Step.cmp_link q6 q23 q4 q13 (@And.left _ _ q120) q122 (Tropic.Step.prod_left q6 q12 q10 q13 rfl q160)
   have q163 := Tropic.Step.cmp_link q6 q3 q12 q7 (@And.right _ _ (@X_est _)) q162
   have q164 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q9 21 rfl rfl) (Classical.byContradiction q159) q163 (Tropic.Mag.rootMark q6 q23)
   have q171 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q14 6 q4 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 8 q13 21 rfl rfl) (@And.left _ _ q120) q122 (Tropic.Mag.twoMark q6 q3)
   have q172 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 7 q12 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl) (@And.right _ _ (@X_est _)) q162 (Tropic.Mag.rootMark q6 q3)
   have q175 := @Iff.mp (q10 ≤ 1) (Tropic.Good q6 true true q11) (Tropic.Op.leSub q6 q10 q7) (@And.right _ _ hlog_two)
   have q176 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q14 5 q11 21 rfl rfl) q175
   have q183 := fun (q181 : Tropic.Good q6 false false q10) => Tropic.Step.cmp_link q6 q23 q4 q13 (@And.left _ _ q120) q122 (Tropic.Step.prod_right q6 q12 q10 q13 rfl q181)
   have q198 := Tropic.spot_intro q6 q14 3 (Tropic.Op.sub q6 (1 / 2) q10) 21 rfl rfl
   have q199 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) q10)) (Tropic.Op.leSub q6 (1 / 2) q10) (@And.left _ _ hlog_two)
   have q200 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q198 q199) 2
   have q229 := fun (q1 : ¬(Grow 2 q3 q4 ∧ Grow q3 q4 1 ∧ 0 < q4)) => have q188 := (fun (q146 : Tropic.Promo q6 true q9 q10) => have q152 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q14 0 q9 21 rfl rfl) _ _
     (Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q146) q151 (Tropic.Mag.rootMark q6 q23) :); have q165 := (Tropic.Mag.plus _ _ _ _ q141 _ (Tropic.Mag.plus _ _ _ _ q152 _ q164) :); have q167 := (fun
     (q148 : ¬Tropic.Cmp q6 q23 q3 q4) => have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 6 q4 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 9 q3 21 rfl rfl) q148 q122 _ (Tropic.Mag.plus _ _ _ _ q128 _ q165)
     (@Tropic.checked q6 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q166 :) :); have q170 := (fun (q147 : Tropic.Cmp q6 q3 q4 q7) => have q168 := (@And.intro (Grow q3 q4 1) _ q147 (And.right (And.right q120)) :); have q169 := (@And.intro
     (Grow 2 q3 q4) _ (Classical.byContradiction q167) q168 :); (q1 q169 :) :); have q180 := (fun (q173 : ¬Tropic.Cmp q6 q23 q10 q7) => have q174 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl) q173 :);
     have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) q174 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q176 :); have q178 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q6 q14 _ q10 _ q17) _ q177 :); (Tropic.Lin.finish q6 q14 true q10 true (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 5))))) q178 0 (@Tropic.checked q6 q14 _ 21 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q146) :) :); have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) _ _
     (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl) (Classical.byContradiction q180) q183 (Tropic.Mag.twoMark q6 q3) :); have q185 := (Tropic.Mag.plus _ _ _ _ q171 _ (Tropic.Mag.plus _ _ _ _ q172 _ q184) :);
     have q186 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q14 q3 _ (@Tropic.Mag.ofUnit q6 q14 q3 _ (@Tropic.Mag.negUnit q6 q14 _ q123)) _ (@Tropic.Mag.ofUnit q6 q14 q3 _ q125)) _ q185 :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 6 q4 21 rfl rfl) q170 q163 _ q186 (@Tropic.checked q6 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q187 :) :); have q189 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) q188 :); have q194 := (fun (q142 : ¬Tropic.Cmp q6 q23 q9 q11) => have q190 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q14 5 q11 21 rfl rfl) q142 :);
     have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q189 (Tropic.Pack.spot (Nat.pow 21 5)) q190 :); have q192 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q145) _ q191 :);
     (Tropic.Lin.finish q6 q14 true q9 true (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q6 q14 0 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 21 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.spot (Nat.pow 21 5)))) q192 1 (@Tropic.checked q6 q14 _ 21 rfl rfl)
     (Tropic.Op.scalePos _ _ _ _ q143) :) :); have q195 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 q11 21 rfl rfl) (Classical.byContradiction q194) q151
     (Tropic.Mag.rootMark q6 q23) :); have q204 := (fun (q202 : Tropic.Good q6 true false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q194) q151 (Tropic.Step.sign_zero _ _ q202 q175) :); have q206 := (fun
     (q196 : ¬Tropic.Promo q6 true q11 q10) => have q197 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) q196 :); have q201 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 4))) q197 _ q200 :); (Tropic.Lin.finish q6 q14 true q11 false (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q6 q14 5 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 0)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) 2))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q201) 0 (@Tropic.checked q6 q14 _ 21 rfl rfl) q204 :) :);
     have q207 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q206) :); have q208 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q194) q151 :); have q209 := (Tropic.Mag.weak _ _ _ q23 _ _
     (Tropic.spot_intro q6 q14 5 q11 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) q207 q208 (Tropic.Mag.rootMark q6 q23) :); have q210 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q141 _ q195) _
     (Tropic.Mag.plus _ _ _ _ q164 _ q209) :); have q212 := (fun (q25 : ¬Tropic.Cmp q6 q23 q3 q4) => have q211 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 6 q4 21 rfl rfl) _ _
     (Tropic.spot_intro q6 q14 9 q3 21 rfl rfl) q25 q122 _ (Tropic.Mag.plus _ _ _ _ q128 _ q210) (@Tropic.checked q6 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q211 :) :); have q215 := (fun (q24 : Tropic.Cmp q6 q3 q4 q7) =>
     have q213 := (@And.intro (Grow q3 q4 1) _ q24 (And.right (And.right q120)) :); have q214 := (@And.intro (Grow 2 q3 q4) _ (Classical.byContradiction q212) q213 :); (q1 q214 :) :); have q218 := (fun (q22 : Tropic.Cmp q6 q23 q10 q7) =>
     have q216 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q14 q3 _ (@Tropic.Mag.ofUnit q6 q14 q3 _ (@Tropic.Mag.negUnit q6 q14 _ q123)) _ (@Tropic.Mag.ofUnit q6 q14 q3 _ q125)) _ (@Tropic.Mag.plus q6 q14 q3 _ q171 _
     (@Tropic.Mag.plus q6 q14 q3 _ q172 _ (@Tropic.Mag.weak q6 q14 q3 q23 q10 _ (Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) q7 _ (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl) q22 q183 (Tropic.Mag.twoMark q6 q3)))) :);
     have q217 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 6 q4 21 rfl rfl) q215 q163 _ q216 (@Tropic.checked q6 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q217 :) :);
     have q219 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl) q218 :); have q220 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) q219 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 5))) q176 :); have q221 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ q10 _ q17) _ q220 :); have q223 := (fun (q21 : ¬Tropic.Good q6 true true q10) => Tropic.Lin.finish q6 q14 true q10 true
     (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) q221 0 (@Tropic.checked q6 q14 _ 21 rfl rfl) q21 :); have q225 := (fun
     (q20 : Tropic.Promo q6 true q11 q10) => Tropic.Step.promo_sign _ _ _ _ q20 (Classical.byContradiction q223) :); have q226 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) q225 :);
     have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q226 _ q200 :);
     (Tropic.Lin.finish q6 q14 true q11 false (Tropic.Pack.spot (Nat.pow 21 5)) (@Tropic.spot_intro _ _ 5 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 21 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 21 0)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 21 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) 2))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q227) 0 (@Tropic.checked q6 q14 _ 21 rfl rfl) q204 :)
   exact Classical.byContradiction q229)

private lemma slow (hx : 1 < x) (_ : x ≼ₐ[(idx : ℝˢ)] 1) : 0 < hlog x ∧ hlog x ≺ (idx : ℝˢ) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q20 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q18 := (fun (q2 : ShelfModel.Sample → ℝ)
     (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q17 := (fun (q7 : Reidx q1)
     (q8 : ∀ (i : ShelfModel.Sample), 1 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 0) :);
     have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 x) _ q10 :);
     have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog x) _ (fun i => Real.log (q2 (q7.run i))) q9 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :); have q15 := (fun
     (q14 : ShelfModel.Sample) => Real.log_pos (q8 q14) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q13 q15) :) :); (Transfer.dischargeProof _ _ _ hx _ q6 q17 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q18 :)
   have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q23 : (Hy ℝ) := hnatCast idx
   have q27 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q28 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q27 }
   let q29 := Tropic.Step.two q28
   let q30 := Tropic.Step.one q28
   have q34 := fun (q32 : Tropic.Good q28 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q28 true true q23) (Tropic.Op.ltNot q28 (Tropic.Step.zero q28) q23) (@And.left _ _ idx_growth) (Tropic.Step.of_zero q28 q23 true q32)
   have q37 := Tropic.spot_intro q28 ({ base := 7, env := Tropic.fork q28 0 (fun h => q30) (Tropic.fork q28 1 (fun h => q23) fun h => hlog x) }) 0 q30 7 rfl rfl
   have q38 := Tropic.spot_intro q28 ({ base := 7, env := Tropic.fork q28 0 (fun h => q30) (Tropic.fork q28 1 (fun h => q23) fun h => hlog x) }) 1 q23 7 rfl rfl
   have q39 := @Iff.mp _ (¬Tropic.Cmp q28 q29 q23 q30) (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth))
   have q41 := Tropic.checked q28 ({ base := 7, env := Tropic.fork q28 0 (fun h => q30) (Tropic.fork q28 1 (fun h => q23) fun h => hlog x) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   let q45 := hexp (hlog x)
   have q49 := fun (q47 : Tropic.Good q28 false false q30) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q47)
   have q51 := Tropic.spot_intro q28 ({ base := 9, env := Tropic.fork q28 3 (Tropic.fork q28 1 (Tropic.fork q28 0 (fun h => Tropic.Step.cost q28 q23) fun h => Tropic.Step.cost q28 (hlog x)) (Tropic.fork q28 2 (fun h => hlog x) fun h =>
                                          q23)) (Tropic.fork q28 5 (Tropic.fork q28 4 (fun h => q30) fun h => q45) (Tropic.fork q28 6 (fun h => x) fun h => Tropic.Op.sub q28 q45 x)) }) 7 (Tropic.Op.sub q28 q45 x) 9 rfl rfl
   have q52 := Tropic.spot_intro q28 ({ base := 9, env := Tropic.fork q28 3 (Tropic.fork q28 1 (Tropic.fork q28 0 (fun h => Tropic.Step.cost q28 q23) fun h => Tropic.Step.cost q28 (hlog x)) (Tropic.fork q28 2 (fun h => hlog x) fun h =>
                                          q23)) (Tropic.fork q28 5 (Tropic.fork q28 4 (fun h => q30) fun h => q45) (Tropic.fork q28 6 (fun h => x) fun h => Tropic.Op.sub q28 q45 x)) }) 6 x 9 rfl rfl
   have q53 := Tropic.spot_intro q28 ({ base := 9, env := Tropic.fork q28 3 (Tropic.fork q28 1 (Tropic.fork q28 0 (fun h => Tropic.Step.cost q28 q23) fun h => Tropic.Step.cost q28 (hlog x)) (Tropic.fork q28 2 (fun h => hlog x) fun h =>
                                          q23)) (Tropic.fork q28 5 (Tropic.fork q28 4 (fun h => q30) fun h => q45) (Tropic.fork q28 6 (fun h => x) fun h => Tropic.Op.sub q28 q45 x)) }) 5 q45 9 rfl rfl
   have q54 := Tropic.Lin.radd _ _ _ _ q51 _ _ q52 _ _ q53 (Tropic.Op.subRow q28 q45 x)
   have q55 := Tropic.Lin.ofZero _ _ false q45 _ (Tropic.Lin.rzNeg _ _ _ q54)
   have q72 := @Mathlib.Tactic.Linarith.zero_lt_one _ _ _ Real.instIsStrictOrderedRing
   have q73 := @neg_neg_of_pos _ _ _ Real.instIsOrderedAddMonoid _ q72
   have q85 := fun (q56 : ShelfModel.Stage) => have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q56) (@Transfer.tr_std q56 ℝ 1) :); have q83 := (fun
     (q57 : ShelfModel.Sample → ℝ) (q58 : Rep q56 x q57) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q57 q59 q58 :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q60 :); have q82 := (fun
     (q62 : Reidx q56) (q63 : ∀ (i : ShelfModel.Sample), 1 < q57 (q62.run i)) => have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q57 (q62.run i)) (@Transfer.Prog.models_empty q62.stage)
     (Rep.reidx q58 q62) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 x) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog x) _ (fun i => Real.log (q57 (q62.run i)))
     (@Transfer.Prog.models_empty q62.stage) q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (hlog x)) _ q66 :); have q68 := (Transfer.tr_eq _ _ q45 _ _ _ q67 (Rep.reidx q58 q62) :); have q80 := (fun
     (q69 : ShelfModel.Sample) => have q71 := ((by linarith : (-1 + (1 - q57 (q62.run q69)) + (q57 (q62.run q69) - 0) = 0)) :); have q74 := (@Mathlib.Tactic.Linarith.sub_neg_of_lt _ _ _ Real.instIsOrderedRing _ _ (q63 q69) :);
     have q75 := (@Mathlib.Tactic.Linarith.add_neg _ _ _ Real.instIsStrictOrderedRing _ _ q73 q74 :); have q79 := (fun (q70 : q57 (q62.run q69) ≤ 0) =>
     have q76 := (@Mathlib.Tactic.Linarith.sub_nonpos_of_le _ _ _ Real.instIsOrderedRing _ _ q70 :); have q77 := (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le _ _ _ Real.instIsStrictOrderedRing _ _ _ q75 q76 :); have q78 := (Eq.mp
     (@congrArg _ Prop _ _ (fun _a => _a < 0) q71) q77 :); (Mathlib.Tactic.Linarith.lt_irrefl q78 :) :); (Real.exp_log (lt_of_not_ge q79) :) :); (Transfer.doneBase q62.stage _ (Transfer.finish _ _ q68 q80) :) :);
     (Transfer.dischargeProof _ _ _ hx _ q61 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type ℝ) q83 :)
   have q86 := @Iff.mp _ (Tropic.Good q28 false false (Tropic.Op.sub q28 q45 x)) (Tropic.Op.eqSub q28 q45 x) (Transfer.doneClose _ _ q85)
   have q92 := Tropic.spot_intro q28 ({ base := 9, env := Tropic.fork q28 3 (Tropic.fork q28 1 (Tropic.fork q28 0 (fun h => Tropic.Step.cost q28 q23) fun h => Tropic.Step.cost q28 (hlog x)) (Tropic.fork q28 2 (fun h => hlog x) fun h =>
                                          q23)) (Tropic.fork q28 5 (Tropic.fork q28 4 (fun h => q30) fun h => q45) (Tropic.fork q28 6 (fun h => x) fun h => Tropic.Op.sub q28 q45 x)) }) 4 q30 9 rfl rfl
   have q93 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q92)
   have q100 := Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.cost_lb q28 q23) q34
   have q101 := Tropic.spot_intro q28 ({ base := 9, env := Tropic.fork q28 3 (Tropic.fork q28 1 (Tropic.fork q28 0 (fun h => Tropic.Step.cost q28 q23) fun h => Tropic.Step.cost q28 (hlog x)) (Tropic.fork q28 2 (fun h => hlog x) fun h =>
                                           q23)) (Tropic.fork q28 5 (Tropic.fork q28 4 (fun h => q30) fun h => q45) (Tropic.fork q28 6 (fun h => x) fun h => Tropic.Op.sub q28 q45 x)) }) 0 (Tropic.Step.cost q28 q23) 9 rfl rfl
   have q102 := Tropic.spot_intro q28 ({ base := 9, env := Tropic.fork q28 3 (Tropic.fork q28 1 (Tropic.fork q28 0 (fun h => Tropic.Step.cost q28 q23) fun h => Tropic.Step.cost q28 (hlog x)) (Tropic.fork q28 2 (fun h => hlog x) fun h =>
                                           q23)) (Tropic.fork q28 5 (Tropic.fork q28 4 (fun h => q30) fun h => q45) (Tropic.fork q28 6 (fun h => x) fun h => Tropic.Op.sub q28 q45 x)) }) 3 q23 9 rfl rfl
   have q105 := Tropic.spot_intro q28 ({ base := 9, env := Tropic.fork q28 3 (Tropic.fork q28 1 (Tropic.fork q28 0 (fun h => Tropic.Step.cost q28 q23) fun h => Tropic.Step.cost q28 (hlog x)) (Tropic.fork q28 2 (fun h => hlog x) fun h =>
                                           q23)) (Tropic.fork q28 5 (Tropic.fork q28 4 (fun h => q30) fun h => q45) (Tropic.fork q28 6 (fun h => x) fun h => Tropic.Op.sub q28 q45 x)) }) 1 (Tropic.Step.cost q28 (hlog x)) 9 rfl rfl
   have q106 := Tropic.Mag.marked _ _ _ _ _ q105 (Tropic.Mag.rootMark q28 (hlog x))
   have q112 := Tropic.checked q28 ({ base := 9, env := Tropic.fork q28 3 (Tropic.fork q28 1 (Tropic.fork q28 0 (fun h => Tropic.Step.cost q28 q23) fun h => Tropic.Step.cost q28 (hlog x)) (Tropic.fork q28 2 (fun h => hlog x) fun h => q23))
                                        (Tropic.fork q28 5 (Tropic.fork q28 4 (fun h => q30) fun h => q45) (Tropic.fork q28 6 (fun h => x) fun h => Tropic.Op.sub q28 q45 x)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))))) 9 rfl rfl
   have q115 := fun (q21 : Grow 2 q23 (hlog x)) => have q35 := (Tropic.Step.cmp_link q28 q29 q23 (hlog x) q21 q34 :); have q43 := (fun (q25 : ¬Much 2 1 (hlog x)) => have q31 := (fun (q26 : ¬Tropic.Cmp q28 q29 (hlog x) q30) => q25
     (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q35 :); have q40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q28 _ q29 q29 _ _
     (@Tropic.spot_intro q28 _ 2 _ 7 rfl rfl) q30 _ q37 (Classical.byContradiction q31) q35 (@Tropic.Mag.rootMark q28 q29)) _ (@Tropic.Mag.weak q28 _ q29 q29 q23 _ q38 _ _ (@Tropic.spot_intro q28 _ 2 _ 7 rfl rfl) q21 q34
     (@Tropic.Mag.rootMark q28 q29)) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q38 q39 q36 _ q40 q41 :); (Tropic.Mag.finish _ _ q42 :) :); have q44 := (hexp_fast _ (Transfer.doneClose _ _ q20)
     (Classical.byContradiction q43) :); have q46 := (@Iff.mp _ (¬Tropic.Cmp q28 (hlog x) q45 q30) (@Iff.refl _) q44 :); have q89 := (fun (q50 : ¬Tropic.Cmp q28 q29 q45 x) => have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 9 6)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q52 q50) (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Lin.ofGood _ _ _ q45 _ _ _ q51 q86) :); (Tropic.Lin.finish q28
     ({ base := 9, env := Tropic.fork q28 3 (Tropic.fork q28 1 (Tropic.fork q28 0 (fun h => Tropic.Step.cost q28 q23) fun h => Tropic.Step.cost q28 (hlog x)) (Tropic.fork q28 2 (fun h => hlog x) fun h => q23)) (Tropic.fork q28 5
     (Tropic.fork q28 4 (fun h => q30) fun h => q45) (Tropic.fork q28 6 (fun h => x) fun h => Tropic.Op.sub q28 q45 x)) }) false q45 false (Tropic.Pack.spot (Nat.pow 9 5)) (@Tropic.spot_intro q28 _ 5 q45 9 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6))
     (Tropic.Pack.spot (Nat.pow 9 7)))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q87) 0 (@Tropic.checked q28 _ _ 9 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q46) :) :); have q90 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89)
     (Tropic.Step.cmp_z _ _ _ _ q46) :); have q99 := (fun (q91 : Tropic.Cmp q28 q29 (Tropic.Step.cost q28 q23) q30) => have q94 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (hlog x) _ q93) _ (@Tropic.Mag.weak q28 _ _ q29 _ _
     (@Tropic.spot_intro q28 _ 0 _ 9 rfl rfl) q30 _ q92 q91 (@Tropic.Step.cmp_link q28 q29 q23 _ (@Tropic.Step.cost_lb q28 q23) q34) (@Tropic.Mag.twoMark q28 _)) :); have q95 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q28 _ 0 _ 9 rfl rfl) _ q94 (@Tropic.checked q28 _ _ 9 rfl rfl) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q28 _ 4 q30 9 rfl rfl) qi1 q90 q95 :);
     have q97 := (Tropic.Mag.plus _ _ _ _ q96 _ (@Tropic.Mag.weak q28 _ _ q29 q45 _ q53 x _ q52 (Classical.byContradiction q89) (Tropic.Step.cmp_z _ _ _ _ q46) (@Tropic.Mag.twoMark q28 _)) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q28 _ 4 q30 9 rfl rfl) _ _ q53 q46 q49 _ q97 (@Tropic.checked q28 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :) :); have q103 := (Tropic.Mag.weak _ _ _ q29 _ _ q101 _ _ q102 (Tropic.Step.cost_ub _ _ q99) q100
     (Tropic.Mag.twoMark q28 (hlog x)) :); have q104 := (Tropic.Mag.plus _ _ _ _ q103 _ (@Tropic.Mag.weak q28 _ _ q29 q23 _ q102 _ _ (@Tropic.spot_intro q28 _ 2 _ 9 rfl rfl) q21 q34 (Tropic.Mag.twoMark q28 (hlog x))) :);
     have q107 := (Tropic.Mag.weak _ _ _ q29 _ _ (@Tropic.spot_intro q28 _ 2 _ 9 rfl rfl) _ _ q105 (Tropic.Step.cost_lb q28 (hlog x)) q35 (Tropic.Mag.twoMark q28 (hlog x)) :); have q108 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q106 _ q107) _ q104 :); have q109 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q28 _ 0 _ 9 rfl rfl) _ q108 (@Tropic.checked q28 _ _ 9 rfl rfl) :);
     have q110 := (Tropic.Mag.weak _ _ _ _ _ _ q52 _ _ q92 qi1 q90 q109 :); have q111 := (Tropic.Mag.plus _ _ _ _ q110 _ (@Tropic.Mag.weak q28 _ _ q29 q45 _ q53 x _ q52 (Classical.byContradiction q89) (Tropic.Step.cmp_z _ _ _ _ q46)
     (Tropic.Mag.twoMark q28 (hlog x))) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ q92 _ _ q53 q46 q49 _ q111 q112 :); (Classical.byContradiction (fun (q24 : ¬False) => Tropic.Mag.finish _ _ q113) :)
   exact @And.intro _ (Much 2 (hlog x) q23) (Transfer.doneClose _ _ q20) q115)


open Oracle

lemma slack_precision : 1 ≺ₐ[Slack 1] precision := by
  let l := hlog (hlog horizonH)
  have f := log2_horizon
  change l ≼ _ ∧ _ ≼ l ∧ 0 < l at f
  have m := log3_horizon
  change _ ≼ hlog l ∧ hlog l ≼ₐ[_] 1 ∧ 0 < hlog l at m
  have s := slow (by (set_option backward.isDefEq.respectTransparency false in
                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                      let q5 : (Hy ℝ) := hnatCast idx
                      have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ idx_growth) (Tropic.Step.of_zero q4 q5 true q2)
                      let q8 := Tropic.Step.two q4
                      have q9 := Tropic.Step.cmp_link q4 q8 q5 (hlog l) (@And.left _ _ m) q7
                      let q10 := Tropic.Step.one q4
                      have q11 := Tropic.Step.cmp_link q4 q5 (hlog l) q10 (And.left (@And.right _ _ m)) q9
                      have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => hlog l) fun h => Tropic.Op.sub q4 (hlog l) q10) }) 3 (Tropic.Op.sub q4
                        (hlog l) q10) 7 rfl rfl
                      have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => hlog l) fun h => Tropic.Op.sub q4 (hlog l) q10) }) 0 q10 7 rfl rfl
                      have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => hlog l) fun h => Tropic.Op.sub q4 (hlog l) q10) }) 2 (hlog l) 7 rfl rfl
                      have q25 := Tropic.Mag.weak _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 1 q5 7 rfl rfl) _ _ q23 (@And.left _ _ m) q7 (Tropic.Mag.rootMark q4 q8)
                      have q26 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => hlog l) fun h => Tropic.Op.sub q4 (hlog l) q10) }) 1 q5 7 rfl rfl
                      have q27 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q5 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth))
                      have q28 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => hlog l) fun h => Tropic.Op.sub q4 (hlog l) q10) }) (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                      have q30 := fun (q1 : ¬1 < hlog l) => have q15 := (fun (q13 : ¬Tropic.Op.le q4 (hlog l) q10) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 q10 _) q13) :); have q16 := (@Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4
                        (hlog l) q10)) (Tropic.Op.leSub q4 (hlog l) q10) (Classical.byContradiction q15) :); have q22 := (fun (q12 : ¬Tropic.Cmp q4 q8 (hlog l) q10) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ (hlog l) _ _ _ q17 q16) :); have q20 := (Tropic.Lin.plus _ _ _ _ _
                        (@Tropic.Lin.ofZero q4 _ _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q10 _ (@Tropic.spot_intro q4 _ 0 q10 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl)
                        (@Tropic.Op.subRow q4 _ q10))) _ q19 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => hlog l) fun h => Tropic.Op.sub q4
                        (hlog l) q10) }) true (hlog l) true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
                        (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q20 0
                        (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@And.right _ _ (@And.right _ _ m))) :) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q18 (Classical.byContradiction q22) q9
                        (Tropic.Mag.rootMark q4 q8) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q26 q27 q11 _ (Tropic.Mag.plus _ _ _ _ q25 _ q24) q28 :); (Tropic.Mag.finish _ _ q29 :)
                      exact Classical.byContradiction q30)) m.2.1
  have pos : 0 < hexp (l / hlog (hlog l)) := by (suffices q0 : ∀ (capture : ℝ), 0 < Real.exp (Real.log (Real.log capture) / Real.log (Real.log (Real.log (Real.log capture)))) from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q4 := fixed ℝ
                                                    let q6 := hlog (hlog l)
                                                    have q7 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv l q6
                                                    have q25 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                                      have q23 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 horizonH q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ horizonH _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                      have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 horizonH) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog horizonH) _ (fun i => Real.log (q2 i))
                                                      (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hlog horizonH)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      ℝ) q4 _ l _ (fun i => Real.log (Real.log (q2 i))) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 l) _ q12 :);
                                                      have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog l) _ (fun i => Real.log (Real.log (Real.log (q2 i)))) (@Transfer.Prog.models_empty q1) q13 :);
                                                      have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hlog l)) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q6 _ (fun i => Real.log (Real.log (Real.log
                                                      (Real.log (q2 i))))) q12 q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (l / q6) _ (fun i => Real.log (Real.log (q2 i)) / Real.log (Real.log (Real.log (Real.log
                                                      (q2 i))))) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q16) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (l / q6)) _ q17 :);
                                                      have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hexp (l / q6)) _ (fun i => Real.exp (Real.log (Real.log (q2 i)) / Real.log (Real.log (Real.log (Real.log
                                                      (q2 i)))))) q5 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :); have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0 (q2 q21)) :);
                                                      (Transfer.doneBase q1 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q23 :)
                                                    exact Transfer.doneClose _ _ q25); intro capture); exact Real.exp_pos _
  have g : 1 ≺ₐ[Slack 1] hexp (l / hlog (hlog l)) := by
    rw [← exp_ln_Slack]
    apply hexp_gap
    · rw [exp_ln_Slack]; (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q3 := Slack 1
                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                          let q6 := Tropic.Step.one q5
                          have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q3 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                          let q9 : (Hy ℝ) := hnatCast idx
                          let q10 := Tropic.Step.zero q5
                          have q12 := fun (q8 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q10 q9) (@And.left _ _ idx_growth) (Tropic.Step.of_zero q5 q9 true q8)
                          let q13 := Tropic.Step.two q5
                          have q14 := Tropic.Step.cmp_link q5 q13 q9 (hlog l) (@And.left _ _ m) q12
                          have q15 := Tropic.Step.cmp_link q5 q9 (hlog l) q6 (And.left (@And.right _ _ m)) q14
                          have q17 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 2 q3) }) 2 2 11 rfl rfl
                          have q18 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 2 q3) }) 0 q6 11 rfl rfl
                          have q19 := Tropic.Lin.rscale _ _ _ _ q17 _ _ q18 _ _ (Tropic.Op.castRow q5 2)
                          have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q3 _ (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl) _ _ q17 (@Tropic.Op.subRow q5 _ q3))
                          have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
                          have q25 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 2 q3) }) 3
                            (Tropic.Op.sub q5 2 q3) 11 rfl rfl
                          have q34 := fun (q32 : Tropic.Good q5 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 q10 q3) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q3 true q32)
                          have q35 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 2 q3) }) 1 q3 11 rfl rfl
                          have q38 := fun (q1 : ¬2 ≤ q3) => have q24 := (fun (q22 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3) (@Tropic.Step.sign_cover q5 _ q22)) :);
                            have q26 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q25 (Classical.byContradiction q24) :); have q31 := (fun (q16 : ¬Tropic.Cmp q5 q13 q3 q6) => have q27 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q16) 2 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.spot (Nat.pow 11 3)) q26 :); have q29 := (Tropic.Lin.plus _ _ _ _ _
                            (Tropic.Lin.ofZero _ _ true q3 _ q21) _ q28 :); (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => 2) fun h =>
                            Tropic.Op.sub q5 2 q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                            (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                            (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) (Tropic.Pack.spot
                            (Nat.pow 11 3)))) q29 0 (@Tropic.checked q5 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q10 q3) (@And.left _ _ (@Slack_growth _))) :) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ q18
                            (Classical.byContradiction q31) q34 (Tropic.Mag.twoMark q5 (Q 509999999)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
                            (@Tropic.spot_intro _ _ 1 q3 11 rfl rfl) q7 q15 _ q36 (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :)
                          exact Classical.byContradiction q38)
    · (set_option backward.isDefEq.respectTransparency false in
       let q2 := hlog (hlog l)
       let q3 := l / q2
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       let q6 := Tropic.Step.zero q5
       have q10 := fun (q8 : Tropic.Good q5 false false l) => @Iff.mp (0 < l) (¬Tropic.Good q5 true true l) (Tropic.Op.ltNot q5 q6 l) (@And.right _ _ (@And.right _ _ f)) (Tropic.Step.of_zero q5 l true q8)
       let q12 := Tropic.Op.inv q5 q2
       have q14 := fun (q11 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q6 q2) (@And.left _ _ s) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q2 q12 rfl _ _)
         (@Tropic.Step.of_zero q5 q12 _ q11))
       have q17 := fun (q15 : ¬Tropic.Good q5 true false l) => @Iff.mp (0 < l) (¬Tropic.Good q5 true true l) (Tropic.Op.ltNot q5 q6 l) (@And.right _ _ (@And.right _ _ f)) (Tropic.Step.sign_cover _ _ q15)
       have q20 := fun (q18 : ¬Tropic.Good q5 true false q12) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q6 q2) (@And.left _ _ s) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q2 q12 rfl _ _)
         (@Tropic.Step.sign_cover q5 q12 q18))
       have q21 := Tropic.Step.prod_sign q5 l q12 q3 (Tropic.Op.divRow q5 l q2) false false (Classical.byContradiction q17) (Classical.byContradiction q20)
       have q23 := fun (q7 : Tropic.Good q5 true true q3) => Tropic.Step.prod_nz q5 l q12 q3 (Tropic.Op.divRow q5 l q2) q10 q14 (Tropic.Step.sign_zero _ _ q21 q7)
       have q24 := @Iff.mpr (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 q6 q3) q23
       exact Classical.byContradiction (fun (q1 : ¬0 < q3) => q1 q24))
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 := hlog (Slack 1)
       let q4 := hlog (hlog l)
       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
       let q8 : (Hy ℝ) := hnatCast idx
       let q9 := Tropic.Step.zero q7
       have q11 := fun (q5 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q9 q8) (@And.left _ _ idx_growth) (Tropic.Step.of_zero q7 q8 true q5)
       let q12 := Tropic.Step.two q7
       have q13 := Tropic.Step.cmp_link q7 q12 q8 (hlog l) (@And.left _ _ m) q11
       let q14 := Tropic.Step.one q7
       have q15 := Tropic.Step.cmp_link q7 q8 (hlog l) q14 (And.left (@And.right _ _ m)) q13
       let q17 := Tropic.Op.inv q7 q4
       have q21 := fun (q16 : Tropic.Good q7 false false q4) => have q18 := (Iff.mpr (Tropic.Step.inv_good q7 q4 q17 rfl false false) q16 :); have q19 := (Iff.mp (Tropic.Step.inv_good q7 q4 q17 rfl true true)
         (Tropic.Step.of_zero _ _ true q18) :); (@Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q9 q4) (@And.left _ _ s) q19 :)
       let q22 := chainLog 510000000
       let q23 := hlog (Q 510000000)
       let q24 := q8 ^ 1
       let q25 := q23 / q24
       let q26 := Tropic.Op.sub q7 (q3 + 1) q25
       let q27 := hlog (Q 0)
       let q28 : (Tropic.Basis q7) := { base := 25, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q14) fun h => q22) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q17) fun h => l)))
                                          (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => l / q4) (Tropic.fork q7 6 (fun h => q3) fun h => hnatCast (Qbits 510000000))) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 9
                                          (fun h => q8) fun h => q23)))) (Tropic.fork q7 16 (Tropic.fork q7 13 (Tropic.fork q7 11 (fun h => q26) (Tropic.fork q7 12 (fun h => q27) fun h => Tropic.Step.cost q7 (chainLog 0)))
         (Tropic.fork q7 14 (fun h => chainLog 0) (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 q23 q22) fun h => Tropic.Op.sub q7 q23 (hnatCast (Qbits 510000000))))) (Tropic.fork q7 19 (Tropic.fork q7 17 (fun h => q3 + 1)
         (Tropic.fork q7 18 (fun h => q25) fun h => Tropic.Op.sub q7 q27 (chainLog 0))) (Tropic.fork q7 20 (fun h => q24) (Tropic.fork q7 21 (fun h => Tropic.Op.inv q7 q24) fun h => Tropic.Op.sub q7 q3 q25)))) }
       have q29 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q28 2 q4 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 3 q17 25 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q17) q21
       let q30 := Tropic.Mag.join q7 (chainLog 0) q8
       have q33 := fun (q31 : Tropic.Good q7 false false l) => @Iff.mp (0 < l) (¬Tropic.Good q7 true true l) (Tropic.Op.ltNot q7 q9 l) (@And.right _ _ (@And.right _ _ f)) (Tropic.Step.of_zero q7 l true q31)
       have q36 := fun (q34 : Tropic.Good q7 false false q17) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q9 q4) (@And.left _ _ s) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q4 q17 rfl true true)
         (@Tropic.Step.of_zero q7 q17 _ q34))
       have q37 := Tropic.Step.prod_nz q7 l q17 (l / q4) (Tropic.Op.divRow q7 l q4) q33 q36
       have q38 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q28 4 l 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 3 q17 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 5 (l / q4) 25 rfl rfl) (Tropic.Op.divRow q7 l q4) q37
       have q39 := Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q38)
       have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q29) _ q39
       have q44 := Tropic.spot_intro q7 q28 7 (hnatCast (Qbits 510000000)) 25 rfl rfl
       have q45 := Tropic.Step.cmp_link q7 q12 l (hnatCast (Qbits 510000000)) (@And.left _ _ f) q33
       have q46 := Tropic.Mag.weak _ _ _ q12 _ _ q44 _ _ (Tropic.spot_intro q7 q28 4 l 25 rfl rfl) (@And.left _ _ (@And.right _ _ f)) q45 (Tropic.Mag.twoMark q7 q30)
       have q47 := Tropic.spot_intro q7 q28 8 (Tropic.Step.cost q7 q8) 25 rfl rfl
       have q48 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q30)
       have q49 := Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.marked _ _ _ _ _ q47 q48)
       have q51 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q28 9 q8 25 rfl rfl) _ _ q47 (Tropic.Step.cost_lb q7 q8) q11 (Tropic.Mag.twoMark q7 q30)
       have q52 := Tropic.Mag.strong _ _ q30 _ _ _ (Tropic.spot_intro q7 q28 2 q4 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 9 q8 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ s)) q21
       have q54 := Tropic.Lin.ofZero _ _ false q22 _ (@Tropic.Lin.rzNeg q7 q28 _ (@Tropic.Lin.radd q7 q28 _ _ (@Tropic.spot_intro q7 q28 15 _ 25 rfl rfl) q22 _ (Tropic.spot_intro q7 q28 1 q22 25 rfl rfl) q23 _
         (Tropic.spot_intro q7 q28 10 q23 25 rfl rfl) (@Tropic.Op.subRow q7 q23 q22)))
       have q56 := Tropic.spot_intro q7 q28 15 (Tropic.Op.sub q7 q23 q22) 25 rfl rfl
       have q57 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q23 q22)) (Tropic.Op.eqSub q7 q23 q22) (chainLog_def 510000000)
       have q59 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
       have q60 := @Iff.mp _ (¬Tropic.Cmp q7 (chainLog 0) q22 q14) (@Iff.refl _) (chainLog_gap q59)
       have q62 := fun (q53 : ¬Tropic.Cmp q7 q12 q22 q23) => have q55 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q28 10 q23 25 rfl rfl) q53 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 25 10))) q55 (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q56 q57) :);
         (Tropic.Lin.finish q7 q28 false q22 true (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q7 q28 1 q22 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15))
            (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.spot (Nat.pow 25 15))))
            (Tropic.Lin.plus _ _ _ _ _ q54 _ q58) 0 (@Tropic.checked q7 q28 _ 25 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q60) :)
       have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q22 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 10 q23 25 rfl rfl) (Classical.byContradiction q62) (Tropic.Step.cmp_z _ _ _ _ q60) (Tropic.Mag.twoMark q7 q30)
       have q64 := Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.plus _ _ _ _ q52 _ q63)
       have q66 := Tropic.spot_intro q7 q28 16 (Tropic.Op.sub q7 q23 (hnatCast (Qbits 510000000))) 25 rfl rfl
       have q67 := Tropic.Op.leSub q7 q23 (hnatCast (Qbits 510000000))
       have q68 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q23 (hnatCast (Qbits 510000000)))) q67 (@And.left _ _ (@Qbits_cmp _))
       have q72 := fun (q65 : ¬Tropic.Cmp q7 q12 q23 (hnatCast (Qbits 510000000))) => have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q44 q65)
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q66 q68) :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q28 _ q23 _ (@Tropic.Lin.radd q7 q28 _ _
         (@Tropic.spot_intro q7 q28 16 _ 25 rfl rfl) _ _ q44 q23 _ (Tropic.spot_intro q7 q28 10 q23 25 rfl rfl) (@Tropic.Op.subRow q7 q23 _))) _ q69 :);
         (Tropic.Lin.finish q7 q28 true q23 true (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q7 q28 10 q23 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 16)) (Tropic.Pack.spot
            (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))))) q70 0
            (@Tropic.checked q7 q28 _ 25 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q9 q23) (@And.left _ _ (@logQ_large _))) :)
       have q75 := fun (q73 : Tropic.Good q7 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q7 true true q23) (Tropic.Op.ltNot q7 q9 q23) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q7 q23 true q73)
       have q76 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 10 q23 25 rfl rfl) _ _ q44 (Classical.byContradiction q72) q75 (Tropic.Mag.twoMark q7 q30)
       have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q28 q3 _ (Tropic.spot_intro q7 q28 6 q3 25 rfl rfl) q14 _ (@Tropic.spot_intro q7 q28 0 q14 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 17 _ 25 rfl rfl) rfl) _
         (@Tropic.Lin.rzNeg q7 q28 _ (@Tropic.Lin.radd q7 q28 q26 _ (Tropic.spot_intro q7 q28 11 q26 25 rfl rfl) q25 _ (@Tropic.spot_intro q7 q28 18 q25 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 17 _ 25 rfl rfl)
         (@Tropic.Op.subRow q7 _ q25)))
       have q83 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q28 0 q14 25 rfl rfl)
       have q84 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q30)
       have q85 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q28 13 _ 25 rfl rfl) q84
       have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q83) _ q85
       have q87 := Tropic.spot_intro q7 q28 14 (chainLog 0) 25 rfl rfl
       have q89 := Tropic.spot_intro q7 q28 19 (Tropic.Op.sub q7 q27 (chainLog 0)) 25 rfl rfl
       have q90 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q27 _) (@chainLog_def _))
       have q94 := fun (q88 : ¬Tropic.Promo q7 true q27 (chainLog 0)) => have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q87 q88) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 25 19))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q89 q90) :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q28 _ q27 _ (@Tropic.Lin.radd q7 q28 _ _
         (@Tropic.spot_intro q7 q28 19 _ 25 rfl rfl) _ _ q87 q27 _ (Tropic.spot_intro q7 q28 12 q27 25 rfl rfl) (@Tropic.Op.subRow q7 q27 _))) _ q91 :);
         (Tropic.Lin.finish q7 q28 true q27 true (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.spot_intro q7 q28 12 q27 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot
            (Nat.pow 25 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))))) q92 0
            (@Tropic.checked q7 q28 _ 25 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q9 q27) (@And.left _ _ (@logQ_large _))) :)
       have q95 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94)
       have q98 := fun (q96 : Tropic.Good q7 false false q27) => @Iff.mp (0 < q27) (¬Tropic.Good q7 true true q27) (Tropic.Op.ltNot q7 q9 q27) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q7 q27 true q96)
       have q99 := Tropic.Mag.weak _ _ _ q12 _ _ q87 _ _ (@Tropic.spot_intro q7 q28 13 _ 25 rfl rfl) (Tropic.Step.cost_lb q7 (chainLog 0)) (Tropic.Step.cmp_link _ q12 _ _ q95 q98) (Tropic.Mag.twoMark q7 q30)
       have q100 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q28 12 q27 25 rfl rfl) _ _ q87 q95 q98 (Tropic.Mag.twoMark q7 q30)
       have q101 := Tropic.Mag.plus _ _ _ _ q86 _ (Tropic.Mag.plus _ _ _ _ q99 _ q100)
       have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 0 q14 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 12 q27 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ idx_growth))) q15 _ q101
         (@Tropic.checked q7 q28 _ 25 rfl rfl)
       have q109 := Tropic.Mag.weak _ _ _ q12 _ _ q44 _ _ (Tropic.spot_intro q7 q28 4 l 25 rfl rfl) (@And.left _ _ (@And.right _ _ f)) q45 (Tropic.Mag.rootMark q7 q12)
       have q119 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 10 q23 25 rfl rfl) _ _ q44 (Classical.byContradiction q72) q75 (Tropic.Mag.rootMark q7 q12)
       have q122 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q28 20 q24 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 9 q8 25 rfl rfl) _ _ (Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q7 q8))
       have q126 := fun (q121 : ¬Tropic.Promo q7 true q8 q24) => have q123 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q28 20 q24 25 rfl rfl) q121 :); have q124 := (Tropic.Lin.plus _ _ _ _ _
         (Tropic.Lin.ofZero _ _ true q8 _ q122) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20))) q123 :);
         (Tropic.Lin.finish q7 q28 true q8 true (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q7 q28 9 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 20)) 1) (Tropic.Pack.swap
            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 9)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20)))) q124 0 (@Tropic.checked q7 q28 _ 25 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q9 q8) (@And.left _ _ idx_growth)) :)
       have q127 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q126)
       have q128 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q28 9 q8 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 20 q24 25 rfl rfl) q127 q11 (Tropic.Mag.rootMark q7 q12)
       have q131 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q8 q4) (@Iff.refl _) (@And.right _ _ s)
       have q132 := Tropic.checked q7 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 20)) (Tropic.Pack.spot (Nat.pow 25 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 20)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 25 9))))))))) 25 rfl rfl
       have q142 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzPlus q7 q28 _ (@Tropic.Lin.radd q7 q28 _ _ (@Tropic.spot_intro q7 q28 22 _ 25 rfl rfl) q25 _ (Tropic.spot_intro q7 q28 18 q25 25 rfl rfl) q3 _
         (Tropic.spot_intro q7 q28 6 q3 25 rfl rfl) (@Tropic.Op.subRow q7 q3 q25)) _ q78)
       have q144 := Tropic.spot_intro q7 q28 22 (Tropic.Op.sub q7 q3 q25) 25 rfl rfl
       have q145 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q3 q25)) (Tropic.Op.leSub q7 q3 q25) (@And.left _ _ (@ln_Slack_bound _))
       have q149 := fun (q147 : Tropic.Good q7 true true q26) => Iff.mp (@Tropic.Op.ltNot q7 q25 _) (@And.right _ _ (@ln_Slack_bound _)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q25) q147)
       have q151 := fun (q141 : ¬Tropic.Cmp q7 q12 q26 q14) => have q143 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q28 0 q14 25 rfl rfl) q141 :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 25 0))) q143 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q144 q145) :);
         (Tropic.Lin.finish q7 q28 true q26 true (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.spot_intro q7 q28 11 q26 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22))
            (Tropic.Pack.spot (Nat.pow 25 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 0)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 18))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 25 17))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))))) (Tropic.Lin.plus _ _ _ _ _ q142 _ q146) 0
            (@Tropic.checked q7 q28 _ 25 rfl rfl) q149 :)
       have q155 := fun (q152 : Tropic.Good q7 false false q26) => have q153 := (@Iff.mpr _ (Tropic.Good q7 true true q26) (@Tropic.Op.leSub q7 _ q25) (Tropic.Step.of_zero _ _ true q152) :);
         (Iff.mp (Tropic.Op.ltNot q7 q25 (q3 + 1)) (And.right (ln_Slack_bound 1)) q153 :)
       have q156 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 11 q26 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 0 q14 25 rfl rfl) (Classical.byContradiction q151) q155 (Tropic.Mag.twoMark q7 q30)
       have q159 := Tropic.checked q7 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 25 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))))) 25 rfl rfl
       have q162 := fun (q1 : ¬Much 2 q3 (l / q4)) => have q42 := (fun (q41 : ¬Tropic.Cmp q7 q12 (l / q4) q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 5
         (l / q4) 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 6 q3 25 rfl rfl) (Classical.byContradiction q42) q37 (Tropic.Mag.twoMark q7 q30) :); have q50 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q43 _ q49) :);
         have q104 := (fun (q79 : Tropic.Cmp q7 q12 q3 q14) => have q80 := (Tropic.Mag.plus _ _ _ _ q63 _ (@Tropic.Mag.plus q7 q28 q30 _ q76 _ (@Tropic.Mag.weak q7 q28 q30 q12 q3 _ (Tropic.spot_intro q7 q28 6 q3 25 rfl rfl) q14 _
         (Tropic.spot_intro q7 q28 0 q14 25 rfl rfl) q79 (@Tropic.Step.cmp_link q7 q12 _ q3 (Classical.byContradiction q42) q37) (Tropic.Mag.twoMark q7 q30))) :); have q81 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.plus q7 q28 q30 _ q51 _ q52) _ q80 :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 0 q14 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 1 q22 25 rfl rfl) q60 q15 _
         (Tropic.Mag.plus _ _ _ _ q50 _ q81) (@Tropic.checked q7 q28 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q102) :) :); have q105 := (Tropic.Lin.ofSmall _ _ false _ true _ _
         (Tropic.spot_intro q7 q28 0 q14 25 rfl rfl) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q78) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q105 :);
         have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 5 (l / q4) 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 6 q3 25 rfl rfl) (Classical.byContradiction q42) q37 (Tropic.Mag.rootMark q7 q12) :);
         have q110 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q28 q12 _ (@Tropic.Mag.ofUnit q7 q28 q12 _ q29) _ (@Tropic.Mag.ofUnit q7 q28 q12 _ (Tropic.Mag.negUnit _ _ _ q38))) _ (Tropic.Mag.plus _ _ _ _ q108 _ q109) :);
         have q112 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q37 :); have q134 := (fun (q107 : Tropic.Cmp q7 q12 q3 q25) => have q115 := (fun (q111 : Tropic.Good q7 false false q24) => have q113 := (Iff.mpr
         (@Tropic.Step.inv_good q7 q24 _ rfl _ _) q111 :); have q114 := (Tropic.Step.prod_right _ q23 _ q25 (Tropic.Op.divRow q7 q23 q24) q113 :); (Tropic.Step.cmp_link _ _ _ _ q107 q112 q114 :) :); have q116 := (Tropic.Mag.ofInv _ _ _ _
         (Tropic.spot_intro q7 q28 20 q24 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 21 _ 25 rfl rfl) rfl q115 :); have q117 := (Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q116) :); have q118 := (Tropic.Mag.plus _ _ _ _ q117 _
         (@Tropic.Mag.ofUnit q7 q28 q12 _ (@Tropic.Mag.ofMul q7 q28 q23 _ (Tropic.spot_intro q7 q28 10 q23 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 21 _ 25 rfl rfl) q25 _ (Tropic.spot_intro q7 q28 18 q25 25 rfl rfl)
         (Tropic.Op.divRow q7 q23 q24) (@Tropic.Step.cmp_link q7 q12 q3 q25 q107 q112))) :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 6 q3 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 18 q25 25 rfl rfl) q107 q112
         (Tropic.Mag.rootMark q7 q12) :); have q129 := (Tropic.Mag.plus _ _ _ _ q119 _ (Tropic.Mag.plus _ _ _ _ q120 _ q128) :); have q130 := (Tropic.Mag.plus _ _ _ _ q110 _ (Tropic.Mag.plus _ _ _ _ q118 _ q129) :);
         have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 2 q4 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 9 q8 25 rfl rfl) q131 q21 _ q130 q132 :); (Tropic.Mag.finish _ _ q133 :) :);
         have q135 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q28 18 q25 25 rfl rfl) q134 :); have q139 := (fun (q77 : ¬Tropic.Cmp q7 q12 q3 q26) => have q136 := (Tropic.Lin.ofSmall _ _ false _ false _ _
         (Tropic.spot_intro q7 q28 11 q26 25 rfl rfl) q77 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 18)) q135 (Tropic.Pack.spot (Nat.pow 25 11)) q136 :); (Tropic.Lin.finish q7 q28 false q3 false
         (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q7 q28 6 q3 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot
         (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 18))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 25 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Lin.plus _ _ _ _ _ q106 _ q137) 0
         (@Tropic.checked q7 q28 _ 25 rfl rfl) q112 :) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 6 q3 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 11 q26 25 rfl rfl) (Classical.byContradiction q139) q112
         (Tropic.Mag.twoMark q7 q30) :); have q157 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q140 _ q156) :); have q158 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q64 _ q157) :);
         have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 0 q14 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 1 q22 25 rfl rfl) q60 q15 _ q158 q159 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q160 q102) :)
       exact Classical.byContradiction q162)
  change 1 ≺ₐ[Slack 1] max 2 (hexp (l / hlog (hlog l)))
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := hexp (l / hlog (hlog l))
   let q4 := max 2 q3
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 : (Hy ℝ) := hnatCast idx
   have q10 := fun (q5 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q8) (@And.left _ _ idx_growth) (Tropic.Step.of_zero q7 q8 true q5)
   let q11 := Tropic.Step.two q7
   have q12 := Tropic.Step.cmp_link q7 q11 q8 (hlog l) (@And.left _ _ m) q10
   let q13 := Tropic.Step.one q7
   have q14 := Tropic.Step.cmp_link q7 q8 (hlog l) q13 (And.left (@And.right _ _ m)) q12
   have q18 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q3) (Tropic.fork q7 2 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q3) }) 3 (Tropic.Op.sub q7 q4 q3) 7 rfl rfl
   have q19 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q3) (Tropic.fork q7 2 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q3) }) 1 q3 7 rfl rfl
   have q20 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q3) (Tropic.fork q7 2 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q3) }) 2 q4 7 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 (Tropic.Op.subRow q7 q4 q3)
   have q22 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q21)
   have q23 := Tropic.Lin.ofGood _ _ true q3 false _ _ q18 (Tropic.Op.maxY q7 2 q3)
   have q26 := fun (q17 : ¬Tropic.Promo q7 true q3 q4) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q17) (Tropic.Pack.spot (Nat.pow 7 3)) q23 :);
     (Tropic.Lin.finish q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q3) (Tropic.fork q7 2 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1))
        (@Tropic.spot_intro q7 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q24) 0 (@Tropic.checked q7 _ _ 7 rfl rfl) (@Iff.mp _ _
     (@Tropic.Op.ltNot q7 _ q3) pos) :)
   have q27 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26)
   have q28 := @Iff.mp _ (¬Tropic.Cmp q7 (Slack 1) q3 q13) (@Iff.refl _) g
   have q29 := Tropic.Step.cmp_link _ q11 _ _ q27 (Tropic.Step.cmp_z _ _ _ _ q28)
   have q30 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q3) (Tropic.fork q7 2 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q3) }) 0 q13 7 rfl rfl
   have q33 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q3) (Tropic.fork q7 2 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q3) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q35 := fun (q1 : ¬Much (Slack 1) 1 q4) => have q16 := (fun (q15 : ¬Tropic.Cmp q7 (Slack 1) q4 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q30 (Classical.byContradiction q16) q29
     (Tropic.Mag.rootMark q7 (Slack 1)) :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.weak q7 _ _ q11 q3 _ q19 q4 _ q20 q27 (Tropic.Step.cmp_z _ _ _ _ q28) (@Tropic.Mag.twoMark q7 _)) :);
     have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q19 q28 q14 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
   exact Classical.byContradiction q35)

lemma low_slack {j} (h : 0 < j) : Oracle.Low (SlackS j) := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ j from h) with rfl|k
  · (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Slack 1
     have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q5 true q2)
     let q8 := Scale.v (SlackS 1)
     let q9 := Tropic.Step.one q4
     have q10 := Tropic.Step.cmp_link q4 q8 q5 q9 (@And.right _ _ (@SlackS_cmp _)) q7
     have q13 := @Iff.mp _ (¬Tropic.Cmp q4 q5 precision q9) (@Iff.refl _) slack_precision
     let q14 := Tropic.Step.cost q4 q8
     have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q16 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q14) (Tropic.fork q4 1 (fun h => q9) fun h => q8)) (Tropic.fork q4 3 (fun h => precision) (Tropic.fork q4 4 (fun h => 2) fun h =>
       Tropic.Op.sub q4 2 q8)) }) 1 q9 11 rfl rfl
     have q17 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q16)
     let q19 := Tropic.Step.two q4
     have q22 := fun (q20 : Tropic.Good q4 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q20)
     have q24 := Tropic.Mag.ofUnit q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q14) (Tropic.fork q4 1 (fun h => q9) fun h => q8)) (Tropic.fork q4 3 (fun h => precision) (Tropic.fork q4 4 (fun h => 2) fun h =>
       Tropic.Op.sub q4 2 q8)) }) q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q17
     have q29 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q14) (Tropic.fork q4 1 (fun h => q9) fun h => q8)) (Tropic.fork q4 3 (fun h => precision) (Tropic.fork q4 4 (fun h => 2) fun h =>
       Tropic.Op.sub q4 2 q8)) }) 0 q14 11 rfl rfl
     have q30 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q14) (Tropic.fork q4 1 (fun h => q9) fun h => q8)) (Tropic.fork q4 3 (fun h => precision) (Tropic.fork q4 4 (fun h => 2) fun h =>
       Tropic.Op.sub q4 2 q8)) }) 2 q8 11 rfl rfl
     have q33 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q9 _ q16 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _
       (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q8 _ q30 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q8)))
     have q34 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q14) (Tropic.fork q4 1 (fun h => q9) fun h => q8)) (Tropic.fork q4 3 (fun h => precision) (Tropic.fork q4 4 (fun h => 2) fun h =>
       Tropic.Op.sub q4 2 q8)) }) 5 (Tropic.Op.sub q4 2 q8) 11 rfl rfl
     have q35 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q8)) (Tropic.Op.leSub q4 2 q8) (Scale.two_le (SlackS 1))
     have q38 := fun (q32 : ¬Tropic.Promo q4 true q9 q8) => have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q30 q32) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q34 q35) :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q14) (Tropic.fork q4 1 (fun h => q9) fun h => q8)) (Tropic.fork q4 3 (fun h =>
                                                                          precision) (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 q8)) }) true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) q16 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 1
                                                                          (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
     have q39 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q38)
     have q40 := Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ q16 (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q19 _ _ q39 q10) (Tropic.Mag.rootMark q4 q5)
     have q43 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q14) (Tropic.fork q4 1 (fun h => q9) fun h => q8)) (Tropic.fork q4 3 (fun h => precision) (Tropic.fork q4 4 (fun h => 2) fun h =>
       Tropic.Op.sub q4 2 q8)) }) 3 precision 11 rfl rfl
     have q45 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q14) (Tropic.fork q4 1 (fun h => q9) fun h => q8)) (Tropic.fork q4 3 (fun h => precision) (Tropic.fork q4 4 (fun h => 2) fun h =>
       Tropic.Op.sub q4 2 q8)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
     have q47 := fun (q1 : ¬Low (SlackS 1)) => have q12 := (fun (q11 : ¬Tropic.Cmp q4 q8 precision q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q28 := (fun (q18 : Tropic.Cmp q4 q19 q14 q9) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q4 _ 0 q14 11 rfl rfl) _ _ q16 q18 q22 (Tropic.Mag.twoMark q4 q5) :); have q25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q24 _ q23)
       (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q16 (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q13) q25 :);
       have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) q13 q10 _ q26 (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :);
       have q31 := (Tropic.Mag.weak _ _ _ q19 _ _ q29 _ _ q30 (Tropic.Step.cost_ub _ _ q28) q22 (Tropic.Mag.twoMark q4 q5) :); have q41 := (Tropic.Mag.plus _ _ _ _ q31 _ q40 :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q24 _ q41) (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ q16 (Classical.byContradiction q12)
       (Tropic.Step.cmp_z _ _ _ _ q13) q42 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q43 q13 q10 _ q44 q45 :); (Tropic.Mag.finish _ _ q46 :)
     exact Classical.byContradiction q47)
  · (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Slack j
     let q6 := Tropic.Step.zero q4
     have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Slack_growth j)) (Tropic.Step.of_zero q4 q5 true q2)
     let q9 := Scale.v (SlackS j)
     let q10 := Tropic.Step.one q4
     have q11 := Tropic.Step.cmp_link q4 q9 q5 q10 (@And.right _ _ (@SlackS_cmp j)) q8
     let q14 := Slack 1
     have q15 := @Iff.mp _ (¬Tropic.Cmp q4 q14 precision q10) (@Iff.refl _) slack_precision
     let q16 := Tropic.Step.cost q4 q9
     have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q18 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q16) fun h => q10) (Tropic.fork q4 2 (fun h => q9) fun h => precision)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h =>
       q14) fun h => Tropic.Step.cost q4 q14) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 q9)) }) 1 q10 11 rfl rfl
     have q19 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q18)
     have q20 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 q14 q5) _ q19
     let q22 := Tropic.Step.two q4
     have q25 := fun (q23 : Tropic.Good q4 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q23)
     have q32 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q16) fun h => q10) (Tropic.fork q4 2 (fun h => q9) fun h => precision)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h =>
       q14) fun h => Tropic.Step.cost q4 q14) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 q9)) }) 0 q16 11 rfl rfl
     have q33 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q16) fun h => q10) (Tropic.fork q4 2 (fun h => q9) fun h => precision)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h =>
       q14) fun h => Tropic.Step.cost q4 q14) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 q9)) }) 2 q9 11 rfl rfl
     have q34 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q14 q5)
     have q37 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) q10 _ q18 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _
       (@Tropic.spot_intro q4 _ 7 _ 11 rfl rfl) q9 _ q33 _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q9)))
     have q38 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q16) fun h => q10) (Tropic.fork q4 2 (fun h => q9) fun h => precision)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h =>
       q14) fun h => Tropic.Step.cost q4 q14) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 q9)) }) 7 (Tropic.Op.sub q4 2 q9) 11 rfl rfl
     have q39 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q9)) (Tropic.Op.leSub q4 2 q9) (Scale.two_le (SlackS j))
     have q42 := fun (q36 : ¬Tropic.Promo q4 true q10 q9) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q33 q36) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q38 q39) :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q16) fun h => q10) (Tropic.fork q4 2 (fun h => q9) fun h =>
                                                                                                   precision)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q14) fun h => Tropic.Step.cost q4 q14) (Tropic.fork q4 6 (fun h => 2) fun h =>
                                                                           Tropic.Op.sub q4 2 q9)) }) true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                           (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 1 (@Tropic.checked q4 _ _ 11 rfl rfl)
                                                                           (Tropic.Step.pos_one q4) :)
     have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
     have q44 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ q18 (@And.left _ _ (@SlackS_cmp j)) (Tropic.Step.cmp_link _ q22 _ _ q43 q11) (@Tropic.Mag.rightMark q4 _ q14 q5 (@Tropic.Mag.rootMark q4 _))
     have q47 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q16) fun h => q10) (Tropic.fork q4 2 (fun h => q9) fun h => precision)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h =>
       q14) fun h => Tropic.Step.cost q4 q14) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 q9)) }) 3 precision 11 rfl rfl
     have q49 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q16) fun h => q10) (Tropic.fork q4 2 (fun h => q9) fun h => precision)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h =>
       q14) fun h => Tropic.Step.cost q4 q14) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 q9)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
     have q53 := fun (q51 : Tropic.Good q4 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 q6 q14) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q14 true q51)
     have q54 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q16) fun h => q10) (Tropic.fork q4 2 (fun h => q9) fun h => precision)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h =>
       q14) fun h => Tropic.Step.cost q4 q14) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 q9)) }) 4 q14 11 rfl rfl
     have q55 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q16) fun h => q10) (Tropic.fork q4 2 (fun h => q9) fun h => precision)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h =>
       q14) fun h => Tropic.Step.cost q4 q14) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 q9)) }) 5 (Tropic.Step.cost q4 q14) 11 rfl rfl
     have q56 := Tropic.Mag.weak _ _ _ q22 _ _ q54 _ _ q55 (Tropic.Step.cost_lb q4 q14) q53 q34
     have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q14 _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) (@Tropic.Mag.leftMark q4 _ q14 q5 (@Tropic.Mag.rootMark q4 _))) _ q56
     have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (Tropic.Mag.ofOne _ _ _ q18)) _ q57
     have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q4 _ 4 q14 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Slack_gap _ j k)) q11 _ q58 (@Tropic.checked q4 _ _ 11 rfl rfl)
     have q61 := fun (q1 : ¬Low (SlackS j)) => have q13 := (fun (q12 : ¬Tropic.Cmp q4 q9 precision q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :); have q31 := (fun (q21 : Tropic.Cmp q4 q22 q16 q10) =>
       have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q16 11 rfl rfl) _ _ q18 q21 q25 (Tropic.Mag.twoMark q4 q14) :); have q27 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q14 _ q19) _ q26 :);
       have q28 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q16 11 rfl rfl) _ q27 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q18
       (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q15) q28 :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) q15 q11 _ q29 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
       (Tropic.Mag.finish _ _ q30 :) :); have q35 := (Tropic.Mag.weak _ _ _ q22 _ _ q32 _ _ q33 (Tropic.Step.cost_ub _ _ q31) q25 q34 :); have q45 := (Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q35 _ q44) :);
       have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q45 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ q18 (Classical.byContradiction q13)
       (Tropic.Step.cmp_z _ _ _ _ q15) q46 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q47 q15 q11 _ q48 q49 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q59) :)
     exact Classical.byContradiction q61)


lemma cloud_thin : Oracle.Thin (Cloud 1) := by
  have : 2 ≤ precision := le_max_left ..
  apply hexp_gap
  · change 2 ≤ Cloud 1; (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q3 := Cloud 1
                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                         let q6 := Tropic.Step.one q5
                         have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 1000000000000) q3 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Cloud_growth _)))
                         have q10 := fun (q8 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                         have q12 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 2 q3) }) 2 2 11 rfl rfl
                         have q13 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 2 q3) }) 0 q6 11 rfl rfl
                         have q14 := Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ (Tropic.Op.castRow q5 2)
                         have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q3 _ (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl) _ _ q12 (@Tropic.Op.subRow q5 _ q3))
                         have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                         have q20 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 2 q3) }) 3
                           (Tropic.Op.sub q5 2 q3) 11 rfl rfl
                         have q29 := fun (q27 : Tropic.Good q5 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) (@And.left _ _ (@Cloud_growth _))
                           (Tropic.Step.of_zero q5 q3 true q27)
                         have q30 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 2 q3) }) 1 q3 11 rfl rfl
                         have q32 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 2 q3) }) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                         have q34 := fun (q1 : ¬2 ≤ q3) => have q19 := (fun (q17 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3) (@Tropic.Step.sign_cover q5 _ q17)) :);
                           have q21 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q20 (Classical.byContradiction q19) :); have q26 := (fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q3 q6) => have q22 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q11) 2 :); have q23 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.spot (Nat.pow 11 3)) q21 :); have q24 := (Tropic.Lin.plus _ _ _ _ _
                           (Tropic.Lin.ofZero _ _ true q3 _ q16) _ q23 :); (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => 2) fun h =>
                           Tropic.Op.sub q5 2 q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                           (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                           (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) (Tropic.Pack.spot
                           (Nat.pow 11 3)))) q24 0 (@Tropic.checked q5 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q3) (@And.left _ _ (@Cloud_growth _))) :) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ q13
                           (Classical.byContradiction q26) q29 (Tropic.Mag.twoMark q5 (Q 1000000000000)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q30 q7 q10 _ q31 q32 :); (Tropic.Mag.finish _ _ q33 :)
                         exact Classical.byContradiction q34)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Step.one q3
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 precision) fun h => precision) }) 0 2 11 rfl rfl
     have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 precision) fun h => precision) }) 1 q4 11 rfl rfl
     have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
     have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 precision)
     have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
     have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 precision) fun h => precision) }) 3 precision 11 rfl rfl
     have q15 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 precision) fun h => precision) }) 2
       (Tropic.Op.sub q3 2 precision) 11 rfl rfl
     have q16 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 precision)) (Tropic.Op.leSub q3 2 precision) this
     have q19 := fun (q1 : ¬0 < precision) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true precision) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q11) :); have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13
       (Classical.byContradiction q12) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q16) :);
       (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 precision) fun h => precision) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1))
          (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q17) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
     exact Classical.byContradiction q19)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := Slack 1
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
     let q10 := Tropic.Step.two q6
     have q12 := @Iff.mp _ (¬Tropic.Cmp q6 q3 precision (Tropic.Step.one q6)) (@Iff.refl _) slack_precision
     have q13 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => precision) (Tropic.fork q6 2 (fun h => q3) fun h => Tropic.Step.cost q6 q3) }) 1 precision 9 rfl rfl
     have q14 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => precision) (Tropic.fork q6 2 (fun h => q3) fun h => Tropic.Step.cost q6 q3) }) 2 q3 9 rfl rfl
     have q19 := fun (q17 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q6 q3 true q17)
     have q20 := Tropic.Mag.weak _ _ _ q10 _ _ q14 _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) (Tropic.Step.cost_lb q6 q3) q19 (Tropic.Mag.twoMark q6 q3)
     have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q3 q3 _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) (@Tropic.Mag.rootMark q6 q3)) _ q20
     have q22 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => precision) (Tropic.fork q6 2 (fun h => q3) fun h => Tropic.Step.cost q6 q3) }) 0
       (Tropic.Step.one q6) 9 rfl rfl
     have q23 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => precision) (Tropic.fork q6 2 (fun h => q3) fun h => Tropic.Step.cost q6 q3) }) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 9 2))))))) 9 rfl rfl
     have q25 := fun (q1 : ¬Much 2 q3 precision) => have q11 := (fun (q9 : ¬Tropic.Cmp q6 q10 precision q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q14 (Classical.byContradiction q11)
       (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q6 q3) :); have q16 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q3 _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 _ 9 rfl rfl))) _ q15 :);
       have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q13 q12 q8 _ (Tropic.Mag.plus _ _ _ _ q16 _ q21) q23 :); (Tropic.Mag.finish _ _ q24 :)
     exact Classical.byContradiction q25)
