-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.ActData
public import OAI.NumberTheory.ShaFiniteness.Initial.Invite

/-!
# A spectator meeting the initial-model bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.RankCircuits EC ScaleSeq NSA Growth

private lemma dy {x : ℝˢ} (h : 1 ≤ x) : ∃ m, PowTwo m ∧ x ≤ m ∧ (m : ℝˢ) ≤ 2*x := by
  (suffices q0 : ∀ {x : ℝ}, OfNat.ofNat (nat_lit 1) ≤ x → ∃ (m : ℕ), (∃ (k : ℕ), m = Nat.cast (nat_lit 2) ^ k) ∧ x ≤ Nat.cast m ∧ Nat.cast m ≤ Nat.cast (nat_lit 2) * x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q39 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q37 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q36 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 1 ≤ q2 (q7.run i)) => have q32 := (fun (q9 : Obj.El (fixed ℕ)) (q10 : Reidx q7.stage) (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10.stage q9 q11) => have q19 := (fun (q13 : Obj.El (fixed ℕ))
        (q14 : Reidx q10.stage) (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q13) _ (@Transfer.Prog.models_push _ _ _ _ _ q13 _ q15
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _)) q16) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q12 q14) q17 :) :); have q20 := (@Transfer.tr_ex q10.stage (fixed ℕ)
        (fun i => ℕ) ((fun k => q9 = 2 ^ k : (Obj.El (fixed ℕ) → Prop)) :) (fun i k => q11 i = Nat.cast 2 ^ k :) (@Transfer.tr_std q10.stage Type ℕ) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2
        (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ q11 (@Transfer.Prog.models_empty q10.stage) q12 :);
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q9) _ (fun i => Nat.cast (q11 i)) q21 q23 :);
        have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q9) _ (fun i => Nat.cast (q11 i))
        (@Transfer.Prog.models_empty q10.stage) q23 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std _ ℝ _)) (Rep.reidx (Rep.reidx q3 q7) q10)) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (2 * x) _ (fun i => Nat.cast 2 * q2
        (q7.run (q10.run i))) q26 q28 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :); (Transfer.tr_and (PowTwo q9) _ _ _ q20 (Transfer.tr_and _ _ _ _ q25 q30) :) :); have q33 := (Transfer.tr_ex _ _ (fun m =>
        PowTwo m ∧ x ≤ hnatCast m ∧ hnatCast m ≤ 2 * x) (fun i m => (∃ k, m = Nat.cast 2 ^ k) ∧ q2 (q7.run i) ≤ Nat.cast m ∧ Nat.cast m ≤ Nat.cast 2 * q2 (q7.run i) :) (@Transfer.tr_std q7.stage Type ℕ) q32 :);
        have q35 := (Transfer.finish _ _ q33 (fun (q34 : ShelfModel.Sample) => q0 (q8 q34)) :); (Transfer.doneBase q7.stage _ q35 :) :); (Transfer.dischargeProof _ _ _ h _ q6 q36 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q37 :)
      exact Transfer.doneClose _ _ q39); clear x h; intro x h)
  exact ⟨_, (upDySpec x).2.1, (upDySpec x).2.2.1, by simpa [max_eq_right h]
    using (upDySpec x).2.2.2⟩

theorem spectator : ∃ sp : Spectator, sp.n = QN 1000000000 ∧
    (hcard sp.S : ℝˢ) ≤ Cloud 650000000 := by
  obtain ⟨m,d,h₁,h₂⟩ := dy (x := Cloud 650000001) (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := Cloud 650000001
                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                       let q5 := Tropic.Step.one q4
                                                       have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 1000000000000) q2 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Cloud_growth _)))
                                                       have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                                       have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Op.sub q4 q5 q2) }) 2
                                                         (Tropic.Op.sub q4 q5 q2) 7 rfl rfl
                                                       have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Op.sub q4 q5 q2) }) 1 q2 7 rfl rfl
                                                       have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Op.sub q4 q5 q2) }) 0 q5 7 rfl rfl
                                                       have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q4 q5 q2)
                                                       have q15 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                       have q25 := fun (q23 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _ (@Cloud_growth _))
                                                         (Tropic.Step.of_zero q4 q2 true q23)
                                                       have q27 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Op.sub q4 q5 q2) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 7 1))))) 7 rfl rfl
                                                       have q29 := fun (q1 : ¬1 ≤ q2) => have q18 := (fun (q16 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q5 q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q5 q2)
                                                         (@Tropic.Step.sign_cover q4 _ q16)) :); have q19 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 (Classical.byContradiction q18) :); have q22 := (fun (q10 : ¬Tropic.Cmp q4
                                                         (Tropic.Step.two q4) q2 q5) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q10)
                                                         (Tropic.Pack.spot (Nat.pow 7 2)) q19 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                         Tropic.Op.sub q4 q5 q2) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2)
                                                         (@And.left _ _ (@Cloud_growth _))) :) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q13 (Classical.byContradiction q22) q25 (Tropic.Mag.twoMark q4 (Q 1000000000000)) :);
                                                         have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q12 q6 q9 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                                       exact Classical.byContradiction q29))
  have h : (m : ℝˢ) ≤ Cloud 650000000 := by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := Cloud 650000000
                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                             have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                             let q8 := Cloud 650000001
                                             have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have q10 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                   Tropic.Step.cost q5 q8) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 (hnatCast m) q2) fun h => hnatCast m) (Tropic.fork q5 6
                                               (fun h => 2 * q8) fun h => Tropic.Op.sub q5 (hnatCast m) (2 * q8))) }) 0 (Tropic.Step.one q5) 15 rfl rfl
                                             have q11 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.ofOne _ _ _ q10)
                                             have q12 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                   Tropic.Step.cost q5 q8) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 (hnatCast m) q2) fun h => hnatCast m) (Tropic.fork q5 6
                                               (fun h => 2 * q8) fun h => Tropic.Op.sub q5 (hnatCast m) (2 * q8))) }) 2 (Tropic.Step.cost q5 q8) 15 rfl rfl
                                             have q13 := Tropic.Mag.marked _ _ _ _ _ q12 (Tropic.Mag.rootMark q5 q8)
                                             have q16 := fun (q14 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Cloud_growth _))
                                               (Tropic.Step.of_zero q5 q8 true q14)
                                             let q17 := Tropic.Step.two q5
                                             have q18 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q5 _ 3 q8 15 rfl rfl) _ _ q12 (Tropic.Step.cost_lb q5 q8) q16 (Tropic.Mag.twoMark q5 q8)
                                             have q20 := Tropic.Op.scaleMul q5 2 q8 (2 * q8) 1 2 rfl (Tropic.Op.castRow q5 2)
                                             have q21 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                   Tropic.Step.cost q5 q8) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 (hnatCast m) q2) fun h => hnatCast m) (Tropic.fork q5 6
                                               (fun h => 2 * q8) fun h => Tropic.Op.sub q5 (hnatCast m) (2 * q8))) }) 6 (2 * q8) 15 rfl rfl
                                             have q22 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                   Tropic.Step.cost q5 q8) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 (hnatCast m) q2) fun h => hnatCast m) (Tropic.fork q5 6
                                               (fun h => 2 * q8) fun h => Tropic.Op.sub q5 (hnatCast m) (2 * q8))) }) 3 q8 15 rfl rfl
                                             have q23 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q21 _ _ q22 _ _ q20)
                                             have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 7 _ 15 rfl rfl) _ _ q21 _ _ (@Tropic.spot_intro q5 _ 5 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ _))
                                             have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 15 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) _ _
                                               (@Tropic.spot_intro q5 _ 5 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2))) _ q24
                                             have q29 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                   Tropic.Step.cost q5 q8) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 (hnatCast m) q2) fun h => hnatCast m) (Tropic.fork q5 6
                                               (fun h => 2 * q8) fun h => Tropic.Op.sub q5 (hnatCast m) (2 * q8))) }) 4 (Tropic.Op.sub q5 (hnatCast m) q2) 15 rfl rfl
                                             have q33 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                   Tropic.Step.cost q5 q8) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 (hnatCast m) q2) fun h => hnatCast m) (Tropic.fork q5 6
                                               (fun h => 2 * q8) fun h => Tropic.Op.sub q5 (hnatCast m) (2 * q8))) }) 7 (Tropic.Op.sub q5 (hnatCast m) (2 * q8)) 15 rfl rfl
                                             have q34 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (hnatCast m) (2 * q8))) (Tropic.Op.leSub q5 (hnatCast m) (2 * q8)) h₂
                                             have q38 := @Nat.le_of_ble_eq_true (Nat.succ 650000000) 650000001 rfl
                                             have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q8 q2 (Tropic.Step.one q5)) (@Iff.refl _) (Cloud_gap q38)
                                             have q40 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                   Tropic.Step.cost q5 q8) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 (hnatCast m) q2) fun h => hnatCast m) (Tropic.fork q5 6
                                               (fun h => 2 * q8) fun h => Tropic.Op.sub q5 (hnatCast m) (2 * q8))) }) 1 q2 15 rfl rfl
                                             have q43 := Tropic.checked q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                Tropic.Step.cost q5 q8) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 (hnatCast m) q2) fun h => hnatCast m) (Tropic.fork q5 6
                                               (fun h => 2 * q8) fun h => Tropic.Op.sub q5 (hnatCast m) (2 * q8))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 1))))))) 15 rfl rfl
                                             have q45 := fun (q1 : ¬hnatCast m ≤ q2) => have q28 := (fun (q26 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (hnatCast m) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2)
                                               (@Tropic.Step.sign_cover q5 _ q26)) :); have q30 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 (Classical.byContradiction q28) :); have q31 := (Tropic.Lin.plus _ _ _ _ _
                                               (Tropic.Lin.ofZero _ _ true q2 _ q25) (Tropic.Pack.spot (Nat.pow 15 4)) q30 :); have q37 := (fun (q19 : ¬Tropic.Cmp q5 q17 q2 q8) => have q32 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q19) 2 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))
                                               (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q33 q34) :); (Tropic.Lin.finish q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2)
                                                                                                                         (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q8) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
                                               Tropic.Op.sub q5 (hnatCast m) q2) fun h => hnatCast m) (Tropic.fork q5 6 (fun h => 2 * q8) fun h => Tropic.Op.sub q5 (hnatCast m) (2 * q8))) }) true q2 true (Tropic.Pack.spot (Nat.pow 15 1))
                                               (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                                               (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                               (Nat.pow 15 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot
                                               (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 3))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0 (@Tropic.checked q5 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q2)
                                               (@And.left _ _ (@Cloud_growth _))) :) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q22 (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q5 q8) :);
                                               have q42 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q11 _ q13) _ (Tropic.Mag.plus _ _ _ _ q18 _ q41) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q40 q39 q7 _ q42 q43 :);
                                               (Tropic.Mag.finish _ _ q44 :)
                                             exact Classical.byContradiction q45)
  have f : Fits (HFin m) (QN 1000000000) := by
    constructor
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 : (Hy ℝ) := hnatCast (QN 1000000000)
       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
       let q7 := Tropic.Step.one q6
       have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
       let q11 := Tropic.Step.two q6
       let q14 := Q 1000000000
       have q15 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q14) (Tropic.fork q6 2 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q14) }) 3 (Tropic.Op.sub q6 q3 q14) 7 rfl rfl
       have q16 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q14) (Tropic.fork q6 2 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q14) }) 1 q14 7 rfl rfl
       have q17 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q14) (Tropic.fork q6 2 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q14) }) 2 q3 7 rfl rfl
       have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 (Tropic.Op.subRow q6 q3 q14)
       have q19 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzNeg _ _ _ q18)
       have q20 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 q14) (@QN_cast _))
       have q23 := fun (q13 : ¬Tropic.Cmp q6 q11 q14 q3) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q13) (Tropic.Pack.spot (Nat.pow 7 3))
         (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q15 q20) :); (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q14) (Tropic.fork q6 2 (fun h => q3) fun h =>
                                                            Tropic.Op.sub q6 q3 q14) }) true q14 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q14 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q21) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) (@Iff.mp _ _
         (@Tropic.Op.ltNot q6 _ q14) (@And.left _ _ (@Q_large _))) :)
       have q26 := fun (q24 : Tropic.Good q6 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q14 true q24)
       have q27 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q26
       have q28 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q14) (Tropic.fork q6 2 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q14) }) 0 q7 7 rfl rfl
       have q31 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q14 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
       have q32 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q14) (Tropic.fork q6 2 (fun h => q3) fun h => Tropic.Op.sub q6 q3 q14) }) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
       have q34 := fun (q1 : ¬Much 2 1 q3) => have q12 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q28 (Classical.byContradiction q12) q27
         (Tropic.Mag.rootMark q6 q11) :); have q30 := (Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q6 _ q11 q11 q14 _ q16 q3 _ q17 (Classical.byContradiction q23) q26 (Tropic.Mag.rootMark q6 q11)) :);
         have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q16 q31 q9 _ q30 q32 :); (Tropic.Mag.finish _ _ q33 :)
       exact Classical.byContradiction q34)
    rw [hcard_hFin]
    have l := show 0 ≤ hlog m ∧ hlog m ≤ hlog (Cloud 650000000) from by
      have o : (1 : ℝˢ) ≤ m := by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                   let q4 := Cloud 650000001
                                   let q5 := Tropic.Step.one q3
                                   have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Q 1000000000000) q4 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Cloud_growth _)))
                                   have q9 := fun (q7 : Tropic.Good q3 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                   have q11 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 q5 (hnatCast m)) (Tropic.fork q3 3
                                     (fun h => hnatCast m) fun h => Tropic.Op.sub q3 q4 (hnatCast m))) }) 2 (Tropic.Op.sub q3 q5 (hnatCast m)) 11 rfl rfl
                                   have q12 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 q5 (hnatCast m)) (Tropic.fork q3 3
                                     (fun h => hnatCast m) fun h => Tropic.Op.sub q3 q4 (hnatCast m))) }) 3 (hnatCast m) 11 rfl rfl
                                   have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 q5 (hnatCast m)) (Tropic.fork q3 3
                                     (fun h => hnatCast m) fun h => Tropic.Op.sub q3 q4 (hnatCast m))) }) 0 q5 11 rfl rfl
                                   have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q3 q5 (hnatCast m))
                                   have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) (Tropic.Op.subRow q3 q4 (hnatCast m))
                                   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                   have q22 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 q5 (hnatCast m)) (Tropic.fork q3 3
                                     (fun h => hnatCast m) fun h => Tropic.Op.sub q3 q4 (hnatCast m))) }) 4 (Tropic.Op.sub q3 q4 (hnatCast m)) 11 rfl rfl
                                   have q23 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (hnatCast m))) (Tropic.Op.leSub q3 q4 (hnatCast m)) h₁
                                   have q29 := fun (q27 : Tropic.Good q3 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (@And.left _ _ (@Cloud_growth _))
                                     (Tropic.Step.of_zero q3 q4 true q27)
                                   have q30 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 q5 (hnatCast m)) (Tropic.fork q3 3
                                     (fun h => hnatCast m) fun h => Tropic.Op.sub q3 q4 (hnatCast m))) }) 1 q4 11 rfl rfl
                                   have q32 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 q5 (hnatCast m)) (Tropic.fork q3 3 (fun h =>
                                     hnatCast m) fun h => Tropic.Op.sub q3 q4 (hnatCast m))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                   have q34 := fun (q1 : @Not (@LE.le (Obj.El (fixed ℝ)) _ 1 (hnatCast m))) => have q20 := (fun (q18 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q5 (hnatCast m))) => q1 (@Iff.mpr _ _
                                     (@Tropic.Op.leSub q3 q5 _) (@Tropic.Step.sign_cover q3 _ q18)) :); have q21 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q11 (Classical.byContradiction q20) :); have q24 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.spot (Nat.pow 11 2)) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q22 q23) :); have q26 := (fun (q10 : ¬Tropic.Cmp q3
                                     (Tropic.Step.two q3) q4 q5) => have q17 := (Tropic.Lin.plus q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 q5
                                     (hnatCast m)) (Tropic.fork q3 3 (fun h => hnatCast m) fun h => Tropic.Op.sub q3 q4 (hnatCast m))) }) true q4 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
                                     (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Lin.ofZero _ _ true q4 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q10) :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h =>
                                     Tropic.Op.sub q3 q5 (hnatCast m)) (Tropic.fork q3 3 (fun h => hnatCast m) fun h => Tropic.Op.sub q3 q4 (hnatCast m))) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1))
                                     (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                     (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                     (Tropic.Lin.plus _ _ _ _ _ q17 _ q24) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q4) (@And.left _ _ (@Cloud_growth _))) :) :);
                                     have q31 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ q13 (Classical.byContradiction q26) q29 (Tropic.Mag.twoMark q3 (Q 1000000000000)) :);
                                     have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q30 q6 q9 _ q31 q32 :); (Tropic.Mag.finish _ _ q33 :)
                                   exact Classical.byContradiction q34)
      generalize Cloud 650000000 = x at h ⊢
      (suffices q0 : ∀ (x9 : ℕ), (@LE.le ℝ _ 1 (Nat.cast x9)) → ∀ (x : ℝ), Nat.cast x9 ≤ x → 0 ≤ Real.log (Nat.cast x9) ∧ Real.log (Nat.cast x9) ≤ Real.log x from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed ℝ
          have q40 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q38 := (fun (q2 : ShelfModel.Sample → ℕ)
            (q3 : Rep q1 m q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast m) _ (fun i => Nat.cast (q2 i)) q5 q7 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 ≤ ρ.2) _ _ q8 :); have q37 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), @LE.le ℝ _ 1 (Nat.cast (q2 (q10.run i)))) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2
            (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
            ℝ) q4 _ (hnatCast m) _ (fun i => Nat.cast (q2 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q15 :); have q35 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q10.stage x q12) => have q17 := (Transfer.Prog.models_push _
            (fun ρ => ℝ) q4 _ x _ q12 q16 q13 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q34 := (fun (q19 : Reidx q10.stage) (q20 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q10.run
            (q19.run i))) ≤ q12 (q19.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage ℝ 0) :);
            have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast m) _ (fun i => Nat.cast (q2 (q10.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q4
            (@hnatCast._proof_1 ℝ Real.instNatCast m) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx _ _ _ m _ (Rep.reidx q3 q10) q19))) :);
            have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast m)) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog (hnatCast m)) _ (fun i => Real.log (Nat.cast (q2 (q10.run
            (q19.run i))))) q21 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q12 (q19.run i))
            (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q13 q19) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 x) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog (hnatCast m)) _ (fun i =>
            Real.log (Nat.cast (q2 (q10.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q23 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog x) _ (fun i => Real.log (q12 (q19.run i))) q28 q27 :);
            have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 _ (q11 (q19.run q31)) _ (q20 q31) :); have q33 := (Transfer.finish _ _
            (Transfer.tr_and _ _ _ _ q25 q30) q32 :); (Transfer.doneBase q19.stage _ q33 :) :); (Transfer.dischargeProof _ _ _ h _ q18 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℝ) q35 :) :);
            (Transfer.dischargeProof _ _ _ o _ q9 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :)
          exact Transfer.doneClose _ _ q40); clear m d h₁ h₂ o x h; intro m o x h)
      exact ⟨Real.log_nonneg o, Real.log_le_log (zero_lt_one.trans_le o) h⟩
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := hlog (hnatCast m)
     let q4 : (Hy ℝ) := hnatCast (QN 1000000000)
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     have q9 := fun (q5 : Tropic.Good q7 false false (Tropic.Step.one q7)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
     let q11 := Tropic.Step.two q7
     let q14 := Q 1000000000
     let q15 := Slack 650000000
     let q16 := Slack 0
     let q17 := Q 510000000
     let q18 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q14) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q3)
                                        fun h => Tropic.Step.cost q7 q15) (Tropic.fork q7 5 (fun h => q15) fun h => q16))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 q17) (Tropic.fork q7 8 (fun h => q17) fun h =>
       Tropic.Op.sub q7 q4 q14)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Op.sub q7 q3 (hlog (Cloud 650000000))) fun h => hlog (Cloud 650000000)) (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7 (hlog (Cloud 650000000)) q15)
       fun h => Tropic.Op.sub q7 q16 q17))) }
     have q19 := Tropic.spot_intro q7 q18 9 (Tropic.Op.sub q7 q4 q14) 13 rfl rfl
     have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q7 q18 1 q14 13 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 q4 13 rfl rfl) (Tropic.Op.subRow q7 q4 q14)
     have q21 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzNeg _ _ _ q20)
     have q23 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q4 q14) (@QN_cast _))
     have q26 := fun (q13 : ¬Tropic.Cmp q7 q11 q14 q4) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 2 q4 13 rfl rfl) q13 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 2))) q22 (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q19 q23) :);
       (Tropic.Lin.finish q7 q18 true q14 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q7 _ 1 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9))
          (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.spot (Nat.pow 13 9))))
          (Tropic.Lin.plus _ _ _ _ _ q21 _ q24) 0 (@Tropic.checked q7 q18 _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q14) (@And.left _ _ (@Q_large _))) :)
     have q27 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 1000000000 rfl
     have q28 := @Iff.mp _ (¬Tropic.Cmp q7 q17 q14 (Tropic.Step.one q7)) (@Iff.refl _) (Q_gap q27)
     have q29 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q28)
     have q30 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q17 q15)
     have q36 := fun (q34 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q15) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q7 q15 true q34)
     have q37 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q18 5 q15 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 4 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q15) q36 q30
     have q39 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzPlus q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 10 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 11 _ 13 rfl rfl) q3 _
       (Tropic.spot_intro q7 q18 3 q3 13 rfl rfl) (@Tropic.Op.subRow q7 q3 _)) _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 12 _ 13 rfl rfl) q15 _ (Tropic.spot_intro q7 q18 5 q15 13 rfl rfl) _ _
       (@Tropic.spot_intro q7 q18 11 _ 13 rfl rfl) (@Tropic.Op.subRow q7 _ q15)))
     have q40 := Tropic.spot_intro q7 q18 10 (Tropic.Op.sub q7 q3 (hlog (Cloud 650000000))) 13 rfl rfl
     have q41 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q3 (hlog (Cloud 650000000)))) (Tropic.Op.leSub q7 q3 (hlog (Cloud 650000000))) (@And.right _ _ l)
     have q42 := Tropic.Lin.plus _ _ _ _ _ q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q40 q41)
     have q44 := Tropic.spot_intro q7 q18 12 (Tropic.Op.sub q7 (hlog (Cloud 650000000)) q15) 13 rfl rfl
     have q45 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q15) (@hlog_Cloud _))
     have q57 := Tropic.spot_intro q7 q18 0 (Tropic.Step.one q7) 13 rfl rfl
     have q58 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
     have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ q57)) _ (@Tropic.Mag.marked q7 q18 _ q17 _ (@Tropic.spot_intro q7 q18 7 _ 13 rfl rfl) (@Tropic.Mag.leftMark q7 _ q17 q15
       (@Tropic.Mag.rootMark q7 _)))
     have q61 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
     have q62 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509999999) q17 (Tropic.Step.one q7)) (@Iff.refl _) (Q_gap q61)
     have q63 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q18 8 q17 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q17) (Tropic.Step.cmp_z _ _ _ _ q62) q30
     have q66 := And.right (And.right (And.right (Slack_growth 0)))
     have q67 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q16 q17)) (Tropic.Op.eqSub q7 q16 q17) q66
     have q68 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q7 q18 13 _ 13 rfl rfl) (Tropic.Step.of_zero _ _ true q67)
     have q72 := fun (q64 : ¬Tropic.Cmp q7 q11 q16 q17) => have q65 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 8 q17 13 rfl rfl) q64 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 8))) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ q16 _ (@Tropic.Lin.radd q7 q18 _ _
       (@Tropic.spot_intro q7 q18 13 _ 13 rfl rfl) q17 _ (Tropic.spot_intro q7 q18 8 q17 13 rfl rfl) q16 _ (Tropic.spot_intro q7 q18 6 q16 13 rfl rfl) (@Tropic.Op.subRow q7 q16 q17))) _ q69 :);
       (Tropic.Lin.finish q7 q18 true q16 true (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q7 q18 6 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 13)) (Tropic.Pack.spot
          (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))))) q70 0
          (@Tropic.checked q7 q18 _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q16) (@And.left _ _ (Slack_growth 0))) :)
     have q73 := @Nat.le_of_ble_eq_true (Nat.succ 0) 650000000 rfl
     have q74 := @Iff.mp _ (¬Tropic.Cmp q7 q15 q16 (Tropic.Step.one q7)) (@Iff.refl _) (Slack_gap q73)
     have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 6 q16 13 rfl rfl) _ _ (Tropic.spot_intro q7 q18 8 q17 13 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q74) q30
     have q76 := Tropic.Mag.plus _ _ _ _ q60 _ (Tropic.Mag.plus _ _ _ _ q63 _ q75)
     have q77 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) 13 rfl rfl
     have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ (Tropic.spot_intro q7 q18 6 q16 13 rfl rfl) q74 q9 _ q76 q77
     have q80 := fun (q1 : ¬Much 2 q3 q4) => have q12 := (fun (q10 : ¬Tropic.Cmp q7 q11 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 2 q4 13 rfl rfl) _ _
       (Tropic.spot_intro q7 q18 3 q3 13 rfl rfl) (Classical.byContradiction q12) q29 q30 :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.marked q7 q18 _ q15 _ (@Tropic.spot_intro q7 q18 4 _ 13 rfl rfl)
       (@Tropic.Mag.rightMark q7 _ q17 q15 (@Tropic.Mag.rootMark q7 _))) :); have q33 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 _ 13 rfl rfl))) _ q32 :); have q50 := (fun
       (q47 : Tropic.Good q7 true true q3) => have q48 := (Tropic.Step.sign_zero q7 q3 (@And.left _ _ l) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) q29 q48 :) :); have q52 := (fun
       (q38 : ¬Tropic.Cmp q7 q11 q3 q15) => have q43 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 5 q15 13 rfl rfl) q38 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 5))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q44 q45) :); (Tropic.Lin.finish q7 q18 true q3 true (Tropic.Pack.spot (Nat.pow 13 3))
       (Tropic.spot_intro q7 q18 3 q3 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q46) 0
       (@Tropic.checked q7 q18 _ 13 rfl rfl) q50 :) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) q29 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 3 q3 13 rfl rfl) _ _
       (Tropic.spot_intro q7 q18 5 q15 13 rfl rfl) (Classical.byContradiction q52) q53 q30 :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q18 _ q11 q14 _ (Tropic.spot_intro q7 q18 1 q14 13 rfl rfl) q4 _
       (Tropic.spot_intro q7 q18 2 q4 13 rfl rfl) (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q28) q30) _ q54 :); have q56 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q37 _ q55) :);
       have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ (Tropic.spot_intro q7 q18 1 q14 13 rfl rfl) q28 q9 _ q56 q58 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q78) :)
     exact Classical.byContradiction q80)
  have r : Room (HFin m) (QN 1000000000) := by
    constructor
    · rwa [hcard_hFin]
    intro k
    rw [hcard_hFin]
    have hk : Q 1000000000 ^ k ≼ₐ[Q 1000000000] 1 := by
      induction k with
      | zero => rw [pow_zero]; (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                let q4 := Tropic.Step.one q3
                                let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                have q7 := fun (q1 : ¬Grow (Q 1000000000) 1 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3
                                  (Q 1000000000) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Q 1000000000)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                exact Classical.byContradiction q7)
      | succ k ih => rw [pow_succ]; (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := Q 1000000000
                                     let q3 := q2 ^ k
                                     let q4 := q3 * q2
                                     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                     let q8 := Tropic.Step.one q7
                                     have q13 := fun (q11 : Tropic.Good q7 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q2) (@And.left _ _ (@Q_large _))
                                       (Tropic.Step.of_zero q7 q2 true q11)
                                     have q14 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q2) (Tropic.fork q7 3 (fun h => q2)
                                       fun h => q3)) }) 3 q2 11 rfl rfl
                                     have q15 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q2) (Tropic.fork q7 3 (fun h => q2)
                                       fun h => q3)) }) 2 (Tropic.Step.cost q7 q2) 11 rfl rfl
                                     have q16 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q7) _ _ q14 _ _ q15 (Tropic.Step.cost_lb q7 q2) q13 (Tropic.Mag.twoMark q7 q2)
                                     have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q2 q2 _ (@Tropic.spot_intro q7 _ 2 _ 11 rfl rfl) (@Tropic.Mag.rootMark q7 q2)) _ q16
                                     have q19 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q2) (Tropic.fork q7 3 (fun h => q2)
                                       fun h => q3)) }) 0 q8 11 rfl rfl
                                     have q20 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q2) (Tropic.fork q7 3 (fun h => q2)
                                       fun h => q3)) }) 1 q4 11 rfl rfl
                                     have q21 := Tropic.checked q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q2) (Tropic.fork q7 3 (fun h => q2)
                                       fun h => q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                                     have q23 := fun (q1 : ¬Grow q2 q4 1) => have q10 := (fun (q5 : Tropic.Good q7 false false q3) => Tropic.Step.cmp_z q7 q2 q4 q8 q1 (Tropic.Step.prod_left q7 q3 q2 q4 rfl q5) :);
                                       have q18 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q2 _ (@Tropic.Mag.ofMul q7 _ q3 _ (@Tropic.spot_intro q7 _ 4 q3 11 rfl rfl) q2 _ q14 q4 _ (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) rfl
                                       (@Tropic.Step.cmp_z q7 q2 q4 q8 q1))) _ (@Tropic.Mag.weak q7 _ q2 q2 q3 _ (@Tropic.spot_intro q7 _ 4 q3 11 rfl rfl) q8 _ (@Tropic.spot_intro q7 _ 0 q8 11 rfl rfl) ih q10
                                       (@Tropic.Mag.rootMark q7 q2)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q20 q1 (Tropic.Step.cmp_link q7 q2 q3 q8 ih q10) _ (Tropic.Mag.plus _ _ _ _ q17 _ q18) q21 :);
                                       (Tropic.Mag.finish _ _ q22 :)
                                     exact Classical.byContradiction q23)
    exact_mod_cast show (QN 1000000000 : ℝˢ)^k ≤ m by rw [QN_cast]; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := Q 1000000000 ^ k
                                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                     let q5 := Cloud 650000001
                                                                     let q6 := Tropic.Step.one q4
                                                                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 1000000000000) q5 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Cloud_growth _)))
                                                                     have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                                                     have q12 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q2)
                                                                                                           fun h => Q 1000000000000)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) fun h =>
                                                                       Tropic.Op.sub q4 q2 (hnatCast m)) (Tropic.fork q4 6 (fun h => hnatCast m) fun h => Tropic.Op.sub q4 q5 (hnatCast m))) }) 5 (Tropic.Op.sub q4 q2 (hnatCast m)) 11 rfl rfl
                                                                     have q13 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q2)
                                                                                                           fun h => Q 1000000000000)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) fun h =>
                                                                       Tropic.Op.sub q4 q2 (hnatCast m)) (Tropic.fork q4 6 (fun h => hnatCast m) fun h => Tropic.Op.sub q4 q5 (hnatCast m))) }) 6 (hnatCast m) 11 rfl rfl
                                                                     have q14 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q2)
                                                                                                           fun h => Q 1000000000000)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) fun h =>
                                                                       Tropic.Op.sub q4 q2 (hnatCast m)) (Tropic.fork q4 6 (fun h => hnatCast m) fun h => Tropic.Op.sub q4 q5 (hnatCast m))) }) 2 q2 11 rfl rfl
                                                                     have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.subRow q4 q2 (hnatCast m))
                                                                     have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 7 _ 11 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl) (Tropic.Op.subRow q4 q5 (hnatCast m))
                                                                     have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                                     have q23 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q2)
                                                                                                           fun h => Q 1000000000000)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) fun h =>
                                                                       Tropic.Op.sub q4 q2 (hnatCast m)) (Tropic.fork q4 6 (fun h => hnatCast m) fun h => Tropic.Op.sub q4 q5 (hnatCast m))) }) 7 (Tropic.Op.sub q4 q5 (hnatCast m)) 11 rfl rfl
                                                                     have q24 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (hnatCast m))) (Tropic.Op.leSub q4 q5 (hnatCast m)) h₁
                                                                     have q31 := fun (q29 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                       (@Cloud_growth _)) (Tropic.Step.of_zero q4 q5 true q29)
                                                                     let q32 := Tropic.Step.two q4
                                                                     have q33 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q2)
                                                                                                           fun h => Q 1000000000000)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) fun h =>
                                                                       Tropic.Op.sub q4 q2 (hnatCast m)) (Tropic.fork q4 6 (fun h => hnatCast m) fun h => Tropic.Op.sub q4 q5 (hnatCast m))) }) 0 q6 11 rfl rfl
                                                                     have q34 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Q 1000000000000) (Q 1000000000))
                                                                     have q37 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q2)
                                                                                                           fun h => Q 1000000000000)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) fun h =>
                                                                       Tropic.Op.sub q4 q2 (hnatCast m)) (Tropic.fork q4 6 (fun h => hnatCast m) fun h => Tropic.Op.sub q4 q5 (hnatCast m))) }) 1 q5 11 rfl rfl
                                                                     have q38 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q2)
                                                                                                        fun h => Q 1000000000000)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) fun h =>
                                                                       Tropic.Op.sub q4 q2 (hnatCast m)) (Tropic.fork q4 6 (fun h => hnatCast m) fun h => Tropic.Op.sub q4 q5 (hnatCast m))) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 11 1)))))) 11 rfl rfl
                                                                     have q40 := @Nat.le_of_ble_eq_true (Nat.succ 1000000000) 1000000000000 rfl
                                                                     have q41 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 1000000000) (Q 1000000000000) q6) (@Iff.refl _) (Q_gap q40)
                                                                     have q42 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q2)
                                                                                                           fun h => Q 1000000000000)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) fun h =>
                                                                       Tropic.Op.sub q4 q2 (hnatCast m)) (Tropic.fork q4 6 (fun h => hnatCast m) fun h => Tropic.Op.sub q4 q5 (hnatCast m))) }) 3 (Q 1000000000000) 11 rfl rfl
                                                                     have q43 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q2)
                                                                                                           fun h => Q 1000000000000)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) fun h =>
                                                                       Tropic.Op.sub q4 q2 (hnatCast m)) (Tropic.fork q4 6 (fun h => hnatCast m) fun h => Tropic.Op.sub q4 q5 (hnatCast m))) }) 4 (Tropic.Step.cost q4
                                                                       (Q 1000000000000)) 11 rfl rfl
                                                                     have q44 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Q 1000000000000) (Q 1000000000))
                                                                     have q45 := Tropic.Mag.weak _ _ _ q32 _ _ q42 _ _ q43 (Tropic.Step.cost_lb q4 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q41) q44
                                                                     have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _ q34)) _ q45
                                                                     have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q33)) _ q46
                                                                     have q48 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q2)
                                                                                                        fun h => Q 1000000000000)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) fun h =>
                                                                       Tropic.Op.sub q4 q2 (hnatCast m)) (Tropic.fork q4 6 (fun h => hnatCast m) fun h => Tropic.Op.sub q4 q5 (hnatCast m))) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 11 3))))))) 11 rfl rfl
                                                                     have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q42 q41 q10 _ q47 q48
                                                                     have q51 := fun (q1 : ¬q2 ≤ hnatCast m) => have q21 := (fun (q19 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q2 (hnatCast m))) => q1 (@Iff.mpr _ _
                                                                       (@Tropic.Op.leSub q4 q2 _) (@Tropic.Step.sign_cover q4 _ q19)) :); have q22 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q12 (Classical.byContradiction q21) :);
                                                                       have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))
                                                                       (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q23 q24) :); have q27 := (fun (q11 : ¬Tropic.Promo q4 true q5 q2) => have q18 := (Tropic.Lin.plus _ _ _ _ _
                                                                       (Tropic.Lin.ofZero _ _ true q5 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (@Tropic.Lin.ofNotPromo q4 _ q5 _ q2 _ q14 q11) :); (Tropic.Lin.finish q4
                                                                       ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q2) fun h => Q 1000000000000))
                                                                            (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Q 1000000000000)) fun h => Tropic.Op.sub q4 q2 (hnatCast m)) (Tropic.fork q4 6 (fun h =>
                                                                       hnatCast m) fun h => Tropic.Op.sub q4 q5 (hnatCast m))) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 6)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 6)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q25) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) (@Iff.mp _ _
                                                                       (@Tropic.Op.ltNot q4 _ q5) (@And.left _ _ (@Cloud_growth _))) :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :);
                                                                       have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q33 hk (Tropic.Step.cmp_link _ q32 _ _ q28 q31) (Tropic.Mag.rightMark _ _ _ _ q34) :);
                                                                       have q36 := (Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.weak q4 _ _ q32 q5 _ (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl) q2 _ q14 q28 q31 (@Tropic.Mag.twoMark q4 _)) :);
                                                                       have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q37 q7 q10 _ q36 q38 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q49) :)
                                                                     exact Classical.byContradiction q51)
  have := d.hfin_ne
  exact ⟨⟨_, _, r⟩, rfl, by simpa⟩

end Assembly
end OAI.NumberTheory.ShaFiniteness
