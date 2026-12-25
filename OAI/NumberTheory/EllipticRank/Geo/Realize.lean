-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Env
public import OAI.NumberTheory.EllipticRank.Geo.Clock
public import OAI.NumberTheory.EllipticRank.Geo.Stage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq

/-- Coupling a stage to the governing clock. -/
structure Live (p : (fixed Stage)) : Prop where
  size : (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).n) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
             (set_option backward.isDefEq.respectTransparency false in
              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.n) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
              exact Transfer.doneClose _ _ q8))) = N0
  turn : (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => 2 * (delta% ρ.2).half) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
             (set_option backward.isDefEq.respectTransparency false in
              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
              exact Transfer.doneClose _ _ q8))) = phase

private theorem is_dyadic : ∃ i : ℕˢ, N0 = 2^i := by
  unfold N0 n
  (suffices q0 : ∀ (capture : ℕ), ∃ (i : ℕ), HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) capture ^ OfNat.ofNat (nat_lit 128) = HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) i from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 128 ((2 ^ bit : (Obj.El (fixed ℕ))) :)
      have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 bit q2) => have q14 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 bit) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q5.stage)
        (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ _ q2 q3 q5)) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ bit : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q2 (q5.run i) : (ShelfModel.Sample → ℕ)) :)
        (@Transfer.Prog.models_empty q5.stage) q9 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q10) q12 :) :); have q15 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i =>
        ℕ) (fun (i : Obj.El (fixed ℕ)) => @Eq (Obj.El (fixed ℕ)) ((2 ^ bit) ^ 128) (2 ^ i) :) (fun (i : ShelfModel.Sample) (i_1 : ℕ) => HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q2 i) ^ OfNat.ofNat (nat_lit 128) = HPow.hPow (α := ℕ)
        (Nat.cast (nat_lit 2)) i_1 :) (@Transfer.tr_std q1 Type ℕ) q14 :); have q17 := (Transfer.finish _ _ q15 (fun (q16 : ShelfModel.Sample) => q0 (q2 q16)) :); (Transfer.doneBase q1 _ q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
      exact Transfer.doneClose _ _ q20); intro capture)
  exact ⟨_,(pow_mul ..).symm⟩

private theorem phase_even : ∃ m : ℕˢ, 1 ≤ (m : ℝˢ) ∧ 2*m = phase := by
  have h : 1 ≤ (bit : ℝˢ) * (idx : ℝˢ)^3 := by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 : (Hy ℝ) := hnatCast idx
                                                let q3 := q2 ^ 3
                                                let q4 := hnatCast bit * q3
                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1048574)
                                                have q8 := Tropic.Op.flipMul q6 (hnatCast bit) 1048576 (hnatCast bit * 1048576) rfl
                                                have q9 := Tropic.Op.scaleMul _ _ _ _ _ _ q8 (Tropic.Op.castRow q6 1048576)
                                                let q10 := hlog (Q 510000000)
                                                let q11 := Tropic.Step.one q6
                                                let q12 := chainLog 510000000
                                                let q13 : (Tropic.Basis q6) := { base := 2097163, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => hnatCast bit * 1048576) (Tropic.fork q6 1 (fun h => hnatCast bit)
                                                                                   fun h => Tropic.Op.sub q6 (hnatCast bit * 1048576) (hnatCast (Qbits 510000000)))) (Tropic.fork q6 3 (fun h => hnatCast (Qbits 510000000)) (Tropic.fork q6 4
                                                                                   (fun h => Tropic.Op.sub q6 q10 (hnatCast (Qbits 510000000))) fun h => q10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q11 q4)
                                                  (Tropic.fork q6 7 (fun h => q4) fun h => q11)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q12) fun h => q2) (Tropic.fork q6 11 (fun h => q3) fun h => Tropic.Op.sub q6 q10 q12))) }
                                                have q14 := Tropic.spot_intro q6 q13 0 (hnatCast bit * 1048576) 2097163 rfl rfl
                                                have q15 := Tropic.spot_intro q6 q13 1 (hnatCast bit) 2097163 rfl rfl
                                                have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ q9)
                                                have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 2 _ 2097163 rfl rfl) _ _
                                                  (@Tropic.spot_intro q6 q13 3 _ 2097163 rfl rfl) _ _ q14 (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 4 _ 2097163 rfl rfl) _ _
                                                  (@Tropic.spot_intro q6 q13 3 _ 2097163 rfl rfl) q10 _ (@Tropic.spot_intro q6 q13 5 q10 2097163 rfl rfl) (@Tropic.Op.subRow q6 q10 _))
                                                have q18 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                                let q20 := Tropic.Step.two q6
                                                have q23 := fun (q21 : Tropic.Good q6 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q21)
                                                have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q13 8 q11 2097163 rfl rfl)
                                                let q25 := chainLog 0
                                                have q26 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q24) 3
                                                let q28 := Tropic.Step.zero q6
                                                have q32 := fun (q27 : Tropic.Good q6 false false q2) => have q29 := (Tropic.Step.of_zero q6 q3 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q2 q3 2 rfl) q27) :); have q30 := (Iff.mp
                                                  (Tropic.Step.pow_odd q6 q2 q3 1 rfl true) q29 :); (@Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q28 q2) (@And.left _ _ idx_growth) q30 :)
                                                have q33 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q13 10 q2 2097163 rfl rfl) _ _ (Tropic.spot_intro q6 q13 11 q3 2097163 rfl rfl) _ rfl q32
                                                have q34 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q33)
                                                have q37 := fun (q35 : Tropic.Good q6 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 q28 q10) (@And.left _ _ (@logQ_large _))
                                                  (Tropic.Step.of_zero q6 q10 true q35)
                                                have q40 := fun (q38 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q28 q2) (@And.left _ _ idx_growth) (@Iff.mp _ _
                                                  (Tropic.Step.pow_odd q6 q2 q3 1 rfl true) (@Tropic.Step.of_zero q6 q3 _ q38))
                                                have q45 := Tropic.Mag.strong _ _ q25 _ _ _ (Tropic.spot_intro q6 q13 8 q11 2097163 rfl rfl) _ _ (Tropic.spot_intro q6 q13 10 q2 2097163 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                  (@And.right _ _ idx_growth))) q23
                                                have q47 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 12 _ 2097163 rfl rfl) q12 _
                                                  (Tropic.spot_intro q6 q13 9 q12 2097163 rfl rfl) q10 _ (Tropic.spot_intro q6 q13 5 q10 2097163 rfl rfl) (@Tropic.Op.subRow q6 q10 q12)))
                                                have q49 := Tropic.spot_intro q6 q13 12 (Tropic.Op.sub q6 q10 q12) 2097163 rfl rfl
                                                have q50 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q10 q12)) (Tropic.Op.eqSub q6 q10 q12) (chainLog_def 510000000)
                                                have q52 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
                                                have q53 := @Iff.mp _ (¬Tropic.Cmp q6 q25 q12 q11) (@Iff.refl _) (chainLog_gap q52)
                                                have q55 := fun (q46 : ¬Tropic.Cmp q6 q20 q12 q10) => have q48 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q13 5 q10 2097163 rfl rfl) q46 :);
                                                  have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 5))) q48 (Tropic.Pack.spot (Nat.pow 2097163 12)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q49 q50) :);
                                                  (Tropic.Lin.finish q6 q13 false q12 true (Tropic.Pack.spot (Nat.pow 2097163 9)) (Tropic.spot_intro q6 q13 9 q12 2097163 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097163 12)) (Tropic.Pack.spot (Nat.pow 2097163 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 5))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 5))) (Tropic.Pack.spot (Nat.pow 2097163 12)))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q51) 0 (@Tropic.checked q6 q13 _ 2097163 rfl rfl)
                                                     (Tropic.Step.cmp_z _ _ _ _ q53) :)
                                                have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 9 q12 2097163 rfl rfl) _ _ (Tropic.spot_intro q6 q13 5 q10 2097163 rfl rfl) (Classical.byContradiction q55)
                                                  (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q6 q25)
                                                have q57 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q45 3) _ q56
                                                have q60 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 6 _ 2097163 rfl rfl) q4 _
                                                  (Tropic.spot_intro q6 q13 7 q4 2097163 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 8 q11 2097163 rfl rfl) (@Tropic.Op.subRow q6 q11 q4)))
                                                have q70 := fun (q68 : ¬Tropic.Good q6 true false q3) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q28 q2) (@And.left _ _ idx_growth) (@Iff.mp _ _
                                                  (Tropic.Step.pow_odd q6 q2 q3 1 rfl true) (@Tropic.Step.sign_cover q6 q3 q68))
                                                have q71 := Tropic.Step.prod_sign q6 (hnatCast bit) q3 q4 rfl false false (trop_hnatCast bit) (Classical.byContradiction q70)
                                                have q78 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097163 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 8)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097163 8)) 3) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 2097163 10)) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097163 1))
                                                  (Tropic.Pack.spot (Nat.pow 2097163 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 2097163 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 8)))) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097163 5)) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 2097163 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097163 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 5))))
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097163 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 7)))))))) 2097163 rfl rfl
                                                have q82 := Tropic.spot_intro q6 q13 2 (Tropic.Op.sub q6 (hnatCast bit * 1048576) (hnatCast (Qbits 510000000))) 2097163 rfl rfl
                                                have q83 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) bit_trigger)
                                                have q84 := Tropic.spot_intro q6 q13 4 (Tropic.Op.sub q6 q10 (hnatCast (Qbits 510000000))) 2097163 rfl rfl
                                                have q85 := Tropic.Op.leSub q6 q10 (hnatCast (Qbits 510000000))
                                                have q86 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q10 (hnatCast (Qbits 510000000)))) q85 (@And.left _ _ (@Qbits_cmp _))
                                                have q87 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 2097163 2)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q82 q83) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 4)))
                                                  (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q84 q86)
                                                have q90 := fun (q1 : ¬1 ≤ q4) => have q64 := (fun (q62 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q11 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q11 q4)
                                                  (@Tropic.Step.sign_cover q6 _ q62)) :); have q65 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q6 q13 6 _ 2097163 rfl rfl) (Classical.byContradiction q64) :); have q80 := (fun
                                                  (q19 : Tropic.Cmp q6 q20 q10 (hnatCast bit)) => have q41 := (Tropic.Step.prod_nz q6 (hnatCast bit) q3 q4 rfl (Tropic.Step.cmp_link _ _ _ _ q19 q37) q40 :);
                                                  have q42 := (Tropic.Mag.ofMul _ _ _ _ q15 _ _ (Tropic.spot_intro q6 q13 11 q3 2097163 rfl rfl) _ _ (Tropic.spot_intro q6 q13 7 q4 2097163 rfl rfl) rfl q41 :);
                                                  have q43 := (Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q42) :); have q44 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q34 _ q43) :);
                                                  have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 5 q10 2097163 rfl rfl) _ _ q15 q19 q37 (Tropic.Mag.twoMark q6 q25) :); have q73 := (fun
                                                  (q67 : Tropic.Good q6 true true q4) => Tropic.Step.prod_nz q6 (hnatCast bit) q3 q4 rfl (Tropic.Step.cmp_link _ _ _ _ q19 q37) q40 (Tropic.Step.sign_zero _ _ q71 q67) :); have q75 := (fun
                                                  (q59 : ¬Tropic.Cmp q6 q20 q4 q11) => have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 8 q11 2097163 rfl rfl) q59 :); have q66 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 8))) q61 (Tropic.Pack.spot (Nat.pow 2097163 6)) q65 :); (Tropic.Lin.finish q6 q13 true q4 true (Tropic.Pack.spot (Nat.pow 2097163 7))
                                                  (Tropic.spot_intro q6 q13 7 q4 2097163 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097163 6)) (Tropic.Pack.spot
                                                  (Nat.pow 2097163 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 8))) (Tropic.Pack.spot
                                                  (Nat.pow 2097163 6)))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q66) 0 (@Tropic.checked q6 q13 _ 2097163 rfl rfl) q73 :) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _
                                                  (Tropic.spot_intro q6 q13 7 q4 2097163 rfl rfl) _ _ (Tropic.spot_intro q6 q13 8 q11 2097163 rfl rfl) (Classical.byContradiction q75) q41 (Tropic.Mag.twoMark q6 q25) :);
                                                  have q77 := (Tropic.Mag.plus _ _ _ _ q57 _ (Tropic.Mag.plus _ _ _ _ q58 _ q76) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 8 q11 2097163 rfl rfl) _ _
                                                  (Tropic.spot_intro q6 q13 9 q12 2097163 rfl rfl) q53 q23 _ (Tropic.Mag.plus _ _ _ _ q44 _ q77) q78 :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.times _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q80) 1048576 :); have q88 := (Tropic.Lin.plus _ _ _ _ _
                                                  (Tropic.Lin.plus _ _ _ _ _ q18 _ q81) _ q87 :); (Tropic.Lin.finish q6 q13 true q10 true (Tropic.Pack.spot (Nat.pow 2097163 5)) (@Tropic.spot_intro _ _ 5 _ 2097163 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097163 0)) 1)
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097163 1)) 1048576)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097163 2)) (Tropic.Pack.spot (Nat.pow 2097163 3))) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 2097163 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097163 4)) (Tropic.Pack.spot
                                                                                                     (Nat.pow 2097163 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097163 5)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 2097163 1))) 1048576)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097163 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 2097163 4))))) q88 0 (@Tropic.checked q6 q13 _ 2097163 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q28 q10) (@And.left _ _
                                                  (@logQ_large _))) :)
                                                exact Classical.byContradiction q90)
  unfold phase
  (suffices q0 : ∀ (capture : ℕ), ∀ (x3 : ℕ), (@LE.le ℝ _ 1 (Nat.cast capture * Nat.cast x3 ^ 3)) → @Exists ℕ (fun (m : ℕ) => @And (@LE.le ℝ _ 1 (Nat.cast m)) (Nat.cast (nat_lit 2) * m = Nat.cast (nat_lit 2) ^ (capture * x3 ^ OfNat.ofNat
     (nat_lit 3)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 : (Hy ℝ) := hnatCast idx ^ 3
      have q8 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast bit) q7
      have q12 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 3 (hnatCast idx)
      have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q32 := idx ^ 3
      have q35 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 3 idx
      have q52 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q50 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 bit q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ bit _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast bit) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast bit) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q48 := (fun
        (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 idx q4) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast idx) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast idx) _ (fun i => Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) q14 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ ((fun i => Nat.cast (q4 i) ^ 3 : (ShelfModel.Sample → ℝ)) :) q11 (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q15) :); have q17 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (hnatCast bit * q7) _ ((fun i => Nat.cast (q2 i) * Nat.cast (q4 i) ^ 3 : (ShelfModel.Sample → ℝ)) :) q6 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q16) :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q17 :); have q47 := (fun (q19 : Reidx q1) (q20 : (∀ (i : ShelfModel.Sample), @LE.le ℝ _ 1 (Nat.cast (q2 (q19.run i)) * Nat.cast (q4 (q19.run i)) ^ 3) :)) => have q42 := (fun (q21 : Obj.El (fixed ℕ))
        (q22 : Reidx q19.stage) (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q22.stage)
        (@Transfer.tr_std q22.stage ℝ 1) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ q23 (@Transfer.Prog.models_empty q22.stage) q24 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q21) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q21) _ (fun i => Nat.cast (q23 i)) q25 q27 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q21) _ (@Transfer.Prog.models_push _ _ _ _ _ q21 _ q23 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std _ ℕ _)) q24) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q22.stage)
        (@Transfer.tr_std q22.stage ℕ (Nat.cast 2)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ bit _ (fun i => q2 (q19.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
        (Rep.reidx q3 q19) q22) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ (fun i => q4 (q19.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q5 q19) q22) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q4 (q19.run (q22.run i)) ^ 3 :) q34 (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q36) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat bit q32) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bit * q32) _ (fun i => q2 (q19.run (q22.run i)) * q4 (q19.run (q22.run i)) ^ 3 :) q33 q38 :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (bit * q32)) _ q39 :); (Transfer.tr_and _ _ _ _ q29 (Transfer.tr_eq _ _ _ _ _ _ q31 q40) :) :); have q43 := (Transfer.tr_ex _ _ (fun (m : Obj.El
        (fixed ℕ)) => @And (@LE.le (Hy ℝ) _ 1 (hnatCast m)) (2 * m = 2 ^ (bit * q32)) :) (fun (i : ShelfModel.Sample) => fun (m : ℕ) => @And (@LE.le ℝ _ 1 (Nat.cast m)) (Nat.cast 2 * m = Nat.cast 2 ^ (q2 (q19.run i) * q4
        (q19.run i) ^ 3)) :) (@Transfer.tr_std q19.stage Type ℕ) q42 :); have q45 := (fun (q44 : ShelfModel.Sample) => q0 _ _ (q20 q44) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q43 q45) :) :);
        (Transfer.dischargeProof _ _ _ h _ q18 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :)
      exact Transfer.doneClose _ _ q52); clear h; intro capture capture h)
  norm_cast at h
  rw [← Nat.sub_add_cancel h, pow_succ']
  exact ⟨_, by exact_mod_cast one_le_pow₀ (show (1:ℕ) ≤ 2 by decide),rfl⟩

theorem realize {L : ℝˢ} (h : Large L) :
    ∃ p : (fixed Stage), Live p ∧ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).L) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℝ) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.L) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                       exact Transfer.doneClose _ _ q8))) = L ∧ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Housing.Env) (fun ρ => Stage.e (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed Housing.Env) (by
                                                                                    (set_option backward.isDefEq.respectTransparency false in
                                                                                     have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _
                                                                                       (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ =>
                                                                                       Stage.e ρ.2) _ (fixed Housing.Env) _ q4 (@Transfer.tr_std q1 Type Housing.Env) :); (Transfer.doneBase q1 _ q5 :) :);
                                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                                                                     exact Transfer.doneClose _ _ q8))) = env L := by
  suffices h' : ∃ p : (fixed Stage), (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).n) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.n) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                          exact Transfer.doneClose _ _ q8))) = N0 ∧ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => 2 * (delta% ρ.2).half) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
                                                                                        (set_option backward.isDefEq.respectTransparency false in
                                                                                         have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) =>
                                                                                           have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                           have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                                                                                           (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                                                                         exact Transfer.doneClose _ _ q8))) = phase ∧
      (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).L) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℝ) (by
          (set_option backward.isDefEq.respectTransparency false in
           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.L) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
           exact Transfer.doneClose _ _ q8))) = L ∧ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Housing.Env) (fun ρ => Stage.e (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed Housing.Env) (by
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                           (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => Stage.e ρ.2) _ (fixed Housing.Env) _ q4
                                                           (@Transfer.tr_std q1 Type Housing.Env) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                                         exact Transfer.doneClose _ _ q8))) = env L by
    obtain ⟨p,hn,v,hl⟩ := h'
    exact ⟨p,⟨hn,v⟩,hl⟩
  obtain ⟨m,hm,he⟩ := phase_even
  rcases h with ⟨hp,hg,hc⟩
  have lo : 2^40 ≤ (N0 : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q3 : (Hy ℝ) := 2 ^ 40
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    let q6 : (Hy ℝ) := hnatCast n
                                    let q7 := q6 ^ 128
                                    let q8 := Tropic.Step.one q5
                                    let q9 := Q 510000000
                                    let q10 : (Tropic.Basis q5) := { base := 3440645, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (hnatCast N0)) fun h => hnatCast N0) (Tropic.fork q5 2 (fun h =>
                                                                       q3) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 (hnatCast N0) q7) fun h => q7))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => 2) (Tropic.fork q5 6 (fun h => q8)
                                      fun h => q9)) (Tropic.fork q5 8 (fun h => q6) (Tropic.fork q5 9 (fun h => q6 ^ 1048576) fun h => Tropic.Op.sub q5 (q6 ^ 1048576) q9))) }
                                    have q11 := Tropic.spot_intro q5 q10 0 (Tropic.Op.sub q5 q3 (hnatCast N0)) 3440645 rfl rfl
                                    have q12 := Tropic.spot_intro q5 q10 1 (hnatCast N0) 3440645 rfl rfl
                                    have q13 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ (Tropic.spot_intro q5 q10 2 q3 3440645 rfl rfl) (Tropic.Op.subRow q5 q3 (hnatCast N0))
                                    have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 3 _ 3440645 rfl rfl) q7 _ (@Tropic.spot_intro q5 q10 4 q7 3440645 rfl rfl) _ _ q12 (@Tropic.Op.subRow q5 _ q7))
                                    have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                    let q17 := Tropic.Step.two q5
                                    have q20 := fun (q18 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q18)
                                    have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q10 6 q8 3440645 rfl rfl)
                                    have q22 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q21)
                                    have q25 := fun (q23 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q23)
                                    have q26 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q10 5 2 3440645 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 q3 3440645 rfl rfl) _ rfl q25
                                    have q27 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q26) 8192
                                    let q29 := Tropic.Step.zero q5
                                    have q31 := fun (q28 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q29 q6) (@And.left _ _ n_trigger) (Tropic.Step.of_zero q5 q6 true q28)
                                    have q32 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q10 8 q6 3440645 rfl rfl) _ _ (Tropic.spot_intro q5 q10 4 q7 3440645 rfl rfl) _ rfl q31
                                    have q33 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q32)
                                    have q34 := Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.times _ _ _ _ q33 8192)
                                    have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q22 327679) _ q34
                                    have q36 := Tropic.spot_intro q5 q10 9 (q6 ^ 1048576 :) 3440645 rfl rfl
                                    have q38 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 10 _ 3440645 rfl rfl) q9 _
                                      (Tropic.spot_intro q5 q10 7 q9 3440645 rfl rfl) _ _ q36 (@Tropic.Op.subRow q5 _ q9)))
                                    have q39 := Tropic.spot_intro q5 q10 10 (Tropic.Op.sub q5 (q6 ^ 1048576) q9 :) 3440645 rfl rfl
                                    have q40 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q9) (@And.right _ _ n_trigger))
                                    have q43 := fun (q37 : (¬Tropic.Cmp q5 q17 q9 (q6 ^ 1048576) :)) => have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3440645 9)))
                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q36 q37) (Tropic.Pack.spot (Nat.pow 3440645 10)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q39 q40) :);
                                      (Tropic.Lin.finish q5 q10 true q9 true (Tropic.Pack.spot (Nat.pow 3440645 7)) (Tropic.spot_intro q5 q10 7 q9 3440645 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 3440645 10)) (Tropic.Pack.spot (Nat.pow 3440645 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3440645 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 3440645 9))) (Tropic.Pack.spot (Nat.pow 3440645 10)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q41) 0 (@Tropic.checked q5 q10 _ 3440645 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q29 q9)
                                      (@And.left _ _ (@Q_large _))) :)
                                    have q46 := fun (q44 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q29 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q9 true q44)
                                    have q47 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 7 q9 3440645 rfl rfl) _ _ q36 (Classical.byContradiction q43) q46 (Tropic.Mag.rootMark q5 q17)
                                    have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q10 q17 _ (@Tropic.Mag.ofPow q5 q10 q6 _ (Tropic.spot_intro q5 q10 8 q6 3440645 rfl rfl) _ _
                                      (@Tropic.spot_intro q5 q10 9 _ 3440645 rfl rfl) 1048576 rfl q31)) _ q47
                                    have q52 := fun (q49 : Tropic.Good q5 false false q7) => have q50 := (Tropic.Step.of_zero q5 q6 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q6 q7 127 rfl) q49) :);
                                      (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q29 q6) (@And.left _ _ n_trigger) q50 :)
                                    have q58 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2)
                                    have q60 := fun (q54 : ¬Tropic.Cmp q5 q17 2 q8) => have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q10 6 q8 3440645 rfl rfl) q54 :); have q56 := (Tropic.Lin.times _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3440645 6))) q55 2 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q10 _ _ _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.rscale q5 q10 _ _
                                      (Tropic.spot_intro q5 q10 5 2 3440645 rfl rfl) q8 _ (Tropic.spot_intro q5 q10 6 q8 3440645 rfl rfl) 1 2 (Tropic.Op.castRow q5 2)))) _ q56 :);
                                      (Tropic.Lin.finish q5 q10 true 2 true (Tropic.Pack.spot (Nat.pow 3440645 5)) (Tropic.spot_intro q5 q10 5 2 3440645 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.spot (Nat.pow 3440645 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 3440645 6)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 3440645 6))) 2)) q57 0 (@Tropic.checked q5 q10 _ 3440645 rfl rfl) q58 :)
                                    have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 5 2 3440645 rfl rfl) _ _ (Tropic.spot_intro q5 q10 6 q8 3440645 rfl rfl) (Classical.byContradiction q60) q25 (Tropic.Mag.rootMark q5 q17)
                                    have q64 := @Iff.mp _ (¬Tropic.Cmp q5 q17 q9 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                    have q65 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3440645 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3440645 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3440645 6))) 327679) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 3440645 5)) 40)
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3440645 2)))) 8192) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 3440645 8)) 128) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 3440645 4))))) 8192))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 3440645 8)) 1048576) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 3440645 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3440645 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3440645 7))))) (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3440645 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3440645 4)))) 8192) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3440645 6))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3440645 5)))) 327680))))) 3440645 rfl rfl
                                    have q67 := fun (q16 : Tropic.Cmp q5 q17 q7 q3) => have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 4 q7 3440645 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 q3 3440645 rfl rfl) q16 q52
                                      (Tropic.Mag.rootMark q5 q17) :); have q62 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q53 8192) _ (Tropic.Mag.times _ _ _ _ q61 327680) :); have q63 := (Tropic.Mag.plus _ _ _ _ q35 _
                                      (Tropic.Mag.plus _ _ _ _ q48 _ q62) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 6 q8 3440645 rfl rfl) _ _
                                      (Tropic.spot_intro q5 q10 7 q9 3440645 rfl rfl) q64 q20 _ q63 q65 :); (Tropic.Mag.finish _ _ q66 :)
                                    have q68 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q10 2 q3 3440645 rfl rfl) q67
                                    have q69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3440645 2))) q68
                                    have q74 := Tropic.spot_intro q5 q10 3 (Tropic.Op.sub q5 (hnatCast N0) q7) 3440645 rfl rfl
                                    have q75 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q7) N0_trigger)
                                    have q80 := fun (q77 : Tropic.Good q5 true true q7) => have q78 := (Tropic.Step.of_zero q5 q6 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q6 q7 127 rfl) (@Tropic.Step.sign_zero q5 q7
                                      (@Tropic.Step.pow_even q5 q6 q7 64 rfl) q77)) :); (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q29 q6) (@And.left _ _ n_trigger) q78 :)
                                    have q82 := fun (q1 : ¬q3 ≤ hnatCast N0) => have q72 := (fun (q70 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q3 (hnatCast N0))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q3 _)
                                      (@Tropic.Step.sign_cover q5 _ q70)) :); have q73 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q11 (Classical.byContradiction q72) :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                      (Nat.pow 3440645 0)) q73 (Tropic.Pack.spot (Nat.pow 3440645 3)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q74 q75) :);
                                      (Tropic.Lin.finish q5 q10 true q7 true (Tropic.Pack.spot (Nat.pow 3440645 4)) (@Tropic.spot_intro _ _ 4 _ 3440645 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3440645 0)) (Tropic.Pack.spot (Nat.pow 3440645 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3440645 2))))) (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3440645 3)) (Tropic.Pack.spot (Nat.pow 3440645 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3440645 1)))))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 3440645 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3440645 0)) (Tropic.Pack.spot (Nat.pow 3440645 3)))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q76) 0
                                         (@Tropic.checked q5 q10 _ 3440645 rfl rfl) q80 :)
                                    exact Classical.byContradiction q82)
  have gap : ((N0 : ℝˢ)^500)^10000 ≤ L := by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 : (Hy ℝ) := hnatCast N0
                                              let q3 := q2 ^ 500
                                              let q4 := q3 ^ 10000
                                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                              let q8 := Tropic.Step.one q7
                                              have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                              let q11 := Ej 4
                                              let q12 : (Hy ℝ) := hnatCast n
                                              let q13 := q12 ^ 1048576
                                              have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q15 := Tropic.Op.sub q7 (2 ^ 40) q2
                                              let q16 : (Tropic.Basis q7) := { base := 167683029519, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => L) (Tropic.fork q7 2 (fun h => q2)
                                                                                 (Tropic.fork q7 3 (fun h => q3) fun h => q4))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q11) fun h => q11) (Tropic.fork q7 7 (fun h =>
                                                                                 q12) (Tropic.fork q7 8 (fun h => q12 ^ 128) fun h => q13)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q15) fun h =>
                                                Tropic.Op.sub q7 q4 L) (Tropic.fork q7 12 (fun h => 2 ^ 40) (Tropic.fork q7 13 (fun h => 2) fun h => Tropic.Op.sub q7 q2 (q12 ^ 128)))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h =>
                                                Tropic.Op.sub q7 (Ej 0) q11) fun h => Ej 0) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 (Ej 0) (Q 510000000)) (Tropic.fork q7 18 (fun h => Q 510000000) fun h => Tropic.Op.sub q7 q13
                                                (Q 510000000))))) }
                                              have q17 := Tropic.spot_intro q7 q16 0 q8 167683029519 rfl rfl
                                              have q18 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.ofOne _ _ _ q17)
                                              have q19 := Tropic.spot_intro q7 q16 2 q2 167683029519 rfl rfl
                                              have q20 := Tropic.spot_intro q7 q16 3 q3 167683029519 rfl rfl
                                              let q23 := Tropic.Step.two q7
                                              have q24 := Tropic.spot_intro q7 q16 1 L 167683029519 rfl rfl
                                              have q25 := Tropic.Lin.ofZero _ _ true L _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 11 _ 167683029519 rfl rfl) L _ q24 q4 _
                                                (@Tropic.spot_intro q7 q16 4 q4 167683029519 rfl rfl) (@Tropic.Op.subRow q7 q4 L)))
                                              have q26 := Tropic.spot_intro q7 q16 4 q4 167683029519 rfl rfl
                                              have q34 := @Iff.mp _ (¬Tropic.Cmp q7 q11 L q8) (Iff.refl (¬Grow q11 L 1)) hg
                                              have q44 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q16 5 _ 167683029519 rfl rfl) (Tropic.Mag.rootMark q7 q11)
                                              have q45 := Tropic.spot_intro q7 q16 6 q11 167683029519 rfl rfl
                                              have q46 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 4 rfl)
                                              have q47 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) q11 q8) (@Iff.refl _) q46
                                              have q48 := Tropic.Mag.weak _ _ _ q23 _ _ q45 _ _ (@Tropic.spot_intro q7 q16 5 _ 167683029519 rfl rfl) (Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q7 q11)
                                              have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q48 78125) _ (@Tropic.Mag.times q7 q16 q11 _ (@Tropic.Mag.strong q7 q16 q11 q11 q8 _ q17 L _ q24 q34 q10) 127)
                                              have q50 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q44 78125) _ q49
                                              have q51 := Tropic.spot_intro q7 q16 7 q12 167683029519 rfl rfl
                                              have q52 := Tropic.spot_intro q7 q16 8 (q12 ^ 128 :) 167683029519 rfl rfl
                                              have q55 := fun (q53 : Tropic.Good q7 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (@And.left _ _ n_trigger)
                                                (Tropic.Step.of_zero q7 q12 true q53)
                                              have q56 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.ofPow _ _ _ _ q51 _ _ q52 _ rfl q55)
                                              have q57 := Tropic.Mag.ofUnit _ _ q11 _ (@Tropic.Mag.negUnit q7 q16 _ (@Tropic.Mag.ofPow q7 q16 q12 _ q51 q13 _ (@Tropic.spot_intro q7 q16 9 q13 167683029519 rfl rfl) 1048576 rfl q55))
                                              have q60 := Tropic.spot_intro q7 q16 10 q15 167683029519 rfl rfl
                                              have q62 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q15 _ q60 q2 _ q19 _ _ (@Tropic.spot_intro q7 q16 12 _ 167683029519 rfl rfl)
                                                (@Tropic.Op.subRow q7 _ q2)))
                                              have q63 := Tropic.spot_intro q7 q16 12 ((2 ^ 40 : (Hy ℝ)) :) 167683029519 rfl rfl
                                              have q65 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q17)
                                              have q66 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q65) 199999999
                                              have q68 := Tropic.spot_intro q7 q16 13 2 167683029519 rfl rfl
                                              have q71 := fun (q69 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q69)
                                              have q72 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.ofPow _ _ _ _ q68 _ _ q63 _ rfl q71)
                                              have q78 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2)
                                              have q80 := fun (q75 : ¬Tropic.Cmp q7 q23 2 q8) => have q76 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 0)))
                                                (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q75) 2 :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q16 _ _ _ (@Tropic.Lin.rzNeg q7 q16 _
                                                (@Tropic.Lin.rscale q7 q16 _ _ q68 q8 _ q17 1 2 (Tropic.Op.castRow q7 2)))) _ q76 :);
                                                (Tropic.Lin.finish q7 q16 true 2 true (Tropic.Pack.spot (Nat.pow 167683029519 13)) q68 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                   (Nat.pow 167683029519 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 167683029519 0)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 167683029519 0))) 2)) q77 0 (@Tropic.checked q7 q16 _ 167683029519 rfl rfl) q78 :)
                                              have q81 := Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ q17 (Classical.byContradiction q80) q71 (Tropic.Mag.twoMark q7 q11)
                                              have q95 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q7 q16 _ (@Tropic.Lin.radd q7 q16 q15 _ q60 q2 _ q19 _ _ q63 (@Tropic.Op.subRow q7 _ q2)) _ (@Tropic.Lin.radd q7 q16 _ _
                                                (@Tropic.spot_intro q7 q16 14 _ 167683029519 rfl rfl) _ _ q52 q2 _ q19 (@Tropic.Op.subRow q7 q2 _)))
                                              have q96 := Tropic.Step.pow_even q7 2 ((2 ^ 40 : (Hy ℝ)) :) 20 rfl
                                              have q97 := Tropic.Lin.plus _ _ _ _ _ q95 (Tropic.Pack.spot (Nat.pow 167683029519 12)) (Tropic.Lin.ofGood _ _ true q15 false _ _ q63 q96)
                                              have q98 := Tropic.spot_intro q7 q16 14 (Tropic.Op.sub q7 q2 (q12 ^ 128) :) 167683029519 rfl rfl
                                              have q99 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 _) N0_trigger)
                                              have q109 := Tropic.spot_intro q7 q16 9 q13 167683029519 rfl rfl
                                              have q111 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 17 _ 167683029519 rfl rfl) _ _
                                                (@Tropic.spot_intro q7 q16 18 _ 167683029519 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 16 _ 167683029519 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 q16 _ _
                                                (@Tropic.spot_intro q7 q16 19 _ 167683029519 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 18 _ 167683029519 rfl rfl) q13 _ q109 (@Tropic.Op.subRow q7 q13 _))
                                              have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 15 _ 167683029519 rfl rfl) q11 _ q45 _ _ (@Tropic.spot_intro q7 q16 16 _ 167683029519 rfl rfl)
                                                (@Tropic.Op.subRow q7 _ q11)) _ q111
                                              have q114 := Tropic.spot_intro q7 q16 15 (Tropic.Op.sub q7 (Ej 0) q11) 167683029519 rfl rfl
                                              have q115 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Ej 0) q11)) (Tropic.Op.leSub q7 (Ej 0) q11) (@And.left _ _ (@Ej_trigger _))
                                              have q116 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (Ej 0) (Q 510000000))) (Tropic.Op.eqSub q7 (Ej 0) (Q 510000000)) (And.left (And.right (Ej_trigger 0)))
                                              have q117 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q7 q16 17 _ 167683029519 rfl rfl) (Tropic.Step.of_zero _ _ false q116)
                                              have q118 := Tropic.spot_intro q7 q16 19 (Tropic.Op.sub q7 q13 (Q 510000000)) 167683029519 rfl rfl
                                              have q119 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q13 _) (@And.right _ _ n_trigger))
                                              have q120 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 167683029519 17)) q117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 19)))
                                                (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q118 q119)
                                              have q121 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 15))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q114 q115) _ q120
                                              have q125 := fun (q122 : Tropic.Good q7 true true q13) => have q123 := (Tropic.Step.of_zero q7 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q12 q13 1048575 rfl)
                                                (@Tropic.Step.sign_zero q7 q13 (@Tropic.Step.pow_even q7 q12 q13 524288 rfl) q122)) :);
                                                (@Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (@And.left _ _ n_trigger) q123 :)
                                              have q127 := fun (q110 : ¬Tropic.Promo q7 true q13 q11) => have q113 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q112) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 167683029519 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q45 q110) :);
                                                (Tropic.Lin.finish q7 q16 true q13 true (Tropic.Pack.spot (Nat.pow 167683029519 9)) q109 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 167683029519 15)) (Tropic.Pack.spot (Nat.pow 167683029519 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 16)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 167683029519 17)) (Tropic.Pack.spot (Nat.pow 167683029519 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 167683029519 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 167683029519 19)) (Tropic.Pack.spot (Nat.pow 167683029519 18))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 167683029519 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 167683029519 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 167683029519 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 19))))))
                                                   (Tropic.Lin.plus _ _ _ _ _ q113 _ q121) 0 (@Tropic.checked q7 q16 _ 167683029519 rfl rfl) q125 :)
                                              have q128 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127)
                                              have q132 := fun (q129 : Tropic.Good q7 false false q13) => have q130 := (Tropic.Step.of_zero q7 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q12 q13 1048575 rfl) q129) :);
                                                (@Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (@And.left _ _ n_trigger) q130 :)
                                              have q133 := Tropic.Mag.weak _ _ _ q23 _ _ q109 _ _ q45 q128 q132 (Tropic.Mag.twoMark q7 q11)
                                              have q137 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 167683029519 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 0))))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 167683029519 0)) 128) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 167683029519 2)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 3)))) 1280000) (Tropic.Pack.times (Tropic.Pack.plus
                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 167683029519 3)) 10000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 4)))) 128))) (Tropic.Pack.plus (Tropic.Pack.times
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 5))) 78125) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 167683029519 5)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 167683029519 6)))) 78125) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 167683029519 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 167683029519 0)))) 127)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 167683029519 7)) 128)
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 8)))) 640000000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                (Nat.pow 167683029519 7)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 9))))) 78125) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 167683029519 4))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 1)))) 128))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 167683029519 10)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 167683029519 2)))) 640000000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 167683029519 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 167683029519 10)))) 640000000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 167683029519 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 167683029519 9)))) 78125)))))) 167683029519 rfl rfl
                                              have q139 := fun (q1 : ¬q4 ≤ L) => have q29 := (fun (q27 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q4 L)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q4 L)
                                                (@Tropic.Step.sign_cover q7 _ q27)) :); have q30 := (Tropic.Lin.ofGood _ _ _ L _ _ _ (@Tropic.spot_intro q7 q16 11 _ 167683029519 rfl rfl) (Classical.byContradiction q29) :); have q33 := (fun
                                                (q22 : ¬Tropic.Cmp q7 q23 L q4) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q26 q22)
                                                (Tropic.Pack.spot (Nat.pow 167683029519 11)) q30 :); (Tropic.Lin.finish q7 q16 true L true (Tropic.Pack.spot (Nat.pow 167683029519 1)) q24 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 167683029519 11)) (Tropic.Pack.spot (Nat.pow 167683029519 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 4))))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 4))) (Tropic.Pack.spot (Nat.pow 167683029519 11)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q31) 0
                                                (@Tropic.checked q7 q16 _ 167683029519 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ L) hp) :) :); have q36 := (fun (q21 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_link _ _ _ _
                                                (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 q3 q4 9999 rfl) (@Iff.mpr _ _
                                                (@Tropic.Step.pow_zero_link q7 q2 q3 499 rfl) q21)) :); have q37 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.ofPow _ _ _ _ q19 _ _ q20 _ rfl q36) :); have q40 := (fun
                                                (q38 : Tropic.Good q7 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) (@Iff.mpr _ _
                                                (@Tropic.Step.pow_zero_link q7 q3 q4 9999 rfl) q38) :); have q41 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.ofPow _ _ _ _ q20 _ _ q26 _ rfl q40) :); have q42 := (Tropic.Mag.plus _ _ _ _
                                                (Tropic.Mag.times _ _ _ _ q37 1280000) _ (Tropic.Mag.times _ _ _ _ q41 128) :); have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q18 128) _ q42 :);
                                                have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q57 78125) _ (@Tropic.Mag.times q7 q16 q11 _ (@Tropic.Mag.weak q7 q16 q11 q23 L _ q24 q4 _ q26 (Classical.byContradiction q33)
                                                (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q7 q11)) 128) :); have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q56 640000000) _ q58 :);
                                                have q67 := (Tropic.Mag.plus _ _ _ _ q66 _ (@Tropic.Mag.plus q7 q16 q11 _ (@Tropic.Mag.times q7 q16 q11 _ q37 10000) _ q41) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q26
                                                (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q7 q11) :); have q74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q72 5000000) _ q73 :);
                                                have q85 := (fun (q64 : (Tropic.Cmp q7 q23 q2 (2 ^ 40) :)) => have q82 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q16 q11 _ (@Tropic.Mag.weak q7 q16 q11 q23 q2 _ q19 _ _ q63 q64 q36
                                                (Tropic.Mag.twoMark q7 q11)) 5000000) _ (Tropic.Mag.times _ _ _ _ q81 200000000) :); have q83 := (Tropic.Mag.plus _ _ _ _ q67 _ (Tropic.Mag.plus _ _ _ _ q74 _ q82) :);
                                                have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q24 q34 q10 _ q83 (@Tropic.checked q7 q16 _ 167683029519 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :); have q90 := (fun
                                                (q87 : Tropic.Good q7 true true q2) => have q88 := (@Iff.mpr (Tropic.Good q7 false false q4) (Tropic.Good q7 false false q3) (Tropic.Step.pow_zero_link q7 q3 q4 9999 rfl) (@Iff.mpr _ _
                                                (@Tropic.Step.pow_zero_link q7 q2 q3 499 rfl) (@Tropic.Step.sign_zero q7 q2 (@trop_hnatCast N0) q87)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33)
                                                (Tropic.Step.cmp_z _ _ _ _ q34) q88 :) :); have q92 := (fun (q61 : ¬Tropic.Cmp q7 q23 q2 q15) => have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 167683029519 12))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q63 q85) (Tropic.Pack.spot (Nat.pow 167683029519 10)) (Tropic.Lin.ofSmall _ _ true _ false _ _ q60 q61) :);
                                                (Tropic.Lin.finish q7 q16 true q2 true (Tropic.Pack.spot (Nat.pow 167683029519 2)) q19 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 167683029519 10)) (Tropic.Pack.spot (Nat.pow 167683029519 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 167683029519 12))) (Tropic.Pack.spot (Nat.pow 167683029519 10)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q86) 0 (@Tropic.checked q7 q16 _ 167683029519 rfl rfl) q90 :) :);
                                                have q93 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q60 (Classical.byContradiction q92) q36 (Tropic.Mag.twoMark q7 q11) :); have q104 := (fun (q101 : Tropic.Good q7 true false q15) =>
                                                have q102 := (Tropic.Step.sign_zero _ _ q101 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q2) lo) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) q36 q102 :) :); have q106 := (fun
                                                (q94 : (¬Tropic.Cmp q7 q23 q15 (q12 ^ 128) :)) => have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 8)))
                                                (Tropic.Lin.ofSmall _ _ true _ true _ _ q52 q94) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 14))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q98 q99) :);
                                                (Tropic.Lin.finish q7 q16 true q15 false (Tropic.Pack.spot (Nat.pow 167683029519 10)) q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 167683029519 10)) (Tropic.Pack.spot (Nat.pow 167683029519 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 167683029519 14)) (Tropic.Pack.spot (Nat.pow 167683029519 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 2))))) (Tropic.Pack.spot
                                                (Nat.pow 167683029519 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 167683029519 14)))))
                                                (Tropic.Lin.plus _ _ _ _ _ q97 _ q100) 0 (@Tropic.checked q7 q16 _ 167683029519 rfl rfl) q104 :) :); have q107 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) q36 :);
                                                have q108 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ q52 (Classical.byContradiction q106) q107 (Tropic.Mag.twoMark q7 q11) :); have q134 := (Tropic.Mag.plus _ _ _ _
                                                (Tropic.Mag.times _ _ _ _ q108 640000000) _ (Tropic.Mag.times _ _ _ _ q133 78125) :); have q135 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q93 640000000) _ q134 :);
                                                have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q50) _ (Tropic.Mag.plus _ _ _ _ q59 _ q135) :);
                                                have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q24 q34 q10 _ q136 q137 :); (Tropic.Mag.finish _ _ q138 :)
                                              exact Classical.byContradiction q139)
  have high : L ≤ hexp N0 := by
    have h' : hlog L ≤ (N0 : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                        let q5 := Tropic.Op.sub q4 (hlog L) (hnatCast N0)
                                        let q6 : (Hy ℝ) := hnatCast n
                                        let q7 := q6 ^ 128
                                        let q8 := Q 510000000
                                        let q9 : (Tropic.Basis q4) := { base := 272630523, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hlog L) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.one q4)
                                                                          (Tropic.fork q4 3 (fun h => q7) fun h => q6 ^ 1048576))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q8) fun h => q5) (Tropic.fork q4 7 (fun h => hnatCast N0)
                                          (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hnatCast N0) q7) fun h => Tropic.Op.sub q4 (q6 ^ 1048576) q8))) }
                                        have q10 := Tropic.spot_intro q4 q9 7 (hnatCast N0) 272630523 rfl rfl
                                        have q11 := Tropic.spot_intro q4 q9 0 (hlog L) 272630523 rfl rfl
                                        have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 6 q5 272630523 rfl rfl) _ _ q10 _ _ q11 (Tropic.Op.subRow q4 (hlog L) (hnatCast N0))
                                        have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 8 _ 272630523 rfl rfl) q7 _ (@Tropic.spot_intro q4 q9 3 q7 272630523 rfl rfl) _ _ q10
                                          (@Tropic.Op.subRow q4 _ q7))
                                        have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                                        have q16 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q9 3 q7 272630523 rfl rfl) (Tropic.Step.pow_even q4 q6 q7 64 rfl)
                                        have q17 := Tropic.spot_intro q4 q9 8 (Tropic.Op.sub q4 (hnatCast N0) q7) 272630523 rfl rfl
                                        have q18 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q7) N0_trigger)
                                        have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 272630523 3)) q16 (Tropic.Pack.spot (Nat.pow 272630523 8)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q17 q18)
                                        let q28 := Tropic.Step.two q4
                                        have q29 := Tropic.spot_intro q4 q9 2 (Tropic.Step.one q4) 272630523 rfl rfl
                                        have q30 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.ofOne _ _ _ q29)
                                        let q33 := Tropic.Step.zero q4
                                        have q35 := fun (q32 : Tropic.Good q4 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q33 q6) (@And.left _ _ n_trigger) (Tropic.Step.of_zero q4 q6 true q32)
                                        have q36 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q9 1 q6 272630523 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 q7 272630523 rfl rfl) _ rfl q35
                                        have q37 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q36)
                                        have q40 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q4 q9 q28 _ (@Tropic.Mag.ofPow q4 q9 q6 _ (Tropic.spot_intro q4 q9 1 q6 272630523 rfl rfl) _ _
                                          (@Tropic.spot_intro q4 q9 4 _ 272630523 rfl rfl) 1048576 rfl q35)) 127
                                        have q43 := fun (q41 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q41)
                                        have q44 := Tropic.Mag.strong _ _ q28 _ _ _ q29 _ _ (Tropic.spot_intro q4 q9 5 q8 272630523 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q43
                                        have q45 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.times _ _ _ _ q44 127)
                                        have q56 := fun (q53 : Tropic.Good q4 true true q7) => have q54 := (Tropic.Step.of_zero q4 q6 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q6 q7 127 rfl) (@Tropic.Step.sign_zero q4 q7
                                          (Tropic.Step.pow_even q4 q6 q7 64 rfl) q53)) :); (@Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q33 q6) (@And.left _ _ n_trigger) q54 :)
                                        have q62 := fun (q59 : Tropic.Good q4 false false q7) => have q60 := (Tropic.Step.of_zero q4 q6 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q6 q7 127 rfl) q59) :);
                                          (@Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q33 q6) (@And.left _ _ n_trigger) q60 :)
                                        have q64 := Tropic.spot_intro q4 q9 4 (q6 ^ 1048576 :) 272630523 rfl rfl
                                        have q66 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 9 _ 272630523 rfl rfl) q8 _
                                          (Tropic.spot_intro q4 q9 5 q8 272630523 rfl rfl) _ _ q64 (@Tropic.Op.subRow q4 _ q8)))
                                        have q67 := Tropic.spot_intro q4 q9 9 (Tropic.Op.sub q4 (q6 ^ 1048576) q8 :) 272630523 rfl rfl
                                        have q68 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q8) (@And.right _ _ n_trigger))
                                        have q71 := fun (q65 : (¬Tropic.Cmp q4 q28 q8 (q6 ^ 1048576) :)) => have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 272630523 4)))
                                          (Tropic.Lin.ofSmall _ _ true _ true _ _ q64 q65) (Tropic.Pack.spot (Nat.pow 272630523 9)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q67 q68) :);
                                          (Tropic.Lin.finish q4 q9 true q8 true (Tropic.Pack.spot (Nat.pow 272630523 5)) (Tropic.spot_intro q4 q9 5 q8 272630523 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 272630523 9)) (Tropic.Pack.spot (Nat.pow 272630523 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 272630523 4))))) (Tropic.Pack.plus
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 272630523 4))) (Tropic.Pack.spot (Nat.pow 272630523 9)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q69) 0 (@Tropic.checked q4 q9 _ 272630523 rfl rfl)
                                             (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q33 q8) (@And.left _ _ (@Q_large _))) :)
                                        have q74 := fun (q72 : Tropic.Good q4 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 q33 q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q8 true q72)
                                        have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 5 q8 272630523 rfl rfl) _ _ q64 (Classical.byContradiction q71) q74 (Tropic.Mag.rootMark q4 q28)
                                        have q78 := @Iff.mp _ (¬Tropic.Cmp q4 q28 q6 (hlog L)) (@Iff.refl _) hc
                                        have q79 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 272630523 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 272630523 0)))) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 272630523 2)) 127) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 272630523 1)) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 272630523 0)))) 1048575) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 272630523 1)) 128) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 272630523 3))))) 1048576))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 272630523 1)) 1048576)
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 272630523 4)))) 127) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 272630523 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 272630523 2)))) 127)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 272630523 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 272630523 3)))) 1048576)
                                          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 272630523 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 272630523 5)))) 127))))) 272630523 rfl rfl
                                        have q81 := fun (q1 : ¬hlog L ≤ hnatCast N0) => have q21 := (fun (q20 : Tropic.Good q4 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) q20) :); have q23 := (fun
                                          (q2 : ¬Tropic.Promo q4 true q5 (hlog L)) => have q15 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q14) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 272630523 0)))
                                          (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q11 q2) :); (Tropic.Lin.finish q4 q9 true q5 true (Tropic.Pack.spot (Nat.pow 272630523 6)) (@Tropic.spot_intro q4 _ 6 q5 272630523 rfl rfl) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 272630523 6)) (Tropic.Pack.spot (Nat.pow 272630523 7))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 272630523 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 272630523 8)) (Tropic.Pack.spot (Nat.pow 272630523 3))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 272630523 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 272630523 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 272630523 3)) (Tropic.Pack.spot
                                          (Nat.pow 272630523 8)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q4 q9 _ 272630523 rfl rfl) q21 :) :); have q24 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23) :);
                                          have q27 := (fun (q25 : Tropic.Good q4 false false q5) => have q26 := (@Iff.mpr _ (Tropic.Good q4 true true q5) (Tropic.Op.leSub q4 (hlog L) (hnatCast N0)) (Tropic.Step.of_zero _ _ true q25) :);
                                          (q1 q26 :) :); have q31 := (Tropic.Mag.strong _ _ q28 _ _ _ q11 _ _ (Tropic.spot_intro q4 q9 1 q6 272630523 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hc) (Tropic.Step.cmp_link _ q28 _ _ q24 q27) :);
                                          have q38 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q31 1048575) _ (Tropic.Mag.times _ _ _ _ q37 1048576) :); have q39 := (Tropic.Mag.plus _ _ _ _
                                          (Tropic.Mag.times _ _ _ _ q30 127) _ q38 :); have q49 := (fun (q47 : ¬Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q4 (hlog L) (hnatCast N0))
                                          (@Tropic.Step.sign_cover q4 q5 q47)) :); have q50 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q9 6 q5 272630523 rfl rfl) (Classical.byContradiction q49) :);
                                          have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 272630523 6)) q50 (Tropic.Pack.spot (Nat.pow 272630523 8)) (@Tropic.Lin.ofGood q4 q9 _ q7 _ _ _ q17 q18) :); have q58 := (fun
                                          (q46 : ¬Tropic.Cmp q4 q28 q7 (hlog L)) => have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q9 _ q7 _ q14) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 272630523 0)))
                                          (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q46) :); (Tropic.Lin.finish q4 q9 true q7 true (Tropic.Pack.spot (Nat.pow 272630523 3)) (Tropic.spot_intro q4 q9 3 q7 272630523 rfl rfl) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 272630523 6)) (Tropic.Pack.spot (Nat.pow 272630523 7))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 272630523 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 272630523 8)) (Tropic.Pack.spot (Nat.pow 272630523 3))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 272630523 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 272630523 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 272630523 6)) (Tropic.Pack.spot
                                          (Nat.pow 272630523 8)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q51) 0 (@Tropic.checked q4 q9 _ 272630523 rfl rfl) q56 :) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _
                                          (Tropic.spot_intro q4 q9 3 q7 272630523 rfl rfl) _ _ q11 (Classical.byContradiction q58) q62 (Tropic.Mag.rootMark q4 q28) :); have q76 := (Tropic.Mag.plus _ _ _ _
                                          (Tropic.Mag.times _ _ _ _ q63 1048576) _ (Tropic.Mag.times _ _ _ _ q75 127) :); have q77 := (Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q45 _ q76) :);
                                          have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (Tropic.spot_intro q4 q9 1 q6 272630523 rfl rfl) q78 (Tropic.Step.cmp_link _ q28 _ _ q24 q27) _ q77 q79 :); (Tropic.Mag.finish _ _ q80 :)
                                        exact Classical.byContradiction q81)
    (suffices q0 : ∀ {L : ℝ} (capture : ℕ), Real.log L ≤ Nat.cast capture → 0 < L → L ≤ Real.exp (Nat.cast capture) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 L q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 L) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog L) _ (fun i => Real.log (q2 i)) (@Transfer.Prog.models_empty q1) q7 :);
          have q32 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 N0 q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast N0) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast N0) _ (fun i => Nat.cast (q4 i)) q8 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q11 :); have q31 := (fun (q13 : Reidx q1) (q14 : ∀ (i : ShelfModel.Sample), Real.log (q2 (q13.run i)) ≤ Nat.cast (q4 (q13.run i))) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i =>
          0) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage ℝ 0) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ (fun i => q2 (q13.run i)) q15 (Rep.reidx q3 q13) :);
          have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q30 := (fun (q18 : Reidx q13.stage) (q19 : ∀ (i : ShelfModel.Sample), 0 < q2 (q13.run (q18.run i))) => have q20 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ L _ (fun i => q2 (q13.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q13) q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ (fun i => q4
          (q13.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q5 q13) q18) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast N0) _ q21 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast N0) _ (fun i => Nat.cast (q4 (q13.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
          (hexp._proof_1 (hnatCast N0)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp (hnatCast N0)) _ (fun i => Real.exp (Nat.cast (q4 (q13.run (q18.run i))))) q20 q24 :);
          have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 _ (q14 (q18.run q27)) (q19 q27) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q26 q28) :) :);
          (Transfer.dischargeProof _ _ _ hp _ q17 q30 :) :); (Transfer.dischargeProof _ _ _ h' _ q12 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q34 :)
        exact Transfer.doneClose _ _ q36); clear L hp hg hc gap h'; intro L capture h' hp)
    exact (Real.log_le_iff_le_exp hp).mp h'
  have mul : (m : ℝˢ) ≤ L := by
    have : (2:ℝˢ)*m ≤ EjN 1 := by exact_mod_cast he.trans_le phase_bound
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
     let q8 := Ej 1
     let q9 := Ej 4
     let q10 := Tropic.Op.sub q4 (hnatCast m) L
     have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q12 : (Hy ℝ) := hnatCast (EjN 1)
     let q13 := Tropic.Op.sub q4 (2 * hnatCast m) q12
     let q14 := Tropic.Op.sub q4 q12 q8
     let q15 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => L) fun h => Tropic.Step.cost q4 q8)) (Tropic.fork q4 3 (fun h => q8) (Tropic.fork q4 4
                                        (fun h => q9) fun h => Tropic.Step.cost q4 q9))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q10) (Tropic.fork q4 7 (fun h => hnatCast m) fun h => 2 * hnatCast m)) (Tropic.fork q4 9 (fun h => q13)
       (Tropic.fork q4 10 (fun h => q12) fun h => q14))) }
     have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 0 q5 23 rfl rfl)
     let q17 := Tropic.Mag.join q4 q9 q8
     have q18 := Tropic.spot_intro q4 q15 2 (Tropic.Step.cost q4 q8) 23 rfl rfl
     have q19 := Tropic.Mag.rightMark q4 q17 q9 q8 (Tropic.Mag.rootMark q4 q17)
     have q20 := Tropic.Mag.marked q4 q15 q17 q8 (Tropic.Pack.spot (Nat.pow 23 2)) q18 q19
     have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q16) _ q20
     have q22 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 1 rfl)
     have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) q8 q5) (@Iff.refl _) q22
     let q24 := Tropic.Step.two q4
     have q25 := Tropic.Mag.weak q4 q15 q17 q24 q8 (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q15 3 q8 23 rfl rfl) (Tropic.Step.cost q4 q8) (Tropic.Pack.spot (Nat.pow 23 2)) q18 (Tropic.Step.cost_lb q4 q8)
       (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.twoMark q4 q17)
     have q27 := Tropic.spot_intro q4 q15 7 (hnatCast m) 23 rfl rfl
     have q28 := Tropic.Lin.radd q4 q15 q10 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q4 q15 6 q10 23 rfl rfl) L (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q4 q15 1 L 23 rfl rfl) (hnatCast m) (Tropic.Pack.spot
       (Nat.pow 23 7)) q27 (Tropic.Op.subRow q4 (hnatCast m) L)
     have q29 := Tropic.Lin.rzNeg q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) q28
     have q30 := Tropic.spot_intro q4 q15 8 (2 * hnatCast m) 23 rfl rfl
     have q31 := Tropic.Op.scaleMul q4 2 (hnatCast m) (2 * hnatCast m) 1 2 rfl (Tropic.Op.castRow q4 2)
     have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q29 2) _ (Tropic.Lin.rscale _ _ _ _ q30 _ _ q27 _ _ q31)
     have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.radd q4 q15 q13 _ (@Tropic.spot_intro q4 q15 9 q13 23 rfl rfl) q12 _ (@Tropic.spot_intro q4 q15 10 q12 23 rfl rfl) _ _ q30
       (@Tropic.Op.subRow q4 _ q12)) _ (@Tropic.Lin.radd q4 q15 q14 _ (@Tropic.spot_intro q4 q15 11 q14 23 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 3 q8 23 rfl rfl) q12 _ (@Tropic.spot_intro q4 q15 10 q12 23 rfl rfl)
       (@Tropic.Op.subRow q4 q12 q8)))
     have q40 := @Iff.mp _ (Tropic.Good q4 true true q13) (Tropic.Op.leSub q4 (2 * hnatCast m) q12) this
     have q41 := Tropic.Lin.ofGood _ _ _ L _ _ _ (Tropic.spot_intro q4 q15 9 q13 23 rfl rfl) q40
     have q43 := @Iff.mp _ (Tropic.Good q4 false false q14) (Tropic.Op.eqSub q4 q12 q8) (EjN_cast 1)
     have q44 := Tropic.Lin.ofGood q4 q15 true L true q14 (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q4 q15 11 q14 23 rfl rfl) (Tropic.Step.of_zero _ _ true q43)
     have q47 := @Iff.mp (0 < L) (¬Tropic.Good q4 true true L) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) L) hp
     have q51 := @Iff.mp _ (¬Tropic.Cmp q4 q9 L q5) (Iff.refl (¬Grow q9 L 1)) hg
     have q54 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) 23 rfl rfl
     have q56 := Tropic.spot_intro q4 q15 5 (Tropic.Step.cost q4 q9) 23 rfl rfl
     have q57 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q17)
     have q58 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 1) 4 rfl)
     have q59 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q9 q5) (@Iff.refl _) q58
     have q60 := Tropic.Mag.weak q4 q15 q17 q24 q9 (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q4 q15 4 q9 23 rfl rfl) (Tropic.Step.cost q4 q9) (Tropic.Pack.spot (Nat.pow 23 5)) q56 (Tropic.Step.cost_lb q4 q9)
       (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.twoMark q4 q17)
     have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q56 q57) _ q60
     have q62 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q16) _ q61
     have q63 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))) 23 rfl rfl
     have q64 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q9 23 rfl rfl) q59 q7 _ q62 q63
     have q66 := fun (q1 : ¬hnatCast m ≤ L) => have q36 := (fun (q34 : ¬Tropic.Good q4 true false q10) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ L) (@Tropic.Step.sign_cover q4 q10 q34)) :); have q37 := (Tropic.Lin.ofGood _ _ _ L _ _ _
       (Tropic.spot_intro q4 q15 6 q10 23 rfl rfl) (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) q37 2 :); have q39 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true L _ q33) _ q38 :); have q49 := (fun (q26 : ¬Tropic.Promo q4 true L q8) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 3 q8 23 rfl rfl) q26 :);
       have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q44 :); have q46 := (Tropic.Lin.plus q4 q15 true L (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 9))) q41 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) q45 :); (Tropic.Lin.finish q4 q15 true L true (Tropic.Pack.spot
       (Nat.pow 23 1)) (Tropic.spot_intro q4 q15 1 L 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 23 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 6)) 2))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))))
       (Tropic.Lin.plus _ _ _ _ _ q39 _ q46) 1 (@Tropic.checked q4 q15 _ 23 rfl rfl) q47 :) :); have q50 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49) :); have q52 := (Tropic.Mag.weak _ _ _ q24 _ _
       (Tropic.spot_intro q4 q15 1 L 23 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 q8 23 rfl rfl) q50 (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q4 q17) :); have q53 := (Tropic.Mag.plus _ _ _ _ q21 _
       (Tropic.Mag.plus _ _ _ _ q25 _ q52) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 L 23 rfl rfl) q51 q7 _ q53 q54 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q64) :)
     exact Classical.byContradiction q66)
  have dy := is_dyadic
  (suffices q0 : ∀ (capture : ℕ), (@LE.le ℝ _ (Nat.cast (nat_lit 2) ^ OfNat.ofNat (nat_lit 40)) (Nat.cast capture)) → ∀ {x16 : ℝ}, ((Nat.cast capture ^ 500) ^ 10000 ≤ x16) → (x16 ≤ Real.exp (Nat.cast capture)) → ∀ (x19 : ℕ), (@LE.le ℝ _ 1
     (Nat.cast x19)) → Nat.cast x19 ≤ x16 → ∀ (capture_1 : ℕ), Nat.cast (nat_lit 2) * x19 = capture_1 → (∃ (i : ℕ), capture = Nat.cast (nat_lit 2) ^ i) → ∃ (p : Stage), p.n = capture ∧ OfNat.ofNat
     (nat_lit 2) * p.half = capture_1 ∧ p.L = x16 ∧ Stage.e p = envelope capture x16 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q5 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 40 2
      let q6 := fixed ℝ
      let q13 : (Hy ℝ) := hnatCast N0
      let q20 := q13 ^ 500
      have q21 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 10000 q20
      have q22 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 500 q13
      have q148 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
        have q8 := (@Transfer.Prog.models_empty q1 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ((2 ^ 40 : (Hy ℝ)) :) _ ((fun i =>
        Nat.cast 2 ^ 40 : (ShelfModel.Sample → ℝ)) :) q8 q9 :); have q146 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2 q8 q3 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast N0) _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q13 _ (fun i => Nat.cast (q2 i)) q10 q12 :);
        have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q145 := (fun (q16 : Reidx q1) (q17 : ∀ (i : ShelfModel.Sample), HPow.hPow (α := ℝ) (Nat.cast (nat_lit 2)) (OfNat.ofNat (nat_lit 40)) ≤ Nat.cast (q2
        (q16.run i))) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast N0) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q13 _ (fun i => Nat.cast (q2 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q24 :);
        have q26 := (@Transfer.Prog.models_empty q16.stage :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q20 _ ((fun i => Nat.cast (q2
        (q16.run i)) ^ 500 : (ShelfModel.Sample → ℝ)) :) q26 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q20 ^ 10000 :) _ ((fun i => (Nat.cast (q2
        (q16.run i)) ^ 500) ^ 10000 : (ShelfModel.Sample → ℝ)) :) q26 q29 :); have q143 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q16.stage L q18) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ L _ q18 q30 q19 :);
        have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q142 := (fun (q33 : Reidx q16.stage) (q34 : (∀ (i : ShelfModel.Sample), (Nat.cast (q2 (q16.run (q33.run i))) ^ 500) ^ 10000 ≤ q18 (q33.run i) :)) =>
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ L _ (fun i => q18 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q19 q33) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q13 _ (fun i =>
        Nat.cast (q2 (q16.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (@hnatCast._proof_1 ℝ Real.instNatCast N0) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ N0 _ _
        (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ N0 _ (Rep.reidx q3 q16) q33))) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q13) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _
        (hexp q13) _ (fun i => Real.exp (Nat.cast (q2 (q16.run (q33.run i))))) q35 q37 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :); have q141 := (fun (q40 : Reidx q33.stage)
        (q41 : ∀ (i : ShelfModel.Sample), q18 (q33.run (q40.run i)) ≤ Real.exp (Nat.cast (q2 (q16.run (q33.run (q40.run i)))))) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 1 _ (fun i => 1)
        (@Transfer.Prog.models_empty q40.stage) (@Transfer.tr_std q40.stage ℝ 1) :); have q139 := (fun (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q40.stage m q42) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q42
        (@Transfer.Prog.models_empty q40.stage) q43 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast m) _ (fun i =>
        Nat.cast (q42 i)) q44 q46 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q47 :); have q138 := (fun (q49 : Reidx q40.stage) (q50 : ∀ (i : ShelfModel.Sample), @LE.le ℝ _ 1 (Nat.cast (q42 (q49.run i)))) =>
        have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q42 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q43 q49) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast m) _ (fun i => Nat.cast (q42 (q49.run i))) (@Transfer.Prog.models_empty q49.stage) q52 :);
        have q54 := (Rep.reidx (Rep.reidx (Rep.reidx q19 q33) q40) q49 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ L _ (fun i => q18 (q33.run (q40.run (q49.run i)))) q53 q54 :); have q56 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); have q68 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q33) q40) q49 :); have q137 := (fun (q57 : Reidx q49.stage) (q58 : ∀ (i : ShelfModel.Sample), Nat.cast (q42 (q49.run
        (q57.run i))) ≤ q18 (q33.run (q40.run (q49.run (q57.run i))))) => have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 m) _ (@Transfer.Prog.models_push _ _ _ _ _ m _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ m _ (Rep.reidx q43 q49) q57)) :); have q135 := (fun (q59 : ShelfModel.Sample → ℕ) (q60 : Rep q57.stage phase q59) =>
        have q133 := (fun (q62 : Reidx q57.stage) (q63 : ∀ (i : ShelfModel.Sample), Nat.cast 2 * q42 (q49.run (q57.run (q62.run i))) = q59 (q62.run i)) => have q71 := (fun (q64 : Obj.El (fixed ℕ)) (q65 : Reidx q62.stage)
        (q66 : ShelfModel.Sample → ℕ) (q67 : Rep q65.stage q64 q66) => have q69 := (Rep.reidx (Rep.reidx (Rep.reidx q68 q57) q62) q65 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q64) _
        (@Transfer.Prog.models_push _ _ _ _ _ q64 _ q66 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _)) q67) :); (Transfer.tr_eq _ _ _ _ _ _ q69 q70 :) :);
        have q72 := (@Transfer.tr_ex q62.stage (fixed ℕ) (fun i => ℕ) ((fun i => N0 = 2 ^ i : (Obj.El (fixed ℕ) → Prop)) :) (fun i i_1 => q2 (q16.run (q33.run (q40.run (q49.run (q57.run (q62.run i)))))) = Nat.cast 2 ^ i_1 :)
        (@Transfer.tr_std q62.stage Type ℕ) q71 :); have q132 := (fun (q73 : Reidx q62.stage) (q74 : (∀ (i : ShelfModel.Sample), ∃ i_1, q2 (q16.run (q33.run (q40.run (q49.run (q57.run (q62.run (q73.run i))))))) = Nat.cast 2 ^ i_1 :)) =>
        have q124 := (fun (q75 : Obj.El (fixed Stage)) (q76 : Reidx q73.stage) (q77 : ShelfModel.Sample → Stage) (q78 : Rep q76.stage q75 q77) => have q86 := (fun (q79 : ShelfModel.Stage) => have q84 := (fun
        (q80 : ShelfModel.Sample → Stage) (q81 : Rep q79 q75 q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ q75 _ q80 (@Transfer.Prog.models_empty q79) q81 :); have q83 := (Transfer.Prog.fits _ (fun ρ =>
        ℕ) (fun ρ => ρ.2.n) _ (fixed ℕ) _ q82 (@Transfer.tr_std q79 Type ℕ) :); (Transfer.doneBase q79 _ q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79 Type Stage) q84 :) :); have q87 := (Transfer.Prog.models_push _
        (fun ρ => Stage) (fixed Stage) _ q75 _ q77 (@Transfer.Prog.models_empty q76.stage) q78 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q87 :); have q89 := (Transfer.tr_eq _ _ _ _ _ _ q88
        (@Rep.reidx _ _ _ N0 _ (@Rep.reidx _ _ _ N0 _ (Rep.reidx (Rep.reidx q68 q57) q62) q73) q76) :); have q97 := (fun (q90 : ShelfModel.Stage) => have q95 := (fun (q91 : ShelfModel.Sample → Stage) (q92 : Rep q90 q75 q91) =>
        have q93 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ q75 _ q91 (@Transfer.Prog.models_empty q90) q92 :); have q94 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) _ (fixed ℕ) _ q93
        (@Transfer.tr_std q90 Type ℕ) :); (Transfer.doneBase q90 _ q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q90 Type Stage) q95 :) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q97) _ q87 :); have q99 := (Rep.reidx (Rep.reidx (Rep.reidx q60 q62) q73) q76 :); have q107 := (fun (q100 : ShelfModel.Stage) => have q105 := (fun (q101 : ShelfModel.Sample → Stage)
        (q102 : Rep q100 q75 q101) => have q103 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ q75 _ q101 (@Transfer.Prog.models_empty q100) q102 :); have q104 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        ρ.2.L) _ q6 _ q103 (@Transfer.tr_std q100 Type ℝ) :); (Transfer.doneBase q100 _ q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q100 Type Stage) q105 :) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q107) _ q87 :); have q109 := (Rep.reidx (@Rep.reidx _ q6 _ L _ (@Rep.reidx _ q6 _ L _ (@Rep.reidx _ q6 _ L _ q54 q57) q62) q73) q76 :); have q117 := (fun (q110 : ShelfModel.Stage) => have q115 := (fun
        (q111 : ShelfModel.Sample → Stage) (q112 : Rep q110 q75 q111) => have q113 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ q75 _ q111 (@Transfer.Prog.models_empty q110) q112 :); have q114 := (Transfer.Prog.fits _
        (fun ρ => Housing.Env) (fun ρ => Stage.e ρ.2) _ (fixed Housing.Env) _ q113 (@Transfer.tr_std q110 Type Housing.Env) :); (Transfer.doneBase q110 _ q114 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q110 Type Stage) q115 :) :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q117) _ q87 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ (fun i => q2 (q16.run
        (q33.run (q40.run (q49.run (q57.run (q62.run (q73.run (q76.run i))))))))) (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ _ _ N0 _ (@Rep.reidx _ _ _ N0 _ (Rep.reidx (Rep.reidx q68 q57) q62) q73) q76) :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ L _ (fun i => q18 (q33.run (q40.run (q49.run (q57.run (q62.run (q73.run (q76.run i)))))))) q119 q109 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _
        (env._proof_1 L) _ q120 :); have q122 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _ q108 q109) (Transfer.tr_eq _ _ _ (env L) _ _ q118 q121) :); have q123 := (Transfer.tr_and _ _ _ _
        (Transfer.tr_eq _ _ _ _ _ _ q98 q99) q122 :); (Transfer.tr_and _ _ _ _ q89 q123 :) :); have q125 := (@Transfer.tr_ex q73.stage (fixed Stage) (fun i => Stage) (fun p => Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ)
        (fun ρ => ρ.2.n) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Stage) p) (Transfer.Prog.Fits
        ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => ρ.2.n) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits
        ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => ρ.2.n) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ)) (fixed Stage) p Stage (Transfer.tr_std Type Stage) fun y h => Transfer.doneBase j
        (Transfer.Prog.Fits ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => ρ.2.n) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ)
        (fun ρ => ρ.2.n) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type ℕ))) = N0 ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Stage) p) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ =>
        2 * ρ.2.half) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ)) (fixed Stage) p Stage (Transfer.tr_std Type Stage) fun y h => Transfer.doneBase j (Transfer.Prog.Fits
        ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ =>
        2 * ρ.2.half) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type ℕ))) = phase ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => ρ.2.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p) q6 (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Stage) p) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => ρ.2.L) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Stage) (fixed Stage) Transfer.Prog.empty p) q6) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => ρ.2.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p) q6) (fixed Stage) p Stage (Transfer.tr_std Type Stage) fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => ρ.2.L)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) q6) (Transfer.Prog.fits ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => ρ.2.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p) q6 (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p (fun i => PUnit.unit) y Transfer.Prog.models_empty h)
        (Transfer.tr_std Type ℝ))) = L ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Housing.Env) (fun ρ => Stage.e ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed Housing.Env)
        (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Stage) p) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Stage) (fun ρ => Housing.Env) (fun ρ => Stage.e ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p) (fixed Housing.Env)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Stage) (fun ρ => Housing.Env) (fun ρ => Stage.e ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed Housing.Env)) (fixed Stage) p Stage (Transfer.tr_std Type Stage) fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Stage)
        (fun ρ => Housing.Env) (fun ρ => Stage.e ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed Housing.Env)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Stage) (fun ρ => Housing.Env) (fun ρ =>
        Stage.e ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed Housing.Env) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Housing.Env))) = env L) (fun i p => p.n = q2 (q16.run (q33.run (q40.run (q49.run (q57.run (q62.run
        (q73.run i))))))) ∧ 2 * p.half = q59 (q62.run (q73.run i)) ∧ p.L = q18 (q33.run (q40.run (q49.run (q57.run (q62.run (q73.run i)))))) ∧ Stage.e p = envelope (q2 (q16.run (q33.run (q40.run (q49.run (q57.run (q62.run (q73.run i))))))))
        (q18 (q33.run (q40.run (q49.run (q57.run (q62.run (q73.run i)))))))) (@Transfer.tr_std q73.stage Type Stage) q124 :);
        have q130 : (∀ (q126 : ShelfModel.Sample), ∃ p, p.n = q2 (q16.run (q33.run (q40.run (q49.run (q57.run (q62.run (q73.run q126))))))) ∧ 2 * p.half = q59 (q62.run (q73.run q126)) ∧ p.L = q18 (q33.run (q40.run (q49.run (q57.run (q62.run
          (q73.run q126)))))) ∧ Stage.e p = envelope (q2 (q16.run (q33.run (q40.run (q49.run (q57.run (q62.run (q73.run q126)))))))) (q18 (q33.run (q40.run (q49.run (q57.run (q62.run (q73.run q126)))))))) := (fun
        (q126 : ShelfModel.Sample) => let q127 := (q57.run (q62.run (q73.run q126)) :); let q128 := (q40.run (q49.run q127) :); (q0 _ (q17 (q33.run q128)) (q34 q128) (q41 (q49.run q127)) _ (q50 q127) (q58 (q62.run (q73.run q126))) _ (q63
        (q73.run q126)) (q74 q126) :) :); (Transfer.doneBase q73.stage _ (Transfer.finish _ _ q125 q130) :) :); (Transfer.dischargeProof _ _ _ dy _ q72 q132 :) :); (Transfer.dischargeProof _ _ _ he _
        (Transfer.tr_eq _ _ _ _ _ _ q61 q60) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57.stage Type ℕ) q135 :) :); (Transfer.dischargeProof _ _ _ mul _ q56 q137 :) :);
        (Transfer.dischargeProof _ _ _ hm _ q48 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40.stage Type ℕ) q139 :) :); (Transfer.dischargeProof _ _ _ high _ q39 q141 :) :);
        (Transfer.dischargeProof _ _ _ gap _ q32 q142 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type ℝ) q143 :) :); (Transfer.dischargeProof _ _ _ lo _ q15 q145 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q146 :)
      exact Transfer.doneClose _ _ q148); clear L m hm he hp hg hc lo gap high mul dy; intro capture lo L gap high m hm mul capture he dy)
  exact ⟨⟨_,_,_,lo,dy,gap,high,hm,mul⟩,rfl,he,rfl,rfl⟩

end OAI.NumberTheory.EllipticRank.Geo
