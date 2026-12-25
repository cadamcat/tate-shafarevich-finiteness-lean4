-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.ScaleSeq

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.ScaleSeq
open NSA Growth

-- Keep this formula behind an opacity boundary even in a full kernel replay.
-- Certain definitional equalities between fields shared across views can
-- trigger comparisons with *different* Ej indices along the way to a match.
@[irreducible] private def ejBitsSpec :
    {f : ℕ → ℕˢ // ∀ j : ℕ, f j = Qbits 510000000 ^ (j+1)} :=
  Classical.choice ⟨⟨_,fun _ => rfl⟩⟩

def Ejbits (j : ℕ) : ℕˢ := ejBitsSpec.val j
@[expose] def EjN (j : ℕ) : ℕˢ := 2 ^ Ejbits j
@[expose] def Ej (j : ℕ) : ℝˢ := EjN j

theorem Ejbits_def (j : ℕ) : Ejbits j = Qbits 510000000 ^ (j+1) :=
  ejBitsSpec.property j

theorem Ej_zero : Ej 0 = Q 510000000 := by
  simp [Ej,EjN,Ejbits_def,Q,QN]

theorem EjN_cast (j : ℕ) : (EjN j : ℝˢ) = Ej j := rfl

theorem Ej_exp (j : ℕ) : hexp ((Ejbits j : ℝˢ) * hlog 2) = Ej j := by
  unfold Ej EjN; (suffices q0 : ∀ (capture : ℕ), Real.exp (Nat.cast capture * Real.log (Nat.cast (nat_lit 2))) = Nat.cast (Nat.cast (nat_lit 2) ^ capture) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := Ejbits j
                     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q6 := hnatCast q4 * hlog 2
                     have q7 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast q4) (hlog 2)
                     let q16 : (Obj.El (fixed ℕ)) := 2 ^ q4
                     have q25 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
                       have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q11 :); have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                       (hnatCast q4) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q10 q12 :);
                       have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _ (fun i => Nat.cast (q2 i) * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q13) :);
                       have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q6) _ q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push q1 _ _ _ _ q4 _ q2
                       (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ ((fun i =>
                       Nat.cast 2 ^ q2 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q16) _ q18 :);
                       have q20 := (Transfer.tr_eq _ _ (hexp q6) (hnatCast q16) _ _ q15 q19 :); have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0 (q2 q21)) :); (Transfer.doneBase q1 _ q22 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                     exact Transfer.doneClose _ _ q25); intro capture)
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_cast

theorem hlog_Ej (j : ℕ) : hlog (Ej j) = (Ejbits j : ℝˢ) * hlog 2 := by
  rw [←Ej_exp]
  (suffices q0 : ∀ (capture : ℕ), Real.log (Real.exp (Nat.cast capture * Real.log (Nat.cast (nat_lit 2)))) = Nat.cast capture * Real.log (Nat.cast (nat_lit 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := Ejbits j
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q6 := hnatCast q4 * hlog 2
      let q7 := hexp q6
      have q8 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast q4) (hlog 2)
      have q24 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q12 :); have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q4) _ (fun i =>
        Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q11 q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ q6 _ (fun i => Nat.cast (q2 i) * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q14) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q6) _ q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Real.exp (Nat.cast (q2 i) * Real.log (Nat.cast 2))) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (hlog._proof_1 q7) _ q17 :); have q19 := (Transfer.tr_eq _ _ (hlog q7) _ _ _ q18 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q14) :); have q21 := (Transfer.finish _ _ q19 (fun (q20 : ShelfModel.Sample) => q0 (q2 q20)) :);
        (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
      exact Transfer.doneClose _ _ q24); intro capture)
  exact Real.log_exp _

theorem Ejbits_trigger (j : ℕ) :
    (Ejbits j : ℝˢ) = (Qbits 510000000 : ℝˢ)^j * (Qbits 510000000 : ℝˢ) ∧
    (Qbits 510000000 : ℝˢ) ≤ Ejbits j ∧
    (Ejbits j : ℝˢ) ≼ₐ[(Qbits 510000000 : ℝˢ)] 1 := by
  rw [Ejbits_def, hnatCast_pow]
  refine ⟨pow_succ .., le_self_pow₀ (by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                         let q4 := Tropic.Step.one q3
                                         have q5 := Tropic.Op.subRow q3 q4 (hnatCast (Qbits 510000000))
                                         let q6 := hlog (Q 510000000)
                                         have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000))
                                                                              (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) 0 (Tropic.Op.sub q3 q4 (hnatCast
                                           (Qbits 510000000))) 11 rfl rfl
                                         have q8 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000))
                                                                              (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) 1 (hnatCast
                                           (Qbits 510000000)) 11 rfl rfl
                                         have q9 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000))
                                                                              (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) 2 q4 11 rfl rfl
                                         have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q5)
                                         have q11 := Tropic.Op.subRow q3 q6 (hnatCast (Qbits 510000000))
                                         have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro q3 _ 4 q6 11 rfl rfl) q11
                                         have q13 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q12)
                                         have q14 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) q6 q4) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@logQ_large _)))
                                         have q15 := Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q14)
                                         have q20 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000))
                                                                               (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) 3 (Tropic.Op.sub q3 q6 (hnatCast
                                           (Qbits 510000000))) 11 rfl rfl
                                         have q21 := Tropic.Op.leSub q3 q6 (hnatCast (Qbits 510000000))
                                         have q22 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q6 (hnatCast (Qbits 510000000)))) q21 (@And.left _ _ (@Qbits_cmp _))
                                         have q25 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 1 (hnatCast (Qbits 510000000)))) => have q18 := (fun (q16 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000)))) => q1
                                           (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q4 _) (@Tropic.Step.sign_cover q3 _ q16)) :); have q19 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q7 (Classical.byContradiction q18) :);
                                           have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 0)) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q20 q22) :);
                                           (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000)) (Tropic.fork q3 2
                                              (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) true q6 true (Tropic.Pack.spot (Nat.pow 11 4))
                                              (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                              (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q23) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q6) (@And.left _ _ (@logQ_large _))) :)
                                         exact Classical.byContradiction q25)) (by omega), j+1, ?_⟩
  rw [abs_pow, abs_one, mul_one]
  exact le_of_eq (by rw [max_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           let q4 := hlog (Q 510000000)
                                           have q5 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h =>
                                                                                Tropic.Op.sub q3 |hnatCast (Qbits 510000000)| (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h =>
                                             |hnatCast (Qbits 510000000)|) fun h => Tropic.Op.sub q3 2 |hnatCast (Qbits 510000000)|) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h =>
                                             q4)) }) 0 2 19 rfl rfl
                                           have q6 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h =>
                                                                                Tropic.Op.sub q3 |hnatCast (Qbits 510000000)| (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h =>
                                             |hnatCast (Qbits 510000000)|) fun h => Tropic.Op.sub q3 2 |hnatCast (Qbits 510000000)|) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => q4)) }) 1
                                             (Tropic.Step.one q3) 19 rfl rfl
                                           have q7 := Tropic.Lin.rscale _ _ _ _ q5 _ _ q6 _ _ (Tropic.Op.castRow q3 2)
                                           have q8 := Tropic.Op.subRow q3 (|hnatCast (Qbits 510000000)|) (hnatCast (Qbits 510000000))
                                           have q9 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h =>
                                                                                Tropic.Op.sub q3 |hnatCast (Qbits 510000000)| (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h =>
                                             |hnatCast (Qbits 510000000)|) fun h => Tropic.Op.sub q3 2 |hnatCast (Qbits 510000000)|) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => q4)) }) 2
                                             (Tropic.Op.sub q3 |hnatCast (Qbits 510000000)| (hnatCast (Qbits 510000000))) 19 rfl rfl
                                           have q10 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h =>
                                                                                 Tropic.Op.sub q3 |hnatCast (Qbits 510000000)| (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h =>
                                             |hnatCast (Qbits 510000000)|) fun h => Tropic.Op.sub q3 2 |hnatCast (Qbits 510000000)|) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => q4)) }) 3 (hnatCast
                                             (Qbits 510000000)) 19 rfl rfl
                                           have q11 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h =>
                                                                                 Tropic.Op.sub q3 |hnatCast (Qbits 510000000)| (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h =>
                                             |hnatCast (Qbits 510000000)|) fun h => Tropic.Op.sub q3 2 |hnatCast (Qbits 510000000)|) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => q4)) }) 4 (|hnatCast
                                             (Qbits 510000000)|) 19 rfl rfl
                                           have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q8)
                                           have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q12
                                           have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 19 rfl rfl) _ _ q11 _ _ q5 (@Tropic.Op.subRow q3 _ _))) _
                                             (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 6 _ 19 rfl rfl) _ _ q10 q4 _ (@Tropic.spot_intro q3 _ 7 q4 19 rfl rfl) (@Tropic.Op.subRow q3 q4 _))
                                           have q15 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                           have q16 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) q4 (Tropic.Step.one q3)) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@logQ_large _)))
                                           have q17 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q6 q16) 2
                                           have q21 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h =>
                                                                                 Tropic.Op.sub q3 |hnatCast (Qbits 510000000)| (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h =>
                                             |hnatCast (Qbits 510000000)|) fun h => Tropic.Op.sub q3 2 |hnatCast (Qbits 510000000)|) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => q4)) }) 5
                                             (Tropic.Op.sub q3 2 |hnatCast (Qbits 510000000)|) 19 rfl rfl
                                           have q23 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h =>
                                                                                 Tropic.Op.sub q3 |hnatCast (Qbits 510000000)| (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h =>
                                             |hnatCast (Qbits 510000000)|) fun h => Tropic.Op.sub q3 2 |hnatCast (Qbits 510000000)|) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => q4)) }) 6
                                             (Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) 19 rfl rfl
                                           have q24 := Tropic.Op.leSub q3 q4 (hnatCast (Qbits 510000000))
                                           have q25 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000)))) q24 (@And.left _ _ (@Qbits_cmp _))
                                           have q27 := Tropic.Lin.ofGood _ _ true q4 false _ _ q9 (@Tropic.Op.maxX q3 _ _)
                                           have q31 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 2 (|hnatCast (Qbits 510000000)|))) => have q20 := (fun (q18 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 2 |hnatCast (Qbits 510000000)|)) => q1
                                             (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q18)) :); have q22 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q21 (Classical.byContradiction q20) :);
                                             have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q23 q25) :);
                                             have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q27 _ q26 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q17) _ q28 :);
                                             (Tropic.Lin.finish q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 |hnatCast
                                                                        (Qbits 510000000)| (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => |hnatCast (Qbits 510000000)|)
                                                fun h => Tropic.Op.sub q3 2 |hnatCast (Qbits 510000000)|) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => q4)) }) true q4 true (Tropic.Pack.spot
                                                (Nat.pow 19 7)) (@Tropic.spot_intro _ _ 7 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 19 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) 2))
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) q29 0
                                                (@Tropic.checked q3 _ _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q4) (@And.left _ _ (@logQ_large _))) :)
                                           exact Classical.byContradiction q31))])

theorem log_Ej_trigger (j : ℕ) :
    hlog (Ej j) ≤ (Ejbits j : ℝˢ) ∧
    (Ejbits j : ℝˢ) ≤ 2 * hlog (Ej j) := by
  rw [hlog_Ej]
  have g : 0 ≤ (Ejbits j : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 0 (hnatCast (Ejbits j)))) => q1 (trop_hnatCast (Ejbits j))
                                      exact Classical.byContradiction q2)
  refine ⟨by simpa using mul_le_mul_of_nonneg_left hlog_two.2 g, ?_⟩
  rw [← div_le_iff₀' (by norm_num : (0 : ℝˢ) < 2), ← mul_one_div]
  exact mul_le_mul_of_nonneg_left hlog_two.1 g

theorem Ej_two_le (j : ℕ) : 2 ≤ Ej j := by
  have hn : (2 : ℕˢ) ≤ EjN j := by
    rw [EjN, Ejbits_def]
    have q := Qbits_pos 510000000
    (suffices qqq0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → @LE.le ℕ _ (Nat.cast (nat_lit 2)) (Nat.cast (nat_lit 2) ^ capture ^ (j + OfNat.ofNat (nat_lit 1))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq4 := Qbits 510000000
        have qq10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let qq12 := qq4 ^ (j + 1)
        have qq13 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (j + 1) qq4
        have qq25 := fun (qq1 : ShelfModel.Stage) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℕ 0) :); have qq23 := (fun
          (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 qq4 qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ qq2 qq5 qq3 :); have qq7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq6 :);
          have qq22 := (fun (qq8 : Reidx qq1) (qq9 : ∀ (i : ShelfModel.Sample), 0 < qq2 (qq8.run i)) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty qq8.stage)
          (@Transfer.tr_std qq8.stage ℕ (Nat.cast 2)) :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ (fun i => qq2 (qq8.run i)) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :);
          have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq12 _ (fun i => qq2 (qq8.run i) ^ (j + 1) :) qq11 (Transfer.Prog.rep_read _ _ _ _ _ qq13 _ qq14) :); have qq16 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 qq12) _ qq15 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ qq12 : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ qq2
          (qq8.run i) ^ (j + 1) : (ShelfModel.Sample → ℕ)) :) qq11 qq16 :); have qq18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq17 :); have qq20 := (fun (qq19 : ShelfModel.Sample) => qqq0 _ (qq9 qq19) :);
          (Transfer.doneBase qq8.stage _ (Transfer.finish _ _ qq18 qq20) :) :); (Transfer.dischargeProof _ _ _ q _ qq7 qq22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq23 :)
        exact Transfer.doneClose _ _ qq25); clear q; intro capture q)
    exact le_self_pow₀ (by decide) (by positivity)
  unfold Ej
  exact_mod_cast hn

theorem Ej_gap {i j : ℕ} (h : i < j) : 1 ≺ₐ[Ej i] Ej j := by
  have hm : (Ejbits i : ℝˢ) * (Qbits 510000000 : ℝˢ) ≤ Ejbits j := by
    rw [Ejbits_def i, Ejbits_def j, hnatCast_pow, hnatCast_pow, ←pow_succ]
    exact pow_le_pow_right₀ (by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 let q4 := Tropic.Step.one q3
                                 have q5 := Tropic.Op.subRow q3 q4 (hnatCast (Qbits 510000000))
                                 let q6 := hlog (Q 510000000)
                                 have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000)) (Tropic.fork q3 2
                                   (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) 0 (Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) 11 rfl rfl
                                 have q8 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000)) (Tropic.fork q3 2
                                   (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) 1 (hnatCast (Qbits 510000000)) 11 rfl rfl
                                 have q9 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000)) (Tropic.fork q3 2
                                   (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) 2 q4 11 rfl rfl
                                 have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q5)
                                 have q11 := Tropic.Op.subRow q3 q6 (hnatCast (Qbits 510000000))
                                 have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro q3 _ 4 q6 11 rfl rfl) q11
                                 have q13 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q12)
                                 have q14 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) q6 q4) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@logQ_large _)))
                                 have q15 := Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q14)
                                 have q20 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000)) (Tropic.fork q3 2
                                   (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) 3 (Tropic.Op.sub q3 q6 (hnatCast (Qbits 510000000))) 11 rfl rfl
                                 have q21 := Tropic.Op.leSub q3 q6 (hnatCast (Qbits 510000000))
                                 have q22 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q6 (hnatCast (Qbits 510000000)))) q21 (@And.left _ _ (@Qbits_cmp _))
                                 have q25 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 1 (hnatCast (Qbits 510000000)))) => have q18 := (fun (q16 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000)))) => q1 (@Iff.mpr _ _
                                   (@Tropic.Op.leSub q3 q4 _) (@Tropic.Step.sign_cover q3 _ q16)) :); have q19 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q7 (Classical.byContradiction q18) :); have q23 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.spot (Nat.pow 11 0)) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q20 q22) :);
                                   (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (hnatCast (Qbits 510000000))) fun h => hnatCast (Qbits 510000000)) (Tropic.fork q3 2 (fun h =>
                                      q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) true q6 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl)
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q23) 0
                                      (@Tropic.checked q3 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q6) (@And.left _ _ (@logQ_large _))) :)
                                 exact Classical.byContradiction q25)) (by omega)
  rw [←Ej_exp, ←Ej_exp]
  apply hexp_gap
  · rw [Ej_exp]; exact Ej_two_le i
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (Ejbits j)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := q2 * hlog 2
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     have q7 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 (Tropic.Step.one q6) 2) (Tropic.Op.oneRow q6)
     let q8 := Tropic.Op.inv q6 2
     let q9 := hlog (Q 510000000)
     let q10 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => 1 / 2) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Op.sub q6 (1 / 2) (hlog 2)) fun h => hlog 2)) (Tropic.fork q6 5
       (Tropic.fork q6 4 (fun h => Tropic.Op.sub q6 (hnatCast (Qbits 510000000)) q2) fun h => q2) (Tropic.fork q6 6 (fun h => hnatCast (Qbits 510000000)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q9 (hnatCast (Qbits 510000000))) fun h =>
       q9))) }
     have q11 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q10 0 (1 / 2) 11 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q8 11 rfl rfl) _ _ q7
     have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q10 2 _ 11 rfl rfl) _ _ (Tropic.spot_intro q6 q10 3 (hlog 2) 11 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 (1 / 2) 11 rfl rfl) (Tropic.Op.subRow q6 (1 / 2) (hlog 2))
     have q13 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
     let q17 := Tropic.Step.two q6
     have q18 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 4 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q6 q10 5 q2 11 rfl rfl) _ _
       (@Tropic.spot_intro q6 q10 6 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q2)) _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 7 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 6 _ 11 rfl rfl) q9 _
       (Tropic.spot_intro q6 q10 8 q9 11 rfl rfl) (@Tropic.Op.subRow q6 q9 _)))
     have q21 := Tropic.Op.leSub q6 (hnatCast (Qbits 510000000)) q2
     have q22 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (hnatCast (Qbits 510000000)) q2)) q21 (@And.left _ _ (@And.right _ _ (@Ejbits_trigger j)))
     have q23 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q6 q10 4 _ 11 rfl rfl) q22
     have q24 := Tropic.spot_intro q6 q10 7 (Tropic.Op.sub q6 q9 (hnatCast (Qbits 510000000))) 11 rfl rfl
     have q25 := Tropic.Op.leSub q6 q9 (hnatCast (Qbits 510000000))
     have q26 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q9 (hnatCast (Qbits 510000000)))) q25 (@And.left _ _ (@Qbits_cmp _))
     have q27 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 q26)
     have q29 := fun (q16 : ¬Tropic.Cmp q6 q17 q9 q2) => have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 5 q2 11 rfl rfl) q16 :); have q20 := (Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 5))) q19 :); (Tropic.Lin.finish q6 q10 true q9 true (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.spot_intro q6 q10 8 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7))
                                   (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q27) 0 (@Tropic.checked q6 q10 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q9) (@And.left _ _
       (@logQ_large _))) :)
     have q32 := fun (q30 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q6 q9 true q30)
     have q33 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q32
     have q35 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
     have q37 := fun (q34 : Tropic.Good q6 false false q8) => Tropic.Op.scalePos _ _ _ _ q35 (Tropic.Step.of_zero _ _ true q34)
     have q48 := Tropic.spot_intro q6 q10 2 (Tropic.Op.sub q6 (1 / 2) (hlog 2)) 11 rfl rfl
     have q49 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) (hlog 2))) (Tropic.Op.leSub q6 (1 / 2) (hlog 2)) (@And.left _ _ hlog_two)
     have q52 := fun (q1 : ¬0 < q4) => have q41 := (fun (q40 : ¬Tropic.Good q6 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ q4) q40) :); have q46 := (fun (q14 : Tropic.Promo q6 true q8 (hlog 2)) =>
       have q38 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q14) q37 :); have q44 := (fun (q15 : Tropic.Good q6 true false (hlog 2)) => have q39 := (Tropic.Step.prod_sign q6 q2 (hlog 2) q4 rfl false false
       (trop_hnatCast (Ejbits j)) q15 :); have q42 := (Tropic.Step.sign_zero _ _ q39 (Classical.byContradiction q41) :); (Tropic.Step.prod_nz q6 q2 (hlog 2) q4 rfl q33 q38 q42 :) :); (Tropic.Step.promo_sign _ _ _ _ q14
       (Tropic.Step.sign_cover _ _ q44) :) :); have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q10 3 (hlog 2) 11 rfl rfl) q46 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 3))) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q48 q49) :);
       (Tropic.Lin.finish q6 q10 true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q50) 0 (@Tropic.checked q6 q10 _ 11 rfl rfl)
          (Tropic.Op.scalePos _ _ _ _ q35) :)
     exact Classical.byContradiction q52)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Hy ℝ) := hnatCast (Ejbits i)
     let q4 := hlog 2
     let q5 : (Hy ℝ) := hnatCast (Ejbits j)
     let q6 := q5 * q4
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := Tropic.Step.two q9
     let q11 := hlog (Q 510000000)
     let q12 : (Hy ℝ) := hnatCast (Qbits 510000000)
     let q13 := Tropic.Step.one q9
     have q14 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@logQ_large _)))
     have q17 := fun (q15 : Tropic.Good q9 false false q13) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q15)
     let q19 := q3 * q12
     let q20 := Tropic.Op.inv q9 2
     let q21 : (Tropic.Basis q9) := { base := 19, env := Tropic.fork q9 8 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q11 q12) fun h => q12) (Tropic.fork q9 2 (fun h => q11) fun h => q13))
                                        (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q5) fun h => q4) (Tropic.fork q9 6 (fun h => q6) (Tropic.fork q9 7 (fun h => q3) fun h => q3 * q4)))) (Tropic.fork q9 12 (Tropic.fork q9 10
       (Tropic.fork q9 9 (fun h => q19) fun h => Tropic.Op.sub q9 q12 q5) (Tropic.fork q9 11 (fun h => 1 / 2) fun h => q20)) (Tropic.fork q9 14 (Tropic.fork q9 13 (fun h => Tropic.Op.sub q9 (1 / 2) q4) fun h => Tropic.Op.sub q9 q12 q3)
       (Tropic.fork q9 15 (fun h => Tropic.Op.sub q9 q3 (q12 ^ i * q12)) (Tropic.fork q9 16 (fun h => q12 ^ i * q12) fun h => Tropic.Op.sub q9 q19 q5)))) }
     have q22 := Tropic.spot_intro q9 q21 10 (Tropic.Op.sub q9 q12 q5) 19 rfl rfl
     have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q9 q21 4 q5 19 rfl rfl) _ _ (Tropic.spot_intro q9 q21 1 q12 19 rfl rfl) (Tropic.Op.subRow q9 q12 q5)
     have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q9 q21 0 _ 19 rfl rfl) _ _ (Tropic.spot_intro q9 q21 1 q12 19 rfl rfl) _ _ (Tropic.spot_intro q9 q21 2 q11 19 rfl rfl) (Tropic.Op.subRow q9 q11 q12)
     have q25 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
     have q28 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q12 q5)) (Tropic.Op.leSub q9 q12 q5) (@And.left _ _ (@And.right _ _ (@Ejbits_trigger j)))
     have q29 := Tropic.spot_intro q9 q21 0 (Tropic.Op.sub q9 q11 q12) 19 rfl rfl
     have q30 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q11 q12)) (Tropic.Op.leSub q9 q11 q12) (@And.left _ _ (@Qbits_cmp _))
     have q31 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q22 q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q29 q30)
     have q33 := fun (q18 : ¬Tropic.Cmp q9 q10 q11 q5) => have q26 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q21 4 q5 19 rfl rfl) q18 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 4))) q26 :); (Tropic.Lin.finish q9 q21 true q11 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q9 _ 2 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                   (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q9 q21 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q11)
       (@And.left _ _ (@logQ_large _))) :)
     have q36 := fun (q34 : Tropic.Good q9 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q9 true true q11) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q11) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q9 q11 true q34)
     have q37 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q36
     have q39 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q13 2) (Tropic.Op.oneRow q9)
     have q40 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q21 11 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q9 q21 12 q20 19 rfl rfl) _ _ q39
     have q41 := Tropic.Lin.rzPlus _ _ _ q40 _ (@Tropic.Lin.radd q9 q21 _ _ (@Tropic.spot_intro q9 q21 13 _ 19 rfl rfl) q4 _ (@Tropic.spot_intro q9 q21 5 q4 19 rfl rfl) _ _ (Tropic.spot_intro q9 q21 11 (1 / 2) 19 rfl rfl)
       (@Tropic.Op.subRow q9 _ q4))
     have q43 := Tropic.spot_intro q9 q21 13 (Tropic.Op.sub q9 (1 / 2) q4) 19 rfl rfl
     have q44 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) q4)) (Tropic.Op.leSub q9 (1 / 2) q4) (@And.left _ _ hlog_two)
     have q47 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
     have q49 := fun (q38 : Tropic.Good q9 false false q4) => have q42 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q9 q21 5 q4 19 rfl rfl) (Tropic.Step.of_zero q9 q4 true q38) :); have q45 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q43 q44) :); have q46 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q20 _ q41) _ q45 :); (Tropic.Lin.finish q9 q21 true q20 true (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.spot_intro q9 q21 12 q20 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) q46 0 (@Tropic.checked q9 q21 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q47) :)
     have q50 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q21 4 q5 19 rfl rfl) _ _ (Tropic.spot_intro q9 q21 5 q4 19 rfl rfl) _ _ (Tropic.spot_intro q9 q21 6 q6 19 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q6)
       (Tropic.Step.prod_nz q9 q5 q4 q6 rfl q37 q49)
     have q51 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q50)
     have q59 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q9 q21 _ (@Tropic.Lin.radd q9 q21 _ _ (@Tropic.spot_intro q9 q21 14 _ 19 rfl rfl) q3 _ (Tropic.spot_intro q9 q21 7 q3 19 rfl rfl) q12 _
       (Tropic.spot_intro q9 q21 1 q12 19 rfl rfl) (@Tropic.Op.subRow q9 q12 q3)) _ q24)
     have q62 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q12 q3)) (Tropic.Op.leSub q9 q12 q3) (@And.left _ _ (@And.right _ _ (@Ejbits_trigger i)))
     have q63 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q9 q21 14 _ 19 rfl rfl) q62
     have q64 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q29 q30)
     have q66 := fun (q58 : ¬Tropic.Cmp q9 q10 q11 q3) => have q60 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q21 7 q3 19 rfl rfl) q58 :); have q61 := (Tropic.Lin.plus _ _ _ _ _ q59 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 7))) q60 :); (Tropic.Lin.finish q9 q21 true q11 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q9 q21 2 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                   (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 19 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 0 (@Tropic.checked q9 q21 _ 19 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9
       (Tropic.Step.zero q9) q11) (@And.left _ _ (@logQ_large _))) :)
     have q67 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q36
     have q70 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q3 _) (@And.left _ _ (@Ejbits_trigger i)))
     have q71 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q9 q21 15 _ 19 rfl rfl) q70
     have q77 := fun (q74 : Tropic.Good q9 true true q3) => have q75 := (Tropic.Step.sign_zero q9 q3 (trop_hnatCast (Ejbits i)) q74 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q36 q75 :)
     have q79 := fun (q69 : (¬Tropic.Promo q9 true q3 (q12 ^ i * q12) :)) => have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) (@Tropic.Lin.ofNotPromo q9 q21 q3 _ _ _
       (@Tropic.spot_intro q9 q21 16 _ 19 rfl rfl) q69) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q21 _ q3 _ (@Tropic.Lin.radd q9 q21 _ _
       (@Tropic.spot_intro q9 q21 15 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 16 _ 19 rfl rfl) q3 _ (Tropic.spot_intro q9 q21 7 q3 19 rfl rfl) (@Tropic.Op.subRow q9 q3 _))) _ q72 :);
       (Tropic.Lin.finish q9 q21 true q3 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q9 q21 7 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot
          (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))))) q73 0
          (@Tropic.checked q9 q21 _ 19 rfl rfl) q77 :)
     have q80 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79)
     have q82 := fun (q68 : Tropic.Good q9 false false q12) => Tropic.Step.cmp_link _ q10 _ _ q80 q67 (@Tropic.Step.prod_right q9 _ q12 _ rfl q68)
     have q83 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q21 7 q3 19 rfl rfl) _ _ (Tropic.spot_intro q9 q21 1 q12 19 rfl rfl) _ _ (Tropic.spot_intro q9 q21 9 q19 19 rfl rfl) rfl (Tropic.Step.prod_nz q9 q3 q12 q19 rfl q67 q82)
     have q84 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q83)
     have q88 := Tropic.spot_intro q9 q21 17 (Tropic.Op.sub q9 q19 q5) 19 rfl rfl
     have q89 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q19 q5)) (Tropic.Op.leSub q9 q19 q5) hm
     have q93 := Tropic.Step.prod_sign q9 q3 q12 q19 rfl false false (trop_hnatCast (Ejbits i)) (trop_hnatCast (Qbits 510000000))
     have q95 := fun (q92 : Tropic.Good q9 true true q19) => Tropic.Step.prod_nz q9 q3 q12 q19 rfl q67 q82 (Tropic.Step.sign_zero _ _ q93 q92)
     have q97 := fun (q86 : ¬Tropic.Cmp q9 q10 q19 q5) => have q87 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q21 4 q5 19 rfl rfl) q86 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 4))) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q88 q89) :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q21 _ q19 _ (@Tropic.Lin.radd q9 q21 _ _
       (@Tropic.spot_intro q9 q21 17 _ 19 rfl rfl) q5 _ (Tropic.spot_intro q9 q21 4 q5 19 rfl rfl) q19 _ (Tropic.spot_intro q9 q21 9 q19 19 rfl rfl) (@Tropic.Op.subRow q9 q19 q5))) _ q90 :);
       (Tropic.Lin.finish q9 q21 true q19 true (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q9 q21 9 q19 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot
          (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))))) q91 0
          (@Tropic.checked q9 q21 _ 19 rfl rfl) q95 :)
     have q98 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q21 9 q19 19 rfl rfl) _ _ (Tropic.spot_intro q9 q21 4 q5 19 rfl rfl) (Classical.byContradiction q97) (Tropic.Step.prod_nz q9 q3 q12 q19 rfl q67 q82)
       (Tropic.Mag.rootMark q9 q10)
     have q101 := Tropic.checked q9 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))))) 19 rfl rfl
     have q108 := fun (q1 : ¬Much 2 (q3 * q4) q6) => have q53 := (fun (q52 : ¬Tropic.Cmp q9 q10 q6 (q3 * q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q52) :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53)
       (Tropic.Step.prod_nz q9 q5 q4 q6 rfl q37 q49) :); have q55 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q21 7 q3 19 rfl rfl) _ _ (Tropic.spot_intro q9 q21 5 q4 19 rfl rfl) _ _
       (@Tropic.spot_intro q9 q21 8 _ 19 rfl rfl) rfl q54 :); have q56 := (Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.ofUnit _ _ q10 _ q55) :); have q57 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q10 _ (@Tropic.Mag.ofOne q9 _ _
       (@Tropic.spot_intro q9 _ 3 q13 19 rfl rfl))) _ q56 :); have q85 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q21 q10 q10 q6 _ (Tropic.spot_intro q9 q21 6 q6 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 8 _ 19 rfl rfl)
       (Classical.byContradiction q53) (Tropic.Step.prod_nz q9 q5 q4 q6 rfl q37 q49) (@Tropic.Mag.rootMark q9 q10)) _ q84 :); have q103 := (fun (q7 : Tropic.Cmp q9 q10 q11 q12) => have q99 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q9 q21 2 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q21 1 q12 19 rfl rfl) q7 q36 (Tropic.Mag.rootMark q9 q10) :); have q100 := (Tropic.Mag.plus _ _ _ _ q85 _ (Tropic.Mag.plus _ _ _ _ q98 _ q99) :);
       have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 3 q13 19 rfl rfl) _ _ (Tropic.spot_intro q9 q21 2 q11 19 rfl rfl) q14 q17 _ (Tropic.Mag.plus _ _ _ _ q57 _ q100) q101 :); (Tropic.Mag.finish _ _ q102 :) :);
       have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q21 1 q12 19 rfl rfl) q103 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q104 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q29 q30) :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q24) _ q105 :);
       (Tropic.Lin.finish q9 q21 true q11 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro _ _ 2 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot
          (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) q106 0
          (@Tropic.checked q9 q21 _ 19 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q11) (@And.left _ _ (@logQ_large _))) :)
     exact Classical.byContradiction q108)

theorem Ej_trigger (j : ℕ) :
    Ej j ≥ Ej 0 ∧ Ej 0 = Q 510000000 ∧
    1 ≺ₐ[Ej j] Q 510000001 := by
  refine ⟨?_, Ej_zero, ?_⟩
  · rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]
    · (set_option backward.isDefEq.respectTransparency false in
       let q2 := Ej 0
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       let q6 := Tropic.Step.one q5
       have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
       have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q10 := Tropic.Op.sub q5 2 (Ej j)
       let q11 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Ej j) fun h => Tropic.Step.cost q5 q2)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q2) fun h => q10)
         (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 q2 (Ej j)) fun h => 2)) }
       have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl)
       have q13 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q11 2 _ 15 rfl rfl) (Tropic.Mag.rootMark q5 q2)
       have q14 := Tropic.Mag.ofUnit q5 q11 q2 (Tropic.Pack.spot (Nat.pow 15 0)) q12
       have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 1 _ 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q11 3 q2 15 rfl rfl)
         (@Tropic.Op.subRow q5 q2 _))) _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.rscale q5 q11 _ _ (@Tropic.spot_intro q5 q11 6 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
         (@Tropic.Lin.radd q5 q11 q10 _ (Tropic.spot_intro q5 q11 4 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 1 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 6 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
       have q19 := fun (q17 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q17)
       have q20 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) (Classical.byContradiction q19)
       have q21 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q20 2
       have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q16) _ q21
       let q31 := Tropic.Step.two q5
       have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.rscale q5 q11 _ _ (@Tropic.spot_intro q5 q11 6 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2))) _
         (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q10 _ (Tropic.spot_intro q5 q11 4 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 (Ej j) 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 6 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
       have q34 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Ej j) q6) (@Iff.refl _) (Ej_gap h)
       have q37 := fun (q33 : Tropic.Cmp q5 q31 (Ej j) q6) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 (Ej j) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) q33 (Tropic.Step.cmp_z _ _ _ _ q34)
         (Tropic.Mag.twoMark q5 q2) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 (Ej j) 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Ej_gap _ j h)) q8 _ q35
         (@Tropic.checked q5 q11 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :)
       have q38 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) q37
       have q39 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q38 2
       have q44 := fun (q30 : ¬Tropic.Cmp q5 q31 (Ej j) q10) => have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 4 q10 15 rfl rfl) q30 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ q39 (Tropic.Pack.spot
         (Nat.pow 15 4)) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false (Ej j) _ q32) _ q41 :);
         (Tropic.Lin.finish q5 q11 false (Ej j) true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q11 1 (Ej j) 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
            (Tropic.Pack.spot (Nat.pow 15 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot
            (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2) (Tropic.Pack.spot (Nat.pow 15 4)))) q42 0
            (@Tropic.checked q5 q11 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q34) :)
       have q47 := fun (q29 : Tropic.Good q5 true false q10) => have q45 := (Tropic.Step.sign_zero _ _ q29 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ _) (@Ej_two_le j)) :);
         (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) (Tropic.Step.cmp_z _ _ _ _ q34) q45 :)
       have q51 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) (Tropic.Step.cmp_z _ _ _ _ q34)
       have q55 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
       have q57 := fun (q1 : ¬Ej j ≥ q2) => have q26 := (fun (q24 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q2 (Ej j))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 _) (@Tropic.Step.sign_cover q5 _ q24)) :);
         have q27 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q11 5 _ 15 rfl rfl) (Classical.byContradiction q26) :); have q49 := (fun (q15 : ¬Tropic.Promo q5 true q10 q2) => have q23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q5 q11 3 q2 15 rfl rfl) q15 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q23 (Tropic.Pack.spot (Nat.pow 15 5)) q27 :); (Tropic.Lin.finish q5 q11 true q10 false
         (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q11 4 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
         (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times
         (Tropic.Pack.spot (Nat.pow 15 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.times
         (Tropic.Pack.spot (Nat.pow 15 0)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q28) 0
         (@Tropic.checked q5 q11 _ 15 rfl rfl) q47 :) :); have q50 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49) :); have q52 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q11 3 q2 15 rfl rfl) _ _
         (@Tropic.spot_intro q5 q11 2 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_link _ q31 _ _ q50 q51) (Tropic.Mag.twoMark q5 q2) :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q5 q11 q2 _
         (@Tropic.Mag.weak q5 q11 q2 q31 _ _ (Tropic.spot_intro q5 q11 1 (Ej j) 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q11 4 q10 15 rfl rfl) (Classical.byContradiction q44) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q5 q2)) _
         (@Tropic.Mag.weak q5 q11 q2 q31 q10 _ (Tropic.spot_intro q5 q11 4 q10 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q11 3 q2 15 rfl rfl) q50 q51 (Tropic.Mag.twoMark q5 q2))) :); have q54 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.plus _ _ _ _ q14 _ q13) _ q53 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 (Ej j) 15 rfl rfl) q34 q8 _ q54 q55 :);
         (Tropic.Mag.finish _ _ q56 :)
       exact Classical.byContradiction q57)
  rw [←Ej_exp, ←Q_exp]
  apply hexp_gap
  · rw [Ej_exp]; exact Ej_two_le j
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (Qbits 510000001)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := hlog 2
     let q5 := q2 * q4
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q10 := Tropic.Op.inv q8 2
     have q11 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q8 (Tropic.Step.one q8) 2) (Tropic.Op.oneRow q8)
     let q12 := hlog (Q 510000001)
     let q13 : (Tropic.Basis q8) := { base := 9, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q12 q2) (Tropic.fork q8 1 (fun h => q2) fun h => q12)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => 1 / 2) fun h => q10)
       (Tropic.fork q8 5 (fun h => Tropic.Op.sub q8 (1 / 2) q4) fun h => q4)) }
     have q14 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q13 3 (1 / 2) 9 rfl rfl) _ _ (Tropic.spot_intro q8 q13 4 q10 9 rfl rfl) _ _ q11
     have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q13 5 _ 9 rfl rfl) _ _ (Tropic.spot_intro q8 q13 6 q4 9 rfl rfl) _ _ (Tropic.spot_intro q8 q13 3 (1 / 2) 9 rfl rfl) (Tropic.Op.subRow q8 (1 / 2) q4)
     have q16 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
     have q18 := Tropic.spot_intro q8 q13 5 (Tropic.Op.sub q8 (1 / 2) q4) 9 rfl rfl
     have q19 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (1 / 2) q4)) (Tropic.Op.leSub q8 (1 / 2) q4) (@And.left _ _ hlog_two)
     have q21 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
     have q23 := fun (q9 : ¬Tropic.Promo q8 true q10 q4) => have q17 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q13 6 q4 9 rfl rfl) q9 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 9 6))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q18 q19) :);
       (Tropic.Lin.finish q8 q13 true q10 true (Tropic.Pack.spot (Nat.pow 9 4)) (@Tropic.spot_intro q8 _ 4 q10 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 3)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 4)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 9 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q20) 0 (@Tropic.checked q8 q13 _ 9 rfl rfl)
          (Tropic.Op.scalePos _ _ _ _ q21) :)
     have q24 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23)
     have q27 := fun (q25 : Tropic.Good q8 false false q10) => Tropic.Op.scalePos _ _ _ _ q21 (Tropic.Step.of_zero _ _ true q25)
     have q28 := Tropic.Step.cmp_link _ (Tropic.Step.two q8) _ _ q24 q27
     have q31 := fun (q29 : ¬Tropic.Good q8 true false q4) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.sign_cover _ _ q29)
     have q32 := Tropic.Step.prod_sign q8 q2 q4 q5 rfl false false (trop_hnatCast (Qbits 510000001)) (Classical.byContradiction q31)
     have q39 := Tropic.spot_intro q8 q13 0 (Tropic.Op.sub q8 q12 q2) 9 rfl rfl
     have q40 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q12 q2)) (Tropic.Op.leSub q8 q12 q2) (@And.left _ _ (@Qbits_cmp _))
     have q42 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.radd q8 q13 _ _ q39 q2 _ (Tropic.spot_intro q8 q13 1 q2 9 rfl rfl) q12 _ (@Tropic.spot_intro q8 q13 2 q12 9 rfl rfl) (@Tropic.Op.subRow q8 q12 q2))
     have q44 := fun (q1 : ¬0 < q5) => have q34 := (fun (q33 : ¬Tropic.Good q8 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q8 _ q5) q33) :); have q35 := (Tropic.Step.sign_zero _ _ q32 (Classical.byContradiction q34) :);
       have q36 := (fun (q6 : ¬Tropic.Good q8 false false q2) => Tropic.Step.prod_nz q8 q2 q4 q5 rfl q6 q28 q35 :); have q37 := (Tropic.Step.of_zero q8 q2 true (Classical.byContradiction q36) :);
       have q38 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q13 1 q2 9 rfl rfl) q37 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) q38 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 9 0))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q39 q40) :); (Tropic.Lin.finish q8 q13 true q12 true (Tropic.Pack.spot (Nat.pow 9 2)) (@Tropic.spot_intro _ _ 2 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q41) 0 (@Tropic.checked q8 q13 _ 9 rfl rfl)
                                                                          (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q12) (@And.left _ _ (@logQ_large _))) :)
     exact Classical.byContradiction q44)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Hy ℝ) := hnatCast (Ejbits j)
     let q4 := hlog 2
     let q5 := q3 * q4
     let q6 : (Hy ℝ) := hnatCast (Qbits 510000001)
     let q7 := q6 * q4
     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q10 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
     let q11 := Tropic.Step.two q10
     let q12 := hlog (Q 510000001)
     let q14 := Tropic.Step.one q10
     have q16 := fun (q13 : Tropic.Good q10 false false q14) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q13)
     let q18 := Tropic.Step.zero q10
     have q20 := fun (q17 : Tropic.Good q10 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q18 q12) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q10 q12 true q17)
     have q22 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q10 q14 2) (Tropic.Op.oneRow q10)
     let q23 := Tropic.Op.inv q10 2
     let q24 : (Hy ℝ) := hnatCast (Qbits 510000000)
     let q25 := Tropic.Step.cost q10 q24
     let q26 := hlog (Q 510000000)
     let q27 := chainLog 510000000
     let q28 := chainLog 510000001
     let q29 : (Tropic.Basis q10) := { base := 17, env := Tropic.fork q10 11 (Tropic.fork q10 5 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => Tropic.Op.sub q10 q12 q6) (Tropic.fork q10 1 (fun h => q6) fun h => q12)) (Tropic.fork q10 3
                                         (fun h => 1 / 2) (Tropic.fork q10 4 (fun h => q23) fun h => Tropic.Op.sub q10 (1 / 2) q4))) (Tropic.fork q10 8 (Tropic.fork q10 6 (fun h => q4) (Tropic.fork q10 7 (fun h => q25) fun h => q14))
                                         (Tropic.fork q10 9 (fun h => q7) (Tropic.fork q10 10 (fun h => q3) fun h => q5)))) (Tropic.fork q10 17 (Tropic.fork q10 14 (Tropic.fork q10 12 (fun h => Tropic.Op.sub q10 q24 q3) (Tropic.fork q10 13
       (fun h => q24) fun h => Tropic.Op.sub q10 q26 q24)) (Tropic.fork q10 15 (fun h => q26) (Tropic.fork q10 16 (fun h => Tropic.Step.cost q10 q27) fun h => q27))) (Tropic.fork q10 20 (Tropic.fork q10 18 (fun h => q28) (Tropic.fork q10 19
       (fun h => Tropic.Op.sub q10 q26 q27) fun h => 2 * q26)) (Tropic.fork q10 22 (Tropic.fork q10 21 (fun h => Tropic.Op.sub q10 q24 (2 * q26)) fun h => Tropic.Op.sub q10 q3 (q24 ^ j * q24)) (Tropic.fork q10 23 (fun h => q24 ^ j * q24)
       fun h => Tropic.Op.sub q10 q12 q28)))) }
     have q30 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q29 3 (1 / 2) 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 4 q23 17 rfl rfl) _ _ q22
     have q31 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q10 q29 5 _ 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 6 q4 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 3 (1 / 2) 17 rfl rfl) (Tropic.Op.subRow q10 (1 / 2) q4)
     have q32 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q31)
     have q34 := Tropic.spot_intro q10 q29 5 (Tropic.Op.sub q10 (1 / 2) q4) 17 rfl rfl
     have q35 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (1 / 2) q4)) (Tropic.Op.leSub q10 (1 / 2) q4) (@And.left _ _ hlog_two)
     have q37 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
     have q39 := fun (q21 : Tropic.Good q10 false false q4) => have q33 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q10 q29 6 q4 17 rfl rfl) (Tropic.Step.of_zero q10 q4 true q21) :); have q36 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q34 q35) :);
       (Tropic.Lin.finish q10 q29 true q23 true (Tropic.Pack.spot (Nat.pow 17 4)) (@Tropic.spot_intro q10 _ 4 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 3)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 4)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q36) 0 (@Tropic.checked q10 q29 _ 17 rfl rfl)
          (Tropic.Op.scalePos _ _ _ _ q37) :)
     have q44 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzPlus q10 q29 _ (@Tropic.Lin.radd q10 q29 _ _ (@Tropic.spot_intro q10 q29 12 _ 17 rfl rfl) q3 _ (Tropic.spot_intro q10 q29 10 q3 17 rfl rfl) q24 _
       (@Tropic.spot_intro q10 q29 13 q24 17 rfl rfl) (@Tropic.Op.subRow q10 q24 q3)) _ (@Tropic.Lin.radd q10 q29 _ _ (@Tropic.spot_intro q10 q29 14 _ 17 rfl rfl) q24 _ (@Tropic.spot_intro q10 q29 13 q24 17 rfl rfl) q26 _
       (Tropic.spot_intro q10 q29 15 q26 17 rfl rfl) (@Tropic.Op.subRow q10 q26 q24)))
     have q47 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q24 q3)) (Tropic.Op.leSub q10 q24 q3) (@And.left _ _ (@And.right _ _ (@Ejbits_trigger j)))
     have q48 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (@Tropic.spot_intro q10 q29 12 _ 17 rfl rfl) q47
     have q49 := Tropic.spot_intro q10 q29 14 (Tropic.Op.sub q10 q26 q24) 17 rfl rfl
     have q50 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q26 q24)) (Tropic.Op.leSub q10 q26 q24) (@And.left _ _ (@Qbits_cmp _))
     have q51 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q49 q50)
     have q53 := fun (q43 : ¬Tropic.Cmp q10 q11 q26 q3) => have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q29 10 q3 17 rfl rfl) q43 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ q44 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 10))) q45 :); (Tropic.Lin.finish q10 q29 true q26 true (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.spot_intro q10 q29 15 q26 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 17 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q51) 0
                                                      (@Tropic.checked q10 q29 _ 17 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q10 q18 q26) (@And.left _ _ (@logQ_large _))) :)
     have q56 := fun (q54 : Tropic.Good q10 false false q26) => @Iff.mp (0 < q26) (¬Tropic.Good q10 true true q26) (Tropic.Op.ltNot q10 q18 q26) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q10 q26 true q54)
     have q57 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q56
     have q58 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q29 10 q3 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 6 q4 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 11 q5 17 rfl rfl) rfl (Tropic.Step.prod_nz q10 q3 q4 q5 rfl q57 q39)
     have q62 := Tropic.Mag.ofUnit _ _ q27 _ q58
     have q65 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@logQ_large _)))
     have q67 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q29 8 q14 17 rfl rfl)
     have q68 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q67)
     have q71 := fun (q69 : Tropic.Good q10 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q69)
     have q81 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q29 16 _ 17 rfl rfl) (Tropic.Mag.rootMark q10 q27)
     have q84 := Tropic.spot_intro q10 q29 19 (Tropic.Op.sub q10 q26 q27) 17 rfl rfl
     have q85 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q26 q27) (@chainLog_def _))
     have q89 := fun (q82 : ¬Tropic.Promo q10 true q26 q27) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q29 17 q27 17 rfl rfl) q82 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 17))) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 19))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q84 q85) :); have q87 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q29 _ q26 _ (@Tropic.Lin.radd q10 q29 _ _
       (@Tropic.spot_intro q10 q29 19 _ 17 rfl rfl) q27 _ (Tropic.spot_intro q10 q29 17 q27 17 rfl rfl) q26 _ (Tropic.spot_intro q10 q29 15 q26 17 rfl rfl) (@Tropic.Op.subRow q10 q26 q27))) _ q86 :);
       (Tropic.Lin.finish q10 q29 true q26 true (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.spot_intro q10 q29 15 q26 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 19)) (Tropic.Pack.spot
          (Nat.pow 17 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 19))))) q87 0
          (@Tropic.checked q10 q29 _ 17 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q10 q18 q26) (@And.left _ _ (@logQ_large _))) :)
     have q90 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q89)
     have q91 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q29 17 q27 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q29 16 _ 17 rfl rfl) (Tropic.Step.cost_lb q10 q27) (Tropic.Step.cmp_link _ q11 _ _ q90 q56)
       (Tropic.Mag.twoMark q10 q27)
     have q92 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q29 15 q26 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 17 q27 17 rfl rfl) q90 q56 (Tropic.Mag.twoMark q10 q27)
     have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q29 _ (@Tropic.Lin.rscale q10 q29 _ _ (@Tropic.spot_intro q10 q29 20 _ 17 rfl rfl) q26 _ (Tropic.spot_intro q10 q29 15 q26 17 rfl rfl) 1 2
       (@Tropic.Op.scaleMul q10 _ q26 _ 1 2 rfl (Tropic.Op.castRow q10 2)))) _ (@Tropic.Lin.radd q10 q29 _ _ (@Tropic.spot_intro q10 q29 21 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q29 20 _ 17 rfl rfl) q24 _
       (Tropic.spot_intro q10 q29 13 q24 17 rfl rfl) (@Tropic.Op.subRow q10 q24 _))
     have q97 := Tropic.spot_intro q10 q29 21 (Tropic.Op.sub q10 q24 (2 * q26)) 17 rfl rfl
     have q98 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q24 (2 * q26))) (@Tropic.Op.leSub q10 q24 _) (@And.right _ _ (@Qbits_cmp _))
     have q103 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q3 _) (@And.left _ _ (@Ejbits_trigger j)))
     have q104 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q10 q29 22 _ 17 rfl rfl) q103
     have q110 := fun (q107 : Tropic.Good q10 true true q3) => have q108 := (Tropic.Step.sign_zero q10 q3 (trop_hnatCast (Ejbits j)) q107 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q56 q108 :)
     have q112 := fun (q102 : (¬Tropic.Promo q10 true q3 (q24 ^ j * q24) :)) => have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 23))) (@Tropic.Lin.ofNotPromo q10 q29 q3 _ _ _
       (@Tropic.spot_intro q10 q29 23 _ 17 rfl rfl) q102) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 22))) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q29 _ q3 _ (@Tropic.Lin.radd q10 q29 _ _
       (@Tropic.spot_intro q10 q29 22 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q29 23 _ 17 rfl rfl) q3 _ (Tropic.spot_intro q10 q29 10 q3 17 rfl rfl) (@Tropic.Op.subRow q10 q3 _))) _ q105 :);
       (Tropic.Lin.finish q10 q29 true q3 true (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.spot_intro q10 q29 10 q3 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 22)) (Tropic.Pack.spot
          (Nat.pow 17 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 22))))) q106 0
          (@Tropic.checked q10 q29 _ 17 rfl rfl) q110 :)
     have q113 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q112)
     have q115 := fun (q101 : Tropic.Good q10 true true q24) => Tropic.Step.cmp_link _ q11 _ _ q113 q57 (@Tropic.Step.prod_right q10 _ q24 _ rfl (@Tropic.Step.sign_zero q10 q24 (@trop_hnatCast _) q101))
     have q117 := fun (q93 : ¬Tropic.Cmp q10 q11 q24 q26) => have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q29 15 q26 17 rfl rfl) q93 :); have q96 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 15))) q95 2 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q97 q98) :); have q100 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q24 _ q94) _ q99 :); (Tropic.Lin.finish q10 q29 true q24 true (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.spot_intro q10 q29 13 q24 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 15)) 2)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 21)) (Tropic.Pack.spot (Nat.pow 17 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21))))) q100 0 (@Tropic.checked q10 q29 _ 17 rfl rfl) q115 :)
     have q120 := fun (q118 : Tropic.Good q10 false false q24) => Tropic.Step.cmp_link _ q11 _ _ q113 q57 (@Tropic.Step.prod_right q10 _ q24 _ rfl q118)
     have q121 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q29 13 q24 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 15 q26 17 rfl rfl) (Classical.byContradiction q117) q120 (Tropic.Mag.twoMark q10 q27)
     have q122 := Tropic.Mag.plus _ _ _ _ q91 _ (Tropic.Mag.plus _ _ _ _ q92 _ q121)
     have q127 := Tropic.Lin.ofZero _ _ false q28 _ (@Tropic.Lin.rzNeg q10 q29 _ (@Tropic.Lin.radd q10 q29 _ _ (@Tropic.spot_intro q10 q29 24 _ 17 rfl rfl) q28 _ (Tropic.spot_intro q10 q29 18 q28 17 rfl rfl) q12 _
       (Tropic.spot_intro q10 q29 2 q12 17 rfl rfl) (@Tropic.Op.subRow q10 q12 q28)))
     have q129 := Tropic.spot_intro q10 q29 24 (Tropic.Op.sub q10 q12 q28) 17 rfl rfl
     have q130 := @Iff.mp _ (Tropic.Good q10 false false (Tropic.Op.sub q10 q12 q28)) (Tropic.Op.eqSub q10 q12 q28) (chainLog_def 510000001)
     have q132 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
     have q133 := @Iff.mp _ (¬Tropic.Cmp q10 q27 q28 q14) (@Iff.refl _) (chainLog_gap q132)
     have q135 := fun (q126 : ¬Tropic.Cmp q10 q11 q28 q12) => have q128 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q29 2 q12 17 rfl rfl) q126 :); have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 2))) q128 (Tropic.Pack.spot (Nat.pow 17 24)) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q129 q130) :);
       (Tropic.Lin.finish q10 q29 false q28 true (Tropic.Pack.spot (Nat.pow 17 18)) (Tropic.spot_intro q10 q29 18 q28 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 24))
          (Tropic.Pack.spot (Nat.pow 17 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.spot (Nat.pow 17 24))))
          (Tropic.Lin.plus _ _ _ _ _ q127 _ q131) 0 (@Tropic.checked q10 q29 _ 17 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q133) :)
     have q136 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q29 18 q28 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 2 q12 17 rfl rfl) (Classical.byContradiction q135) (Tropic.Step.cmp_z _ _ _ _ q133) (Tropic.Mag.twoMark q10 q27)
     have q139 := Tropic.checked q10 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10))
       (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))))) 17 rfl rfl
     have q143 := Tropic.spot_intro q10 q29 0 (Tropic.Op.sub q10 q12 q6) 17 rfl rfl
     have q144 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q12 q6)) (Tropic.Op.leSub q10 q12 q6) (@And.left _ _ (@Qbits_cmp _))
     have q146 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.radd q10 q29 _ _ q143 q6 _ (Tropic.spot_intro q10 q29 1 q6 17 rfl rfl) q12 _ (Tropic.spot_intro q10 q29 2 q12 17 rfl rfl) (@Tropic.Op.subRow q10 q12 q6))
     have q148 := fun (q1 : ¬Much 2 q5 q7) => have q60 := (fun (q59 : ¬Tropic.Cmp q10 q11 q7 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q59) :); have q141 := (fun (q8 : Tropic.Cmp q10 q11 q12 q6) =>
       have q40 := (Tropic.Step.prod_nz q10 q6 q4 q7 rfl (Tropic.Step.cmp_link _ _ _ _ q8 q20) q39 :); have q41 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q29 1 q6 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 6 q4 17 rfl rfl) _ _
       (Tropic.spot_intro q10 q29 9 q7 17 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q7) q40 :); have q42 := (Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q41) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q10 q29 9 q7 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 11 q5 17 rfl rfl) (Classical.byContradiction q60) q40 (Tropic.Mag.twoMark q10 q27) :); have q63 := (Tropic.Mag.plus _ _ _ _ q42 _
       (Tropic.Mag.plus _ _ _ _ q62 _ q61) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q29 9 q7 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 11 q5 17 rfl rfl) (Classical.byContradiction q60) q40
       (Tropic.Mag.rootMark q10 q11) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q29 2 q12 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 1 q6 17 rfl rfl) q8 q20 (Tropic.Mag.rootMark q10 q11) :); have q79 := (fun
       (q64 : Tropic.Cmp q10 q11 q25 q14) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q29 7 q25 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 8 q14 17 rfl rfl) q64 q71 (Tropic.Mag.rootMark q10 q11) :);
       have q73 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q29 7 q25 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q68 _ q72) (@Tropic.checked q10 q29 _ 17 rfl rfl) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q10 q29 10 q3 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 8 q14 17 rfl rfl) (@And.right _ _ (@And.right _ _ (@Ejbits_trigger j))) q57 q73 :); have q76 := (Tropic.Mag.plus _ _ _ _ q66 _
       (Tropic.Mag.plus _ _ _ _ q74 _ q75) :); have q77 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q29 q11 _ (@Tropic.Mag.ofUnit q10 q29 q11 _ (Tropic.Mag.negUnit _ _ _ q41)) _ (@Tropic.Mag.ofUnit q10 q29 q11 _ q58)) _ q76 :);
       have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q29 8 q14 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 2 q12 17 rfl rfl) q65 q16 _ q77 (@Tropic.checked q10 q29 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :);
       have q80 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q29 7 q25 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 13 q24 17 rfl rfl) (Tropic.Step.cost_ub _ _ q79) q71 (Tropic.Mag.twoMark q10 q27) :);
       have q123 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q80 _ q81) _ q122 :); have q124 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q29 7 q25 17 rfl rfl) _ q123 (@Tropic.checked q10 q29 _ 17 rfl rfl) :);
       have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q29 10 q3 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 8 q14 17 rfl rfl) (@And.right _ _ (@And.right _ _ (@Ejbits_trigger j))) q57 q124 :);
       have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q29 2 q12 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 1 q6 17 rfl rfl) q8 q20 (Tropic.Mag.twoMark q10 q27) :); have q138 := (Tropic.Mag.plus _ _ _ _ q125 _
       (Tropic.Mag.plus _ _ _ _ q136 _ q137) :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q29 8 q14 17 rfl rfl) _ _ (Tropic.spot_intro q10 q29 18 q28 17 rfl rfl) q133 q16 _
       (Tropic.Mag.plus _ _ _ _ q63 _ q138) q139 :); (Tropic.Mag.finish _ _ q140 :) :); have q142 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q29 1 q6 17 rfl rfl) q141 :); have q145 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) q142 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q143 q144) :);
       (Tropic.Lin.finish q10 q29 true q12 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro _ _ 2 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
          (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))))
          (Tropic.Lin.plus _ _ _ _ _ q146 _ q145) 0 (@Tropic.checked q10 q29 _ 17 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q10 q18 q12) (@And.left _ _ (@logQ_large _))) :)
     exact Classical.byContradiction q148)


theorem Ej_below (j : ℕ) : BelowHorizon (Ej j) := by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                      let q4 := Tropic.Step.one q3
                                                      have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Ej j) (Q 510000001) q4) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger j)))
                                                      have q9 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) horizonH
                                                      have q11 := fun (q8 : Tropic.Good q3 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q3 true true horizonH) q9 (And.left horizon_inf)
                                                        (Tropic.Step.of_zero q3 horizonH true q8)
                                                      have q13 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
                                                      have q14 := @Iff.mp _ (¬Tropic.Cmp q3 (Q 510000000) (Q 510000001) q4) (@Iff.refl _) (Q_gap q13)
                                                      have q15 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Q 510000001) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                        (Q 510000001)) fun h => horizonH) }) 1 (Q 510000001) 7 rfl rfl
                                                      have q16 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Q 510000001) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                        (Q 510000001)) fun h => horizonH) }) 2 (Tropic.Step.cost q3 (Q 510000001)) 7 rfl rfl
                                                      have q17 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Ej j) (Q 510000001))
                                                      have q18 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q15 _ _ q16 (Tropic.Step.cost_lb q3 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q14) q17
                                                      have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ (@Tropic.Mag.rootMark q3 _))) _ q18
                                                      have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl))) _ q19
                                                      have q22 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Q 510000001) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                        (Q 510000001)) fun h => horizonH) }) 0 q4 7 rfl rfl
                                                      have q23 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Q 510000001) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                        (Q 510000001)) fun h => horizonH) }) 3 horizonH 7 rfl rfl
                                                      have q24 := @Iff.mp _ (¬Tropic.Cmp q3 (Q 510000001) horizonH q4) (@Iff.refl _) (Q_below 510000001)
                                                      have q25 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Ej j) (Q 510000001))
                                                      have q27 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Q 510000001) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Q 510000001))
                                                        fun h => horizonH) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                      have q30 := fun (q1 : ¬BelowHorizon (Ej j)) => have q7 := (fun (q6 : ¬Tropic.Cmp q3 (Ej j) horizonH q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q6) :);
                                                        have q12 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) q11 :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                                                        (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q5 q12 _ q20 (@Tropic.checked q3 _ _ 7 rfl rfl) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q22 (Classical.byContradiction q7) q11
                                                        (Tropic.Mag.leftMark _ _ _ _ q25) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q23 q24 q12 _ q26 q27 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q28) :)
                                                      exact Classical.byContradiction q30)
@[expose] def EjS (j : ℕ) : Scale := .of (Ej j) (Ej_below j)

theorem EjS_cmp (j : ℕ) :
    ((EjS j).v ≼ₐ[Ej j] 1) ∧ (Ej j ≼ₐ[(EjS j).v] 1) :=
  Scale.v_of _ _

example : EjS 10 < EjS 20 := by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 20 rfl)
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := Tropic.Step.one q4
                                 have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 10) (Ej 20) q5) (@Iff.refl _) q2
                                 let q7 := Scale.v (EjS 20)
                                 have q8 := Tropic.Step.cmp_link q4 q7 (Ej 20) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                 let q9 := Tropic.Step.cost q4 (Scale.v (EjS 10))
                                 let q10 := Tropic.Step.cost q4 q7
                                 let q11 := Q 510000000
                                 have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q13 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (EjS 10))) (Tropic.fork q4 4
                                                                    (Tropic.fork q4 3 (fun h => q10) fun h => q7) (Tropic.fork q4 5 (fun h => Ej 20) fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Ej 10) (Tropic.fork q4 8
                                   (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 10)) fun h => Ej 0)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Tropic.Op.sub q4 (Ej 0) q11) fun h => 2) (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 2 (Scale.v
                                   (EjS 10))) fun h => Tropic.Op.sub q4 2 q7))) }
                                 have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl)
                                 have q15 := Tropic.Mag.ofUnit _ _ (Ej 10) _ (Tropic.Mag.negUnit _ _ _ q14)
                                 have q19 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q13 _ (@Tropic.Lin.rscale q4 q13 _ _ (@Tropic.spot_intro q4 q13 11 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) 1 2
                                   (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 13 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q4 q13 4 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 11 _ 11 rfl rfl)
                                   (@Tropic.Op.subRow q4 _ q7)))
                                 have q21 := Tropic.spot_intro q4 q13 13 (Tropic.Op.sub q4 2 q7) 11 rfl rfl
                                 have q22 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q7)) (Tropic.Op.leSub q4 2 q7) (Scale.two_le (EjS 20))
                                 have q25 := fun (q18 : ¬Tropic.Promo q4 true q5 q7) => have q20 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 4 q7 11 rfl rfl) q18 :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 11 4))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q21 q22) :);
                                   (Tropic.Lin.finish q4 q13 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 11 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Pack.spot
                                      (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13)))))
                                      (Tropic.Lin.plus _ _ _ _ _ q19 _ q23) 1 (@Tropic.checked q4 q13 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                 have q26 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25)
                                 let q27 := Tropic.Step.two q4
                                 have q28 := Tropic.spot_intro q4 q13 2 (Scale.v (EjS 10)) 11 rfl rfl
                                 have q30 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
                                 have q31 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 10) q5) (@Iff.refl _) q30
                                 have q32 := Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q14)
                                 have q35 := fun (q33 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q33)
                                 have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 8 _ 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 7 (Ej 10) 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 9 _ 11 rfl rfl)
                                   (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 10 _ 11 rfl rfl) q11 _ (Tropic.spot_intro q4 q13 6 q11 11 rfl rfl) _ _
                                   (@Tropic.spot_intro q4 q13 9 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q11)))
                                 have q43 := Tropic.spot_intro q4 q13 8 (Tropic.Op.sub q4 (Ej 0) (Ej 10)) 11 rfl rfl
                                 have q44 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 10))) (Tropic.Op.leSub q4 (Ej 0) (Ej 10)) (@And.left _ _ (@Ej_trigger _))
                                 have q45 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q11)) (Tropic.Op.eqSub q4 (Ej 0) q11) (And.left (And.right (Ej_trigger 0)))
                                 have q46 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q4 q13 10 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ false q45)
                                 have q47 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q43 q44) (Tropic.Pack.spot (Nat.pow 11 10)) q46
                                 have q49 := fun (q39 : ¬Tropic.Promo q4 true q11 (Ej 10)) => have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 7 (Ej 10) 11 rfl rfl) q39 :); have q42 := (Tropic.Lin.plus _ _ _ _ _
                                   (Tropic.Lin.ofZero _ _ true q11 _ q40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q41 :);
                                   (Tropic.Lin.finish q4 q13 true q11 true (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.spot_intro q4 q13 6 q11 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.spot (Nat.pow 11 10)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q47) 0 (@Tropic.checked q4 q13 _ 11 rfl rfl) (@Iff.mp _ _
                                   (@Tropic.Op.ltNot q4 _ q11) (@And.left _ _ (@Q_large _))) :)
                                 have q50 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49)
                                 have q53 := fun (q51 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _))
                                   (Tropic.Step.of_zero q4 q11 true q51)
                                 have q54 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q13 6 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 7 (Ej 10) 11 rfl rfl) q50 q53 (Tropic.Mag.rootMark q4 q27)
                                 have q55 := @Iff.mp _ (¬Tropic.Cmp q4 q27 q11 q5) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                 have q56 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 11 6)))))) 11 rfl rfl
                                 have q58 := fun (q29 : Tropic.Cmp q4 q27 q9 q5) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) q29 q35
                                   (Tropic.Mag.rootMark q4 q27) :); have q37 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q9 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q32 _ q36) (@Tropic.checked q4 q13 _ 11 rfl rfl) :);
                                   have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 7 (Ej 10) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q31) q37 :);
                                   have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 6 q11 11 rfl rfl) q55 q8 _ (Tropic.Mag.plus _ _ _ _ q38 _ q54) q56 :);
                                   (Tropic.Mag.finish _ _ q57 :)
                                 have q59 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q13 0 q9 11 rfl rfl) _ _ q28 (Tropic.Step.cost_ub _ _ q58) q35 (Tropic.Mag.twoMark q4 (Ej 10))
                                 have q61 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q13 _ (@Tropic.Lin.rscale q4 q13 _ _ (@Tropic.spot_intro q4 q13 11 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) 1 2
                                   (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 12 _ 11 rfl rfl) _ _ q28 _ _ (@Tropic.spot_intro q4 q13 11 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                 have q62 := Tropic.spot_intro q4 q13 12 (Tropic.Op.sub q4 2 (Scale.v (EjS 10))) 11 rfl rfl
                                 have q63 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 10)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 10))) (Scale.two_le (EjS 10))
                                 have q66 := fun (q60 : ¬Tropic.Promo q4 true q5 (Scale.v (EjS 10))) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q28 q60)
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q62 q63) :);
                                   (Tropic.Lin.finish q4 q13 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 11 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.spot
                                      (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12)))))
                                      (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 1 (@Tropic.checked q4 q13 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                 have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
                                 have q68 := Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q27 _ _ q67 q8) (Tropic.Mag.rootMark q4 (Ej 10))
                                 have q69 := Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q59 _ q68)
                                 have q70 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q9 11 rfl rfl) _ q69 (@Tropic.checked q4 q13 _ 11 rfl rfl)
                                 have q75 := fun (q73 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q73)
                                 have q80 := fun (q72 : Tropic.Cmp q4 q27 q10 q5) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 3 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) q72 q75
                                   (Tropic.Mag.twoMark q4 (Ej 10)) :); have q77 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q13 3 q10 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q15 _ q76) (@Tropic.checked q4 q13 _ 11 rfl rfl) :);
                                   have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 5 (Ej 20) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6) q77 :);
                                   have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 5 (Ej 20) 11 rfl rfl) q6 q8 _ q78 (@Tropic.checked q4 q13 _ 11 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ q79 :)
                                 have q81 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q13 3 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q7 11 rfl rfl) (Tropic.Step.cost_ub _ _ q80) q75 (Tropic.Mag.twoMark q4 (Ej 10))
                                 have q85 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
                                 have q87 := fun (q1 : ¬EjS 10 < EjS 20) => have q17 := (fun (q16 : ¬Tropic.Cmp q4 (Scale.v (EjS 10)) q7 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q4 q13 4 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) (Classical.byContradiction q17) (Tropic.Step.cmp_link _ q27 _ _ q26 q8) q70 :);
                                   have q82 := (Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q71 _ q81) :); have q83 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ q82
                                   (@Tropic.checked q4 q13 _ 11 rfl rfl) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 5 (Ej 20) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) (And.right (EjS_cmp 20))
                                   (Tropic.Step.cmp_z _ _ _ _ q6) q83 :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 5 (Ej 20) 11 rfl rfl) q6 q8 _ q84 q85 :);
                                   (Tropic.Mag.finish _ _ q86 :)
                                 exact Classical.byContradiction q87)
example : hlog (Ej 40) ≺ hlog (Ej 41) := by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q3 := hlog (Ej 40)
                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                             let q6 := Tropic.Step.two q5
                                             let q7 := hlog (Q 510000000)
                                             let q8 := Tropic.Step.one q5
                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@logQ_large _)))
                                             have q12 := fun (q10 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
                                             let q16 : (Hy ℝ) := hnatCast (Ejbits 41)
                                             have q17 := Tropic.Op.scaleMul q5 2 (hlog (Ej 41)) (2 * hlog (Ej 41)) 1 2 rfl (Tropic.Op.castRow q5 2)
                                             let q18 : (Hy ℝ) := hnatCast (Qbits 510000000)
                                             let q19 := q18 ^ 41
                                             let q20 := q19 * q18
                                             let q21 := q18 ^ 40
                                             let q22 := q21 * q18
                                             let q23 := Tropic.Op.sub q5 q7 q18
                                             let q24 : (Hy ℝ) := hnatCast (Ejbits 40)
                                             let q25 := Tropic.Op.sub q5 q18 q24
                                             let q26 := Tropic.Op.sub q5 q24 (2 * q3)
                                             let q27 : (Tropic.Basis q5) := { base := 261, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => hlog (Ej 41))
                                                                                (Tropic.fork q5 3 (fun h => q3) fun h => q18))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q19) fun h => q20) (Tropic.fork q5 7 (fun h => q21)
                                                                                (Tropic.fork q5 8 (fun h => q22) fun h => q16)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q23) fun h => q24) (Tropic.fork q5 12
                                               (fun h => 2 * hlog (Ej 41)) (Tropic.fork q5 13 (fun h => Tropic.Op.sub q5 q16 (2 * hlog (Ej 41))) fun h => Tropic.Op.sub q5 q18 q16))) (Tropic.fork q5 17 (Tropic.fork q5 15 (fun h =>
                                               Tropic.Op.sub q5 q24 q22) (Tropic.fork q5 16 (fun h => q25) fun h => Tropic.Op.sub q5 q16 q20)) (Tropic.fork q5 18 (fun h => 2 * q3) (Tropic.fork q5 19 (fun h => q26) fun h =>
                                               Tropic.Op.sub q5 q3 q24)))) }
                                             have q28 := Tropic.spot_intro q5 q27 12 (2 * hlog (Ej 41)) 261 rfl rfl
                                             have q29 := Tropic.spot_intro q5 q27 2 (hlog (Ej 41)) 261 rfl rfl
                                             have q30 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q28 _ _ q29 _ _ q17)
                                             have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.radd q5 q27 _ _ (@Tropic.spot_intro q5 q27 13 _ 261 rfl rfl) _ _ q28 q16 _ (@Tropic.spot_intro q5 q27 9 q16 261 rfl rfl)
                                               (@Tropic.Op.subRow q5 q16 _))
                                             have q33 := Tropic.spot_intro q5 q27 13 (Tropic.Op.sub q5 q16 (2 * hlog (Ej 41))) 261 rfl rfl
                                             have q34 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q16 (2 * hlog (Ej 41)))) (Tropic.Op.leSub q5 q16 (2 * hlog (Ej 41))) (@And.right _ _ (@log_Ej_trigger _))
                                             have q39 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q27 _ (@Tropic.Lin.radd q5 q27 _ _ (@Tropic.spot_intro q5 q27 14 _ 261 rfl rfl) q16 _
                                               (@Tropic.spot_intro q5 q27 9 q16 261 rfl rfl) q18 _ (@Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) (@Tropic.Op.subRow q5 q18 q16)) _ (@Tropic.Lin.radd q5 q27 q23 _
                                               (@Tropic.spot_intro q5 q27 10 q23 261 rfl rfl) q18 _ (@Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) q7 _ (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) (@Tropic.Op.subRow q5 q7 q18)))
                                             have q42 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q18 q16)) (Tropic.Op.leSub q5 q18 q16) (@And.left _ _ (@And.right _ _ (@Ejbits_trigger _)))
                                             have q43 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q5 q27 14 _ 261 rfl rfl) q42
                                             have q44 := @Iff.mp _ (Tropic.Good q5 true true q23) (Tropic.Op.leSub q5 q7 q18) (@And.left _ _ (@Qbits_cmp _))
                                             have q45 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q27 10 q23 261 rfl rfl) q44
                                             have q46 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 14))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 10))) q45
                                             have q48 := fun (q38 : ¬Tropic.Cmp q5 q6 q7 q16) => have q40 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q27 9 q16 261 rfl rfl) q38 :);
                                               have q41 := (Tropic.Lin.plus _ _ _ _ _ q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 9))) q40 :);
                                               (Tropic.Lin.finish q5 q27 true q7 true (Tropic.Pack.spot (Nat.pow 261 1)) (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 14)) (Tropic.Pack.spot (Nat.pow 261 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 261 10)) (Tropic.Pack.spot (Nat.pow 261 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 9))))
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 10))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q46) 0
                                                  (@Tropic.checked q5 q27 _ 261 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q7) (@And.left _ _ (@logQ_large _))) :)
                                             have q51 := fun (q49 : Tropic.Good q5 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q7) (@And.left _ _ (@logQ_large _))
                                               (Tropic.Step.of_zero q5 q7 true q49)
                                             have q54 := fun (q37 : Tropic.Good q5 true true q16) => have q52 := (Tropic.Step.sign_zero q5 q16 (trop_hnatCast (Ejbits 41)) q37 :);
                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51 q52 :)
                                             have q56 := fun (q15 : ¬Tropic.Promo q5 true q16 (hlog (Ej 41))) => have q32 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 2)))
                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q29 q15) 2 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 13)))
                                               (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q33 q34) :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q31) _ q35 :);
                                               (Tropic.Lin.finish q5 q27 true q16 true (Tropic.Pack.spot (Nat.pow 261 9)) (@Tropic.spot_intro q5 _ 9 q16 261 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 261 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 261 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 261 13)) (Tropic.Pack.spot (Nat.pow 261 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 9))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 261 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 13))))) q36 0 (@Tropic.checked q5 q27 _ 261 rfl rfl) q54 :)
                                             have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
                                             have q58 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51
                                             have q63 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q24 q22) (@And.left _ _ (@Ejbits_trigger _)))
                                             have q64 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q5 q27 15 _ 261 rfl rfl) q63
                                             have q69 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q27 _ (@Tropic.Lin.radd q5 q27 q25 _ (@Tropic.spot_intro q5 q27 16 q25 261 rfl rfl) q24 _
                                               (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) q18 _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) (@Tropic.Op.subRow q5 q18 q24)) _ (@Tropic.Lin.radd q5 q27 q23 _
                                               (Tropic.spot_intro q5 q27 10 q23 261 rfl rfl) q18 _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) q7 _ (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) (@Tropic.Op.subRow q5 q7 q18)))
                                             have q72 := @Iff.mp _ (Tropic.Good q5 true true q25) (Tropic.Op.leSub q5 q18 q24) (@And.left _ _ (@And.right _ _ (@Ejbits_trigger _)))
                                             have q73 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q27 16 q25 261 rfl rfl) q72
                                             have q74 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 16))) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 10))) q45
                                             have q76 := fun (q68 : ¬Tropic.Cmp q5 q6 q7 q24) => have q70 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) q68 :);
                                               have q71 := (Tropic.Lin.plus _ _ _ _ _ q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 11))) q70 :);
                                               (Tropic.Lin.finish q5 q27 true q7 true (Tropic.Pack.spot (Nat.pow 261 1)) (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 16)) (Tropic.Pack.spot (Nat.pow 261 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 261 10)) (Tropic.Pack.spot (Nat.pow 261 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 11))))
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 10))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q74) 0
                                                  (@Tropic.checked q5 q27 _ 261 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q7) (@And.left _ _ (@logQ_large _))) :)
                                             have q79 := fun (q67 : Tropic.Good q5 true true q24) => have q77 := (Tropic.Step.sign_zero q5 q24 (trop_hnatCast (Ejbits 40)) q67 :);
                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) q51 q77 :)
                                             have q81 := fun (q61 : ¬Tropic.Cmp q5 q6 q24 q22) => have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q27 8 q22 261 rfl rfl) q61 :); have q65 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 8))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 15))) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _
                                               (@Tropic.Lin.ofZero q5 q27 _ q24 _ (@Tropic.Lin.radd q5 q27 _ _ (@Tropic.spot_intro q5 q27 15 _ 261 rfl rfl) q22 _ (@Tropic.spot_intro q5 q27 8 q22 261 rfl rfl) q24 _
                                               (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) (@Tropic.Op.subRow q5 q24 q22))) _ q65 :);
                                               (Tropic.Lin.finish q5 q27 true q24 true (Tropic.Pack.spot (Nat.pow 261 11)) (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 261 15)) (Tropic.Pack.spot (Nat.pow 261 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 8)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 15))))) q66 0 (@Tropic.checked q5 q27 _ 261 rfl rfl) q79 :)
                                             have q82 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) q51
                                             have q85 := fun (q60 : Tropic.Good q5 false false q18) => have q83 := (Tropic.Step.prod_left q5 q21 q18 q22 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q18 q21 39 rfl) q60) :);
                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q82 q83 :)
                                             have q86 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 5 q19 261 rfl rfl) _ rfl q85
                                             have q87 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q86)
                                             have q92 := fun (q89 : Tropic.Good q5 false false q19) => have q90 := (Tropic.Step.prod_left q5 q21 q18 q22 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q18 q21 39 rfl) (@Iff.mp _ _
                                               (@Tropic.Step.pow_zero_link q5 q18 q19 40 rfl) q89)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q82 q90 :)
                                             have q93 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q27 5 q19 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 6 q20 261 rfl rfl) rfl
                                               (Tropic.Step.prod_nz q5 q19 q18 q20 rfl q92 q85)
                                             have q94 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q93)
                                             have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q27 q6 _ (@Tropic.Mag.ofPow q5 q27 q18 _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) q21 _
                                               (@Tropic.spot_intro q5 q27 7 q21 261 rfl rfl) 40 rfl q85)) _ (@Tropic.Mag.ofUnit q5 q27 q6 _ (@Tropic.Mag.ofMul q5 q27 q21 _ (@Tropic.spot_intro q5 q27 7 q21 261 rfl rfl) q18 _
                                               (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) q22 _ (Tropic.spot_intro q5 q27 8 q22 261 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q6 q24 q22 (Classical.byContradiction q81) q82)))
                                             have q97 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q27 9 q16 261 rfl rfl) _ _ q29 q57 q58 (Tropic.Mag.rootMark q5 q6)
                                             have q103 := fun (q98 : ¬Tropic.Cmp q5 q6 q7 q18) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 4))) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 10))) q45 :); have q101 := (Tropic.Lin.plus _ _ _ _ _
                                               (@Tropic.Lin.ofZero q5 q27 _ q7 _ (@Tropic.Lin.radd q5 q27 q23 _ (Tropic.spot_intro q5 q27 10 q23 261 rfl rfl) q18 _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) q7 _
                                               (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) (@Tropic.Op.subRow q5 q7 q18))) _ q100 :);
                                               (Tropic.Lin.finish q5 q27 true q7 true (Tropic.Pack.spot (Nat.pow 261 1)) (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 261 10)) (Tropic.Pack.spot (Nat.pow 261 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 4)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 10))))) q101 0 (@Tropic.checked q5 q27 _ 261 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q7) (@And.left _ _
                                               (@logQ_large _))) :)
                                             have q104 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) (Classical.byContradiction q103) q51
                                               (Tropic.Mag.rootMark q5 q6)
                                             have q106 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q5 q27 _ (@Tropic.Lin.radd q5 q27 _ _ (@Tropic.spot_intro q5 q27 17 _ 261 rfl rfl) q20 _
                                               (Tropic.spot_intro q5 q27 6 q20 261 rfl rfl) q16 _ (Tropic.spot_intro q5 q27 9 q16 261 rfl rfl) (@Tropic.Op.subRow q5 q16 q20)))
                                             have q108 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q16 q20) (@And.left _ _ (@Ejbits_trigger _)))
                                             have q109 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q5 q27 17 _ 261 rfl rfl) q108
                                             have q112 := Tropic.Step.prod_sign q5 q19 q18 q20 rfl false false (@Iff.mpr _ _ (@Tropic.Step.pow_odd q5 q18 q19 20 rfl _) (@trop_hnatCast _)) (trop_hnatCast (Qbits 510000000))
                                             have q114 := fun (q111 : Tropic.Good q5 true true q20) => Tropic.Step.prod_nz q5 q19 q18 q20 rfl q92 q85 (Tropic.Step.sign_zero _ _ q112 q111)
                                             have q116 := fun (q105 : ¬Tropic.Cmp q5 q6 q20 q16) => have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q27 9 q16 261 rfl rfl) q105 :);
                                               have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 9))) q107 (Tropic.Pack.spot (Nat.pow 261 17)) q109 :);
                                               (Tropic.Lin.finish q5 q27 true q20 true (Tropic.Pack.spot (Nat.pow 261 6)) (Tropic.spot_intro q5 q27 6 q20 261 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 261 17)) (Tropic.Pack.spot (Nat.pow 261 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 261 9))) (Tropic.Pack.spot (Nat.pow 261 17)))) (Tropic.Lin.plus _ _ _ _ _ q106 _ q110) 0 (@Tropic.checked q5 q27 _ 261 rfl rfl) q114 :)
                                             have q117 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 6 q20 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 9 q16 261 rfl rfl) (Classical.byContradiction q116)
                                               (Tropic.Step.prod_nz q5 q19 q18 q20 rfl q92 q85) (Tropic.Mag.rootMark q5 q6)
                                             have q118 := Tropic.Mag.plus _ _ _ _ q97 _ (Tropic.Mag.plus _ _ _ _ q104 _ q117)
                                             have q120 := Tropic.Op.scaleMul q5 2 q3 (2 * q3) 1 2 rfl (Tropic.Op.castRow q5 2)
                                             have q121 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q27 18 (2 * q3) 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 3 q3 261 rfl rfl) _ _ q120
                                             have q122 := Tropic.Lin.rzPlus _ _ _ q121 _ (@Tropic.Lin.rzNeg q5 q27 _ (@Tropic.Lin.radd q5 q27 q26 _ (@Tropic.spot_intro q5 q27 19 q26 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 18
                                               (2 * q3) 261 rfl rfl) q24 _ (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) (@Tropic.Op.subRow q5 q24 _)))
                                             have q123 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q27 _ (@Tropic.Lin.radd q5 q27 q25 _ (Tropic.spot_intro q5 q27 16 q25 261 rfl rfl) q24 _
                                               (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) q18 _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) (@Tropic.Op.subRow q5 q18 q24))) _ (@Tropic.Lin.rzNeg q5 q27 _ (@Tropic.Lin.radd q5 q27 q23 _
                                               (Tropic.spot_intro q5 q27 10 q23 261 rfl rfl) q18 _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) q7 _ (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) (@Tropic.Op.subRow q5 q7 q18)))
                                             have q124 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzPlus _ _ _ q122 _ q123)
                                             have q129 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q27 _ (@Tropic.Lin.radd q5 q27 _ _ (@Tropic.spot_intro q5 q27 20 _ 261 rfl rfl) q24 _
                                               (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) q3 _ (Tropic.spot_intro q5 q27 3 q3 261 rfl rfl) (@Tropic.Op.subRow q5 q3 q24)) 2) _ (@Tropic.Lin.rzPlus q5 q27 _
                                               (@Tropic.Lin.rzNeg q5 q27 _ q121) _ (@Tropic.Lin.radd q5 q27 q26 _ (Tropic.spot_intro q5 q27 19 q26 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 18 (2 * q3) 261 rfl rfl) q24 _
                                               (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) (@Tropic.Op.subRow q5 q24 _)))
                                             have q131 := Tropic.spot_intro q5 q27 20 (Tropic.Op.sub q5 q3 q24) 261 rfl rfl
                                             have q132 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q3 q24)) (Tropic.Op.leSub q5 q3 q24) (@And.left _ _ (@log_Ej_trigger _))
                                             have q133 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 20))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q131 q132) 2
                                             have q142 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 8 q22 261 rfl rfl) (Classical.byContradiction q81) q82
                                               (Tropic.Mag.rootMark q5 q6)
                                             have q152 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzPlus q5 q27 _ (@Tropic.Lin.radd q5 q27 q25 _ (Tropic.spot_intro q5 q27 16 q25 261 rfl rfl) q24 _
                                               (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) q18 _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) (@Tropic.Op.subRow q5 q18 q24)) _ (@Tropic.Lin.radd q5 q27 q23 _
                                               (Tropic.spot_intro q5 q27 10 q23 261 rfl rfl) q18 _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) q7 _ (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) (@Tropic.Op.subRow q5 q7 q18)))
                                             have q157 := fun (q155 : ¬Tropic.Good q5 true false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q7) (@And.left _ _ (@logQ_large _))
                                               (Tropic.Step.sign_cover _ _ q155)
                                             have q158 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) (Classical.byContradiction q157)
                                             have q159 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q5 q27 10 q23 261 rfl rfl) q44
                                             have q160 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 261 1)) q158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 10))) q159
                                             have q173 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q27 0 q8 261 rfl rfl)
                                             have q174 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q6 _ q173) 41
                                             have q187 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzPlus q5 q27 _ (@Tropic.Lin.radd q5 q27 q25 _ (Tropic.spot_intro q5 q27 16 q25 261 rfl rfl) q24 _
                                               (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) q18 _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) (@Tropic.Op.subRow q5 q18 q24)) _ (@Tropic.Lin.radd q5 q27 q23 _
                                               (Tropic.spot_intro q5 q27 10 q23 261 rfl rfl) q18 _ (Tropic.spot_intro q5 q27 4 q18 261 rfl rfl) q7 _ (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) (@Tropic.Op.subRow q5 q7 q18)))
                                             have q190 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q5 q27 16 q25 261 rfl rfl) q72
                                             have q191 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) (Classical.byContradiction q157)
                                             have q192 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 16))) q190 (Tropic.Pack.spot (Nat.pow 261 1)) q191
                                             have q202 := Tropic.checked q5 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 0)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 261 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 261 4)) 41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 5))))))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 5)) (Tropic.Pack.spot (Nat.pow 261 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 6)))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 261 4)) 40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 261 7)) (Tropic.Pack.spot (Nat.pow 261 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 261 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 4)) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 261 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 261 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 8)) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 261 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 10))))))))) 261 rfl rfl
                                             have q204 := fun (q1 : ¬Much 2 q3 (hlog (Ej 41))) => have q14 := (fun (q13 : ¬Tropic.Cmp q5 q6 (hlog (Ej 41)) q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :);
                                               have q59 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q5 q27 3 q3 261 rfl rfl) (Classical.byContradiction q14) (Tropic.Step.cmp_link _ q6 _ _ q57 q58)
                                               (Tropic.Mag.rootMark q5 q6) :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q6 _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q8 261 rfl rfl))) _
                                               (Tropic.Mag.plus _ _ _ _ q59 _ q87) :); have q96 := (Tropic.Mag.plus _ _ _ _ q88 _ (Tropic.Mag.plus _ _ _ _ q94 _ q95) :); have q126 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q14) (Tropic.Step.cmp_link _ q6 _ _ q57 q58) :); have q146 := (fun (q125 : Tropic.Cmp q5 q6 q3 q26) => have q127 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q5 q27 3 q3 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 19 q26 261 rfl rfl) q125 q126 (Tropic.Mag.rootMark q5 q6) :); have q138 := (fun
                                               (q136 : Tropic.Good q5 true false q26) => have q137 := (Tropic.Step.sign_zero _ _ q136 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q24 _) (@And.right _ _ (@log_Ej_trigger _))) :);
                                               (Tropic.Step.cmp_link _ _ _ _ q125 q126 q137 :) :); have q140 := (fun (q128 : ¬Tropic.Cmp q5 q6 q26 q24) => have q130 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) q128 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 11))) q130 _ q133 :);
                                               have q135 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q129) _ q134 :); (Tropic.Lin.finish q5 q27 true q26 false (Tropic.Pack.spot (Nat.pow 261 19))
                                               (Tropic.spot_intro q5 q27 19 q26 261 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 20)) (Tropic.Pack.spot
                                               (Nat.pow 261 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 261 18)) 1)
                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 261 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 19)) (Tropic.Pack.spot (Nat.pow 261 18)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 11))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 261 20))) 2))) q135 0 (@Tropic.checked q5 q27 _ 261 rfl rfl) q138 :) :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 19 q26 261 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) (Classical.byContradiction q140) (Tropic.Step.cmp_link _ _ _ _ q125 q126) (Tropic.Mag.rootMark q5 q6) :);
                                               have q143 := (Tropic.Mag.plus _ _ _ _ q127 _ (Tropic.Mag.plus _ _ _ _ q141 _ q142) :); have q144 := (Tropic.Mag.plus _ _ _ _ q96 _ (Tropic.Mag.plus _ _ _ _ q118 _ q143) :);
                                               have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 0 q8 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) q9 q12 _ q144
                                               (@Tropic.checked q5 q27 _ 261 rfl rfl) :); (Tropic.Mag.finish _ _ q145 :) :); have q147 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q27 19 q26 261 rfl rfl) q146 :);
                                               have q148 := (Tropic.Lin.plus _ _ _ _ _ q124 (Tropic.Pack.spot (Nat.pow 261 19)) q147 :); have q170 := (fun (q149 : Tropic.Cmp q5 q6 q3 q25) => have q150 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q5 q27 3 q3 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 16 q25 261 rfl rfl) q149 q126 (Tropic.Mag.rootMark q5 q6) :); have q163 := (fun
                                               (q161 : Tropic.Good q5 true false q25) => Tropic.Step.cmp_link _ _ _ _ q149 q126 (Tropic.Step.sign_zero _ _ q161 q72) :); have q165 := (fun (q151 : ¬Tropic.Cmp q5 q6 q25 q24) =>
                                               have q153 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) q151 :); have q154 := (Tropic.Lin.plus _ _ _ _ _ q152 (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 261 11))) q153 :); (Tropic.Lin.finish q5 q27 true q25 false (Tropic.Pack.spot (Nat.pow 261 16)) (Tropic.spot_intro q5 q27 16 q25 261 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 16)) (Tropic.Pack.spot (Nat.pow 261 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 4))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 10)) (Tropic.Pack.spot (Nat.pow 261 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 1))))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 261 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 10))))) (Tropic.Lin.plus _ _ _ _ _ q154 _ q160) 0
                                               (@Tropic.checked q5 q27 _ 261 rfl rfl) q163 :) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 16 q25 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl)
                                               (Classical.byContradiction q165) (Tropic.Step.cmp_link _ _ _ _ q149 q126) (Tropic.Mag.rootMark q5 q6) :); have q167 := (Tropic.Mag.plus _ _ _ _ q150 _ (Tropic.Mag.plus _ _ _ _ q142 _ q166) :);
                                               have q168 := (Tropic.Mag.plus _ _ _ _ q96 _ (Tropic.Mag.plus _ _ _ _ q118 _ q167) :); have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 0 q8 261 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) q9 q12 _ q168 (@Tropic.checked q5 q27 _ 261 rfl rfl) :); (Tropic.Mag.finish _ _ q169 :) :); have q171 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                               (Tropic.spot_intro q5 q27 16 q25 261 rfl rfl) q170 :); have q175 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q174 _ q59) _ (@Tropic.Mag.plus q5 q27 q6 _ q87 _ q94) :);
                                               have q178 := (fun (q172 : Tropic.Cmp q5 q6 q3 q7) => have q176 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q27 q6 _ (@Tropic.Mag.times q5 q27 q6 _ (@Tropic.Mag.strong q5 q27 q6 q6 q8 _
                                               (Tropic.spot_intro q5 q27 0 q8 261 rfl rfl) q7 _ (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) q9 q12) 40) _ q97) _ (@Tropic.Mag.plus q5 q27 q6 _ (@Tropic.Mag.times q5 q27 q6 _ q104 42) _
                                               (@Tropic.Mag.plus q5 q27 q6 _ q117 _ (@Tropic.Mag.weak q5 q27 q6 q6 q3 _ (Tropic.spot_intro q5 q27 3 q3 261 rfl rfl) q7 _ (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) q172 q126
                                               (Tropic.Mag.rootMark q5 q6)))) :); have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 0 q8 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) q9 q12 _
                                               (Tropic.Mag.plus _ _ _ _ q175 _ q176) (@Tropic.checked q5 q27 _ 261 rfl rfl) :); (Tropic.Mag.finish _ _ q177 :) :); have q179 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                               (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) q178 :); have q184 := (fun (q119 : ¬Tropic.Cmp q5 q6 q3 q23) => have q180 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                               (Tropic.spot_intro q5 q27 10 q23 261 rfl rfl) q119 :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 1))) q179 (Tropic.Pack.spot
                                               (Nat.pow 261 10)) q180 :); have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 261 16)) q171 _ q181 :); (Tropic.Lin.finish q5 q27 false q3 true (Tropic.Pack.spot (Nat.pow 261 3))
                                               (Tropic.spot_intro q5 q27 3 q3 261 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 261 18)) 1)
                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 261 3)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 19)) (Tropic.Pack.spot
                                               (Nat.pow 261 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 16))
                                               (Tropic.Pack.spot (Nat.pow 261 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 10))
                                               (Tropic.Pack.spot (Nat.pow 261 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 1))))))) (Tropic.Pack.spot (Nat.pow 261 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 16))
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 1))) (Tropic.Pack.spot (Nat.pow 261 10))))) (Tropic.Lin.plus _ _ _ _ _ q148 _ q182) 1
                                               (@Tropic.checked q5 q27 _ 261 rfl rfl) q126 :) :); have q185 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 3 q3 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 10 q23 261 rfl rfl)
                                               (Classical.byContradiction q184) q126 (Tropic.Mag.rootMark q5 q6) :); have q195 := (fun (q193 : Tropic.Good q5 true false q23) => Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q184) q126 (Tropic.Step.sign_zero _ _ q193 q44) :); have q197 := (fun (q186 : ¬Tropic.Cmp q5 q6 q23 q24) => have q188 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) q186 :); have q189 := (Tropic.Lin.plus _ _ _ _ _ q187 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 11))) q188 :);
                                               (Tropic.Lin.finish q5 q27 true q23 false (Tropic.Pack.spot (Nat.pow 261 10)) (Tropic.spot_intro q5 q27 10 q23 261 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 16)) (Tropic.Pack.spot (Nat.pow 261 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 4)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 261 10)) (Tropic.Pack.spot (Nat.pow 261 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 1))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 261 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 261 16))) (Tropic.Pack.spot (Nat.pow 261 1)))) (Tropic.Lin.plus _ _ _ _ _ q189 _ q192) 0
                                               (@Tropic.checked q5 q27 _ 261 rfl rfl) q195 :) :); have q198 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q184) q126 :); have q199 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q5 q27 10 q23 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 11 q24 261 rfl rfl) (Classical.byContradiction q197) q198 (Tropic.Mag.rootMark q5 q6) :);
                                               have q200 := (Tropic.Mag.plus _ _ _ _ q185 _ (Tropic.Mag.plus _ _ _ _ q142 _ q199) :); have q201 := (Tropic.Mag.plus _ _ _ _ q96 _ (Tropic.Mag.plus _ _ _ _ q118 _ q200) :);
                                               have q203 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 0 q8 261 rfl rfl) _ _ (Tropic.spot_intro q5 q27 1 q7 261 rfl rfl) q9 q12 _ q201 q202 :); (Tropic.Mag.finish _ _ q203 :)
                                             exact Classical.byContradiction q204)

end OAI.NumberTheory.RankCircuits.ScaleSeq
