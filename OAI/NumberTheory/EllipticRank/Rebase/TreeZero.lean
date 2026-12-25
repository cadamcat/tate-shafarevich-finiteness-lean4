-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Arbor
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

section
variable {G : Scale} {I J : NSA.Obj} [Testable I] [G.Small J]
variable (w f : I → G.R)

theorem tree_zero
    (pos : ∀ i, 0 < w i) (bound : ∀ i, w i + 1 < G.res (hcard J))
    (step : ∀ i, f i ≤ 0 ∨ ∃ c : J ⟶ᵢ I, (∀ t, w (c t) = w i + 1) ∧
      (G.res (hcard J) - 1) * f i ≤ Scale.sum (fun t => f (c t)))
    (x : I)
    (lw : Legal w) (lf : Legal f) : f x ≤ 0 := by
  by_contra! hx
  have : Nonempty I := ⟨x⟩
  obtain ⟨i,h⟩ := Legal.exists_max (f := fun i => w i * f i) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (lw J) a)) (Plot.app (lf J) a))
  have ff := pos_of_mul_pos_right ((mul_pos (pos x) hx).trans_le (h x)) (pos i).le
  obtain ⟨c,e,s⟩ := (step i).resolve_left (not_le.mpr ff)
  have u : (w i + 1) * ((G.res (hcard J) - 1) * f i) ≤
      G.res (hcard J) * (w i * f i) := by
    apply le_trans (mul_le_mul_of_nonneg_left s (by linarith [pos i]))
    rw [← Scale.sum_mul _ (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (lf J_1) (Plot.app (legal_ieval_const c J_1) a)), ← Scale.sum_const]
    apply Scale.sum_mono (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Scale.legal_mul J_1) (legal_auto (w i + 1) J_1)) (Plot.app (lf J_1) (Plot.app (legal_ieval_const c J_1) a)))
      (by exact fun I => plot_fun fun J_1 r x a => legal_auto (w i * f i) J_1)
    intro t; rw [← e t]; exact h (c t)
  linarith [mul_lt_mul_of_pos_right (bound i) ff]

end

namespace Arbor

abbrev depth := SlackN 4
abbrev degree := SlackN 3
abbrev Nodes := Leaf depth degree
abbrev Fork := HFin degree

theorem degree_pos : 0 < degree := by
  have p : (0 : ℝˢ) < SlackN 3 := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := Slack 3
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast (SlackN 3)) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast (SlackN 3)) }) 0
                                        (Tropic.Op.sub q4 (hnatCast (SlackN 3)) q2) 7 rfl rfl
                                      have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast (SlackN 3)) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast (SlackN 3)) }) 1 q2 7 rfl rfl
                                      have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast (SlackN 3)) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast (SlackN 3)) }) 2 (hnatCast
                                        (SlackN 3)) 7 rfl rfl
                                      have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q4 (hnatCast (SlackN 3)) q2)
                                      have q9 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                      have q13 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q2) (@SlackN_cast _))
                                      have q16 := fun (q1 : @Not (@LT.lt (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast (SlackN 3)))) => have q11 := (fun (q10 : ¬Tropic.Good q4 true true (hnatCast (SlackN 3))) => q1 (@Iff.mpr _ _
                                        (@Tropic.Op.ltNot q4 _ _) q10) :); have q12 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q7 (Classical.byContradiction q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 7 2))) q12 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q5 q13) :);
                                        (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast (SlackN 3)) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast (SlackN 3)) }) true q2 true
                                           (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot
                                           (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0))))
                                           (Tropic.Lin.plus _ _ _ _ _ q9 _ q14) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Slack_growth _))) :)
                                      exact Classical.byContradiction q16)
  unfold degree; (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℝ _ 0 (Nat.cast capture)) → @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := SlackN 3
                     have q20 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q18 := (fun
                       (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q4) _ (fun i => Nat.cast (q2 i)) q5 q7 :); have q9 := (Transfer.Prog.tr_readProp _
                       (fun ρ => ρ.1.2 < ρ.2) _ _ q8 :); have q17 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q10.run i)))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _
                       (fun i => 0) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage ℕ 0) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q10.run i)) q12 (Rep.reidx q3 q10) :);
                       have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0 _ (q11 q15)) :); (Transfer.doneBase q10.stage _ q16 :) :);
                       (Transfer.dischargeProof _ _ _ p _ q9 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                     exact Transfer.doneClose _ _ q20); clear p; intro capture p); exact_mod_cast p

instance : Nonempty Fork := by
  have p := degree_pos
  (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → Nonempty (Fin capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q13 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 (SlackN 3) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ degree _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q12 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.tr_nonempty Fork _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q8 q10)) :); (Transfer.doneBase q7.stage _ q11 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
      exact Transfer.doneClose _ _ q15); clear p; intro capture p); exact ⟨⟨0,p⟩⟩

set_option maxHeartbeats 4000000 in
instance : Testable Nodes := by
  have r : ((degree^depth : ℕˢ) : ℝˢ) ≤ Cloud 2 := by
    have e : ((degree^depth : ℕˢ) : ℝˢ) =
        hexp ((depth : ℝˢ)*hlog degree) := by
      have p := degree_pos
      (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → ∀ (capture_1 : ℕ), Nat.cast (capture ^ capture_1) = Real.exp (Nat.cast capture_1 * Real.log (Nat.cast capture)) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q11 := @hnatCast._proof_1 ℝ Real.instNatCast (degree ^ depth :)
          let q14 : (Hy ℝ) := hnatCast degree
          let q15 := hnatCast depth * hlog q14
          have q16 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast depth) (hlog q14)
          have q36 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q34 := (fun
            (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (SlackN 3) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ degree _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
            have q33 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ degree _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
            (Rep.reidx q3 q7) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast degree) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q14 _ (fun i => Nat.cast (q2
            (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q14) _ q22 :); have q31 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage (SlackN 4) q9) =>
            have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow degree depth) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q9 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
            (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ _ q2 q3 q7)) q10) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (degree ^ depth :) _ (fun i => q2 (q7.run i) ^ q9 i :)
            (@Transfer.Prog.models_empty q7.stage) q12 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ depth _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hnatCast._proof_1 ℝ Real.instNatCast depth) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast depth) _ (fun i => Nat.cast (q9 i)) (@Transfer.Prog.models_empty q7.stage) q18 :);
            have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q14) _ (fun i => Real.log (Nat.cast (q2 (q7.run i)))) q19 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q15 _ (fun i => Nat.cast
            (q9 i) * Real.log (Nat.cast (q2 (q7.run i)))) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q24) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q15) _ q25 :);
            have q27 := (Transfer.tr_eq _ _ ((hnatCast (degree ^ depth) : (Hy ℝ)) :) (hexp q15) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q13) q26 :); have q29 := (fun (q28 : ShelfModel.Sample) => q0 _ (q8 q28) (q9 q28) :);
            (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q27 q29) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q31 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q33 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
          exact Transfer.doneClose _ _ q36); clear p; intro capture p capture)
      rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
      push_cast; rfl
    rw [e]
    have h : (SlackN 4 : ℝˢ)*hlog degree ≤ Slack 2 := by
      change (SlackN 4 : ℝˢ)*hlog (Slack 3) ≤ _
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Hy ℝ) := hnatCast (SlackN 4)
       let q3 := hlog (Slack 3)
       let q4 := q2 * q3
       let q5 := Slack 2
       have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
       let q9 := Tropic.Step.one q8
       have q11 := fun (q6 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
       let q13 := Slack 4
       let q14 := hlog (Q 510000000)
       let q15 : (Hy ℝ) := hnatCast idx
       let q16 := q15 ^ 3
       let q17 := q14 / q16
       let q18 := Tropic.Op.sub q8 (q3 + 1) q17
       let q19 := Q 0
       let q20 : (Tropic.Basis q8) := { base := 37, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q5) (Tropic.fork q8 2 (fun h => q2) (Tropic.fork q8 3 (fun h => q3) fun h => q4)))
                                          (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => Tropic.Step.cost q8 q13) (Tropic.fork q8 6 (fun h => q13) fun h => q18)) (Tropic.fork q8 8 (fun h => Tropic.Op.sub q8 q4 q5) (Tropic.fork q8 9 (fun h =>
                                          Tropic.Op.sub q8 q2 q13) fun h => q3 + 1)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q17) fun h => q15) (Tropic.fork q8 13 (fun h => q16) (Tropic.fork q8 14 (fun h =>
         Tropic.Op.inv q8 q16) fun h => q14))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => Tropic.Step.cost q8 q14) (Tropic.fork q8 17 (fun h => q19) fun h => Tropic.Step.cost q8 q19)) (Tropic.fork q8 19 (fun h => Q 509999999)
         (Tropic.fork q8 20 (fun h => Tropic.Step.cost q8 (Q 509999999)) fun h => Tropic.Op.sub q8 q3 q17)))) }
       have q21 := Tropic.spot_intro q8 q20 8 (Tropic.Op.sub q8 q4 q5) 37 rfl rfl
       have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q8 q20 1 q5 37 rfl rfl) _ _ (Tropic.spot_intro q8 q20 4 q4 37 rfl rfl) (Tropic.Op.subRow q8 q4 q5)
       have q23 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q22)
       have q33 := Slack_gap (@Nat.le_of_ble_eq_true (Nat.succ 2) 4 rfl)
       have q34 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q5 q9) (@Iff.refl _) q33
       let q35 := Tropic.Step.two q8
       have q38 := Tropic.spot_intro q8 q20 5 (Tropic.Step.cost q8 q13) 37 rfl rfl
       have q39 := Tropic.Mag.marked _ _ _ _ _ q38 (Tropic.Mag.rootMark q8 q13)
       let q41 := Tropic.Step.zero q8
       have q43 := fun (q40 : Tropic.Good q8 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q8 true true q13) (Tropic.Op.ltNot q8 q41 q13) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q8 q13 true q40)
       have q44 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q20 6 q13 37 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q8 q13) q43 (Tropic.Mag.twoMark q8 q13)
       have q46 := Tropic.Mag.plus _ _ _ _ q39 _ q44
       have q50 := Tropic.spot_intro q8 q20 9 (Tropic.Op.sub q8 q2 q13) 37 rfl rfl
       have q51 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q2 q13) (@SlackN_cast _))
       have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q3 _ (Tropic.spot_intro q8 q20 3 q3 37 rfl rfl) q9 _ (@Tropic.spot_intro q8 q20 0 q9 37 rfl rfl) _ _
         (@Tropic.spot_intro q8 q20 10 _ 37 rfl rfl) rfl)) _ (@Tropic.Lin.radd q8 q20 q18 _ (Tropic.spot_intro q8 q20 7 q18 37 rfl rfl) q17 _ (@Tropic.spot_intro q8 q20 11 q17 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 10 _ 37 rfl rfl)
         (@Tropic.Op.subRow q8 _ q17))
       have q68 := fun (q66 : ¬Tropic.Good q8 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q66)
       have q69 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q8 q20 0 q9 37 rfl rfl) (Classical.byContradiction q68)
       have q70 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q65) (Tropic.Pack.spot (Nat.pow 37 0)) q69
       have q73 := Tropic.Step.inv_good q8 q16 (Tropic.Op.inv q8 q16) rfl false false
       have q78 := fun (q72 : Tropic.Good q8 false false q15) => have q74 := (@Iff.mpr (Tropic.Good q8 false false q16) (Tropic.Good q8 false false q15) (Tropic.Step.pow_zero_link q8 q15 q16 2 rfl) q72 :); have q75 := (Iff.mp
         (@Tropic.Step.inv_good q8 q16 _ rfl _ _) (Tropic.Step.of_zero _ _ true (Iff.mpr q73 q74)) :); have q76 := (Iff.mp (Tropic.Step.pow_odd q8 q15 q16 1 rfl true) q75 :);
         (@Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q41 q15) (@And.left _ _ idx_growth) q76 :)
       have q79 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q20 12 q15 37 rfl rfl) _ _ (Tropic.spot_intro q8 q20 13 q16 37 rfl rfl) _ rfl q78
       let q80 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q13 q14) q19) (Q 509999999)
       have q81 := Tropic.Mag.ofUnit _ _ q80 _ (Tropic.Mag.negUnit _ _ _ q79)
       have q87 := fun (q84 : Tropic.Good q8 false false q16) => have q85 := (Iff.mp (Tropic.Step.pow_odd q8 q15 q16 1 rfl true) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q16 _ rfl _ _) (@Tropic.Step.of_zero q8 _ _ (@Iff.mpr _ _ q73 q84))) :);
         (@Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q41 q15) (@And.left _ _ idx_growth) q85 :)
       have q88 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q20 13 q16 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 14 _ 37 rfl rfl) rfl q87
       have q89 := Tropic.Mag.ofUnit _ _ q80 _ (Tropic.Mag.negUnit _ _ _ q88)
       have q92 := fun (q90 : Tropic.Good q8 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 q41 q14) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q8 q14 true q90)
       have q95 := fun (q93 : Tropic.Good q8 false false (Tropic.Op.inv q8 q16)) => @Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q41 q15) (@And.left _ _ idx_growth) (@Iff.mp _ _
         (Tropic.Step.pow_odd q8 q15 q16 1 rfl true) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q16 _ rfl _ _) (@Tropic.Step.of_zero q8 _ _ q93)))
       have q96 := Tropic.Step.prod_nz q8 q14 (Tropic.Op.inv q8 q16) q17 (Tropic.Op.divRow q8 q14 q16) q92 q95
       have q97 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q20 15 q14 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 14 _ 37 rfl rfl) _ _ (Tropic.spot_intro q8 q20 11 q17 37 rfl rfl) (Tropic.Op.divRow q8 q14 q16) q96
       have q98 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q80 _ q19 (@Tropic.Mag.leftMark q8 q80 _ _ (@Tropic.Mag.rootMark q8 q80)))
       have q99 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 16 _ 37 rfl rfl) q98
       have q100 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q80 _ q97) _ q99
       have q102 := Tropic.Mag.strong _ _ q80 _ _ _ (Tropic.spot_intro q8 q20 0 q9 37 rfl rfl) _ _ (Tropic.spot_intro q8 q20 12 q15 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth))) q11
       have q103 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q80 _ q19 (@Tropic.Mag.leftMark q8 q80 _ _ (@Tropic.Mag.rootMark q8 q80)))
       have q104 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q102 3) _ (Tropic.Mag.marked _ _ _ _ _ q38 q103)
       have q105 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q20 q80 q35 q14 _ (Tropic.spot_intro q8 q20 15 q14 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 16 _ 37 rfl rfl) (@Tropic.Step.cost_lb q8 q14) q92
         (@Tropic.Mag.twoMark q8 q80)) _ q104
       have q114 := @Iff.mp _ (¬Tropic.Cmp q8 q14 q19 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
       have q115 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q20 0 q9 37 rfl rfl)
       have q116 := Tropic.spot_intro q8 q20 18 (Tropic.Step.cost q8 q19) 37 rfl rfl
       have q117 := Tropic.Mag.marked _ _ _ _ _ q116 (@Tropic.Mag.rightMark q8 q80 _ q19 (@Tropic.Mag.leftMark q8 q80 _ _ (@Tropic.Mag.rootMark q8 q80)))
       have q118 := @Iff.mp _ (¬Tropic.Cmp q8 (hlog q19) q19 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
       have q119 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q20 17 q19 37 rfl rfl) _ _ q116 (Tropic.Step.cost_lb q8 q19) (Tropic.Step.cmp_z _ _ _ _ q118) (Tropic.Mag.twoMark q8 q80)
       have q120 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q80 _ q115) _ (Tropic.Mag.plus _ _ _ _ q117 _ q119)
       have q121 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q9 37 rfl rfl) _ _ (Tropic.spot_intro q8 q20 17 q19 37 rfl rfl) q114 q11 _ q120 (@Tropic.checked q8 q20 _ 37 rfl rfl)
       have q122 := Tropic.spot_intro q8 q20 19 (Q 509999999) 37 rfl rfl
       have q123 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 20 _ 37 rfl rfl) (@Tropic.Mag.rightMark q8 q80 _ _ (@Tropic.Mag.rootMark q8 q80))
       have q124 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509999999 rfl
       have q125 := @Iff.mp _ (¬Tropic.Cmp q8 q19 (Q 509999999) q9) (@Iff.refl _) (Q_gap q124)
       have q126 := Tropic.Mag.weak _ _ _ q35 _ _ q122 _ _ (@Tropic.spot_intro q8 q20 20 _ 37 rfl rfl) (Tropic.Step.cost_lb q8 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q125) (Tropic.Mag.twoMark q8 q80)
       have q127 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q80 _ q115) _ (Tropic.Mag.plus _ _ _ _ q123 _ q126)
       have q128 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))))))) 37 rfl rfl
       have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q9 37 rfl rfl) _ _ q122 q125 q11 _ q127 q128
       have q131 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 509999999) q13 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
       have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q9 37 rfl rfl) _ _ (Tropic.spot_intro q8 q20 6 q13 37 rfl rfl) q131 q11 _ (@Tropic.Mag.plus q8 q20 q80 _ (Tropic.Mag.ofUnit _ _ q80 _ q115) _
         (@Tropic.Mag.plus q8 q20 q80 _ (Tropic.Mag.marked _ _ _ _ _ q38 q103) _ (@Tropic.Mag.weak q8 q20 q80 q35 q13 _ (Tropic.spot_intro q8 q20 6 q13 37 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q8 q13) q43 (Tropic.Mag.twoMark q8 q80))))
         (@Tropic.checked q8 q20 _ 37 rfl rfl)
       have q146 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q20 q3 _ (Tropic.spot_intro q8 q20 3 q3 37 rfl rfl) q9 _ (Tropic.spot_intro q8 q20 0 q9 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 10 _ 37 rfl rfl) rfl) _
         (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q18 _ (Tropic.spot_intro q8 q20 7 q18 37 rfl rfl) q17 _ (Tropic.spot_intro q8 q20 11 q17 37 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 10 _ 37 rfl rfl)
         (@Tropic.Op.subRow q8 _ q17)))
       have q147 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 21 _ 37 rfl rfl) q17 _ (Tropic.spot_intro q8 q20 11 q17 37 rfl rfl) q3 _ (Tropic.spot_intro q8 q20 3 q3 37 rfl rfl)
         (@Tropic.Op.subRow q8 q3 q17)) _ q146
       have q149 := Tropic.spot_intro q8 q20 21 (Tropic.Op.sub q8 q3 q17) 37 rfl rfl
       have q150 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q3 q17)) (Tropic.Op.leSub q8 q3 q17) (@And.left _ _ (@ln_Slack_bound _))
       have q155 := fun (q153 : Tropic.Good q8 true true q18) => Iff.mp (@Tropic.Op.ltNot q8 q17 _) (@And.right _ _ (@ln_Slack_bound _)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 _ q17) q153)
       have q157 := fun (q145 : ¬Tropic.Cmp q8 q35 q18 q9) => have q148 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q20 0 q9 37 rfl rfl) q145 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 37 0))) q148 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 21))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q149 q150) :); have q152 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q147) _ q151 :);
         (Tropic.Lin.finish q8 q20 true q18 true (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.spot_intro q8 q20 7 q18 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21))
            (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 0)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 37 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 21))))) q152 0 (@Tropic.checked q8 q20 _ 37 rfl rfl) q155 :)
       have q161 := fun (q158 : Tropic.Good q8 false false q18) => have q159 := (@Iff.mpr _ (Tropic.Good q8 true true q18) (@Tropic.Op.leSub q8 _ q17) (Tropic.Step.of_zero _ _ true q158) :);
         (Iff.mp (Tropic.Op.ltNot q8 q17 (q3 + 1)) (And.right (ln_Slack_bound 3)) q159 :)
       have q162 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 7 q18 37 rfl rfl) _ _ (Tropic.spot_intro q8 q20 0 q9 37 rfl rfl) (Classical.byContradiction q157) q161 (Tropic.Mag.twoMark q8 q13)
       have q165 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 37 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))))))) 37 rfl rfl
       have q167 := fun (q1 : ¬q4 ≤ q5) => have q27 := (fun (q25 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q4 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q4 q5) (@Tropic.Step.sign_cover q8 _ q25)) :);
         have q28 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q21 (Classical.byContradiction q27) :); have q31 := (fun (q12 : ¬Tropic.Promo q8 true q5 q4) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q8 q20 4 q4 37 rfl rfl) q12 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) q24 (Tropic.Pack.spot (Nat.pow 37 8)) q28 :); (Tropic.Lin.finish q8 q20 true q5 true
         (Tropic.Pack.spot (Nat.pow 37 1)) (@Tropic.spot_intro q8 _ 1 q5 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 1)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.spot (Nat.pow 37 8)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q29) 0
         (@Tropic.checked q8 q20 _ 37 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q5) (@And.left _ _ (@Slack_growth _))) :) :); have q32 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31) :);
         have q36 := (Tropic.Step.cmp_link _ q35 _ _ q32 (Tropic.Step.cmp_z _ _ _ _ q34) :); have q37 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q20 2 q2 37 rfl rfl) _ _ (Tropic.spot_intro q8 q20 3 q3 37 rfl rfl) _ _
         (Tropic.spot_intro q8 q20 4 q4 37 rfl rfl) (@Eq.refl (Hy ℝ) q4) q36 :); have q45 := (Tropic.Mag.ofUnit _ _ q13 _ q37 :); have q47 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q20 1 q5 37 rfl rfl) _ _
         (Tropic.spot_intro q8 q20 4 q4 37 rfl rfl) q32 (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q8 q13) :); have q57 := (fun (q54 : Tropic.Good q8 true true q2) => have q55 := (Tropic.Step.sign_zero q8 q2 (trop_hnatCast
         (SlackN 4)) q54 :); (Tropic.Step.cmp_link _ q35 _ _ q32 (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.prod_left q8 q2 q3 q4 rfl q55) :) :); have q59 := (fun (q48 : ¬Tropic.Cmp q8 q35 q2 q13) =>
         have q49 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q20 6 q13 37 rfl rfl) q48 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) q49 (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q50 q51) :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q20 _ q2 _ (@Tropic.Lin.radd q8 q20 _ _
         (@Tropic.spot_intro q8 q20 9 _ 37 rfl rfl) q13 _ (Tropic.spot_intro q8 q20 6 q13 37 rfl rfl) q2 _ (Tropic.spot_intro q8 q20 2 q2 37 rfl rfl) (@Tropic.Op.subRow q8 q2 q13))) _ q52 :); (Tropic.Lin.finish q8 q20 true q2 true
         (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.spot_intro q8 q20 2 q2 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) q53 0 (@Tropic.checked q8 q20 _ 37 rfl rfl) q57 :) :);
         have q62 := (fun (q60 : Tropic.Good q8 false false q2) => Tropic.Step.cmp_link _ q35 _ _ q32 (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.prod_left q8 q2 q3 q4 rfl q60) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q8 q20 2 q2 37 rfl rfl) _ _ (Tropic.spot_intro q8 q20 6 q13 37 rfl rfl) (Classical.byContradiction q59) q62 (Tropic.Mag.twoMark q8 q13) :); have q82 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.ofUnit q8 q20 _ _ q37) _ q81 :); have q83 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q20 _ _ (@Tropic.Mag.ofUnit q8 q20 _ _ (@Tropic.Mag.ofOne q8 q20 _ (Tropic.spot_intro q8 q20 0 q9 37 rfl rfl))) 4) _ q82 :);
         have q101 := (Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q89 _ q100) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 2 q2 37 rfl rfl) _ _ (Tropic.spot_intro q8 q20 6 q13 37 rfl rfl)
         (Classical.byContradiction q59) q62 (Tropic.Mag.twoMark q8 q80) :); have q109 := (fun (q107 : Tropic.Good q8 false false q3) => Tropic.Step.cmp_link _ q35 _ _ q32 (Tropic.Step.cmp_z _ _ _ _ q34)
         (Tropic.Step.prod_right q8 q2 q3 q4 rfl q107) :); have q134 := (fun (q71 : Tropic.Cmp q8 q35 q3 q17) => have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 3 q3 37 rfl rfl) _ _
         (Tropic.spot_intro q8 q20 11 q17 37 rfl rfl) q71 q109 (Tropic.Mag.twoMark q8 q80) :); have q111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q20 q80 _ (@Tropic.Mag.weak q8 q20 q80 q35 q13 _
         (Tropic.spot_intro q8 q20 6 q13 37 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q8 q13) q43 (@Tropic.Mag.twoMark q8 q80)) _ (@Tropic.Mag.weak q8 q20 q80 q35 q5 _ (Tropic.spot_intro q8 q20 1 q5 37 rfl rfl) q4 _
         (Tropic.spot_intro q8 q20 4 q4 37 rfl rfl) q32 (Tropic.Step.cmp_z _ _ _ _ q34) (@Tropic.Mag.twoMark q8 q80))) _ (Tropic.Mag.plus _ _ _ _ q106 _ q110) :); have q112 := (Tropic.Mag.plus _ _ _ _ q101 _
         (Tropic.Mag.plus _ _ _ _ q105 _ q111) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q9 37 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q5 37 rfl rfl) q34 q11 _ q112
         (@Tropic.checked q8 q20 _ 37 rfl rfl) :); have q130 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q113 q121) q129 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q130 q132) :) :);
         have q135 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q20 11 q17 37 rfl rfl) q134 :); have q141 := (fun (q138 : Tropic.Good q8 true true q3) => have q139 := (Tropic.Step.prod_sign q8 q2 q3 q4 rfl false true
         (trop_hnatCast (SlackN 4)) q138 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q31) q139 :) :); have q143 := (fun (q64 : ¬Tropic.Cmp q8 q35 q3 q18) => have q136 := (Tropic.Lin.ofSmall _ _ true _ true _ _
         (Tropic.spot_intro q8 q20 7 q18 37 rfl rfl) q64 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))) q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))) q136 :);
         (Tropic.Lin.finish q8 q20 true q3 true (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.spot_intro q8 q20 3 q3 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 11)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))))
         (Tropic.Lin.plus _ _ _ _ _ q70 _ q137) 0 (@Tropic.checked q8 q20 _ 37 rfl rfl) q141 :) :); have q144 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 3 q3 37 rfl rfl) _ _ (Tropic.spot_intro q8 q20 7 q18 37 rfl rfl)
         (Classical.byContradiction q143) q109 (Tropic.Mag.twoMark q8 q13) :); have q163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q47 _ q63) _ (Tropic.Mag.plus _ _ _ _ q144 _ q162) :); have q164 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.plus _ _ _ _ q45 _ q46) _ q163 :); have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q9 37 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q5 37 rfl rfl) q34 q11 _ q164 q165 :);
         (Tropic.Mag.finish _ _ q166 :)
       exact Classical.byContradiction q167)
    change hexp ((SlackN 4 : ℝˢ)*hlog degree) ≤ hexp (Slack 2)
    (suffices q0 : ∀ (capture capture_1 : ℕ) (capture_2 : ℝ), Nat.cast capture * Real.log (Nat.cast capture_1) ≤ capture_2 → Real.exp (Nat.cast capture * Real.log (Nat.cast capture_1)) ≤ Real.exp capture_2 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := SlackN 4
        let q9 := fixed ℝ
        let q10 := Slack 2
        let q11 : (Hy ℝ) := hnatCast q4
        let q12 := hlog (hnatCast degree)
        let q22 := q11 * q12
        have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q11 _ (fun i => Nat.cast (q2 i))
          (@Transfer.Prog.models_empty q1) q14 :); have q46 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 (SlackN 3) q5) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ degree _ q5
          (@Transfer.Prog.models_empty q1) q6 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast degree) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast degree) _
          (fun i => Nat.cast (q5 i)) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast degree)) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q12 _
          (fun i => Real.log (Nat.cast (q5 i))) q15 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q11 q12) _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q22 _ (fun i =>
          Nat.cast (q2 i) * Real.log (Nat.cast (q5 i))) (@Transfer.Prog.models_empty q1) q21 :); have q44 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q1 q10 q7) => have q24 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q9 _ q10 _ q7 q23 q8 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q43 := (fun (q26 : Reidx q1) (q27 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q26.run i)) * Real.log (Nat.cast (q5
          (q26.run i))) ≤ q7 (q26.run i)) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q11 _ (fun i => Nat.cast (q2 (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9
          (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx q1 _ _ q4 q2 q3 q26))) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q9 _ (hnatCast degree) _ (fun i => Nat.cast (q5 (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (@hnatCast._proof_1 ℝ Real.instNatCast degree) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx q1 _ _ _ q5 q6 q26))) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast degree)) _ q29 :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q12 _ (fun i => Real.log (Nat.cast (q5 (q26.run i)))) q28 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q11 q12) _ q31 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q22 _ (fun i => Nat.cast (q2 (q26.run i)) * Real.log (Nat.cast (q5 (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) q32 :);
          have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q22) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hexp q22) _ (fun i => Real.exp (Nat.cast (q2 (q26.run i)) * Real.log (Nat.cast (q5
          (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q10 _ (fun i => q7 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q8 q26) :);
          have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q10) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hexp q10) _ (fun i => Real.exp (q7 (q26.run i))) q35 q37 :);
          have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :); have q41 := (fun (q40 : ShelfModel.Sample) => q0 _ _ _ (q27 q40) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q39 q41) :) :);
          (Transfer.dischargeProof _ _ _ h _ q25 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :)
        exact Transfer.doneClose _ _ q50); clear h; intro capture capture capture h)
    exact Real.exp_le_exp.mpr h
  rw [testable_iff_card]
  unfold Nodes depth degree at *
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := SlackN 4
   let q3 : (Hy ℝ) := hnatCast (hcard (Leaf q2 (SlackN 3)))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
   let q11 : (Hy ℝ) := hnatCast q2 + 1
   let q12 : (Hy ℝ) := hnatCast (SlackN 3 ^ q2)
   let q13 := q11 * q12
   have q14 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 q13)) (Tropic.Op.leSub q6 q3 q13) (size_leaf q2 degree_pos)
   let q15 := Cloud 2
   let q16 := Slack 4
   let q17 := Slack 0
   let q18 := Q 510000000
   let q19 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q11) (Tropic.fork q6 3 (fun h => q12) fun h => q13)))
                                      (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q15) fun h => Tropic.Step.cost q6 q16)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h =>
                                      Cloud 1) fun h => Tropic.Step.cost q6 (Cloud 1))))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => horizonH) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 horizonH) fun h => q17))
     (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q18) (Tropic.fork q6 15 (fun h => q18) fun h => Q 1000000000000))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => Tropic.Step.cost q6 (Q 1000000000000)) (Tropic.fork q6 18 (fun h =>
     Tropic.Op.sub q6 q3 q13) fun h => hnatCast q2)) (Tropic.fork q6 20 (fun h => Tropic.Op.sub q6 (hnatCast q2) q16) (Tropic.fork q6 21 (fun h => Tropic.Op.sub q6 q12 q15) fun h => Tropic.Op.sub q6 q17 q18)))) }
   have q20 := Tropic.spot_intro q6 q19 18 (Tropic.Op.sub q6 q3 q13) 19 rfl rfl
   let q29 := Tropic.Step.two q6
   have q34 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 horizonH q15) (Cloud 1)) q16) q18) (Q 1000000000000))
   have q35 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
   have q36 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35)
   have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q19 5 _ 19 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q36)
   let q39 := Tropic.Step.zero q6
   have q41 := fun (q38 : Tropic.Good q6 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q39 q15) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.of_zero q6 q15 true q38)
   have q42 := Tropic.spot_intro q6 q19 5 (Tropic.Step.cost q6 q15) 19 rfl rfl
   have q43 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 horizonH q15) (Cloud 1)) q16) q18) (Q 1000000000000))
   have q44 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q19 6 q15 19 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q6 q15) q41 q43
   have q48 := fun (q46 : Tropic.Good q6 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q39 q16) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q6 q16 true q46)
   have q49 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q19 8 q16 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 7 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 q16) q48 q43
   have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q19 _ q16 _ (@Tropic.spot_intro q6 q19 7 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q16 q35)) _ q49
   have q52 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 19 _ 19 rfl rfl) q7 _ (@Tropic.spot_intro q6 q19 0 q7 19 rfl rfl) q11 _
     (Tropic.spot_intro q6 q19 2 q11 19 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 20 _ 19 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 8 q16 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 19 _ 19 rfl rfl)
     (@Tropic.Op.subRow q6 _ q16)))
   have q54 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 horizonH q15) (Cloud 1))
   have q55 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q54)
   have q56 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q42 q55) _ (@Tropic.Mag.weak q6 q19 _ q29 q15 _ (Tropic.spot_intro q6 q19 6 q15 19 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q6 q15) q41 (@Tropic.Mag.twoMark q6 _))
   have q61 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 horizonH q15) (Cloud 1))
   have q65 := Tropic.spot_intro q6 q19 21 (Tropic.Op.sub q6 q12 q15) 19 rfl rfl
   have q66 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q12 q15)) (Tropic.Op.leSub q6 q12 q15) r
   have q81 := Cloud_gap (@Nat.le_of_ble_eq_true (Nat.succ 1) 2 rfl)
   have q82 := @Iff.mp _ (¬Tropic.Cmp q6 q15 (Cloud 1) q7) (@Iff.refl _) q81
   have q83 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q19 9 (Cloud 1) 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 10 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 (Cloud 1)) (Tropic.Step.cmp_z _ _ _ _ q82) q61
   have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q19 _ _ _ (@Tropic.spot_intro q6 q19 10 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q54)) _ q83
   have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.ofOne q6 q19 _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl))) _ q84
   have q86 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))))) 19 rfl rfl
   have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 9 (Cloud 1) 19 rfl rfl) q82 q9 _ q85 q86
   have q88 := @Iff.mp _ (¬Tropic.Cmp q6 (Cloud 1) horizonH q7) (Iff.refl (¬Grow (Cloud 1) horizonH 1)) (And.right (And.right (Cloud_growth 1)))
   have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.ofOne q6 q19 _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl))) _ (@Tropic.Mag.plus q6 q19 _ _ (@Tropic.Mag.marked q6 q19 _ _ _
     (@Tropic.spot_intro q6 q19 12 _ 19 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q15 (Tropic.Mag.leftMark _ _ _ _ q54))) _ (@Tropic.Mag.weak q6 q19 _ q29 _ _ (Tropic.spot_intro q6 q19 11 horizonH 19 rfl rfl) _ _
     (@Tropic.spot_intro q6 q19 12 _ 19 rfl rfl) (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 _ _ q7 q88) q61))
   have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 11 horizonH 19 rfl rfl) q88 q9 _ q89 (@Tropic.checked q6 q19 _ 19 rfl rfl)
   have q96 := Tropic.spot_intro q6 q19 20 (Tropic.Op.sub q6 (hnatCast q2) q16) 19 rfl rfl
   have q97 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q16) (@SlackN_cast _))
   have q109 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))))) 19 rfl rfl
   have q111 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.ofOne q6 q19 _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl))) _ (@Tropic.Mag.plus q6 q19 _ _ (@Tropic.Mag.marked q6 q19 _ _ _
     (@Tropic.spot_intro q6 q19 10 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35))) _ (@Tropic.Mag.weak q6 q19 _ q29 _ _ (Tropic.spot_intro q6 q19 9 (Cloud 1) 19 rfl rfl) _ _
     (@Tropic.spot_intro q6 q19 10 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 (Cloud 1)) (Tropic.Step.cmp_z _ _ _ _ q82) q43))
   have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 9 (Cloud 1) 19 rfl rfl) q82 q9 _ q111 q86
   have q113 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.ofOne q6 q19 _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl))) _ (@Tropic.Mag.plus q6 q19 _ _ (@Tropic.Mag.marked q6 q19 _ _ _
     (@Tropic.spot_intro q6 q19 12 _ 19 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q15 q36)) _ (@Tropic.Mag.weak q6 q19 _ q29 _ _ (Tropic.spot_intro q6 q19 11 horizonH 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 12 _ 19 rfl rfl)
     (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 _ _ q7 q88) q43))
   have q114 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 11 horizonH 19 rfl rfl) q88 q9 _ q113 (@Tropic.checked q6 q19 _ 19 rfl rfl)
   have q116 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
   have q117 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q18 q7) (@Iff.refl _) (Q_gap q116)
   have q118 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q19 15 q18 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 14 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 q18) (Tropic.Step.cmp_z _ _ _ _ q117) q43
   have q121 := And.right (And.right (And.right (Slack_growth 0)))
   have q122 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q17 q18)) (Tropic.Op.eqSub q6 q17 q18) q121
   have q123 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q6 q19 22 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ true q122)
   have q127 := fun (q119 : ¬Tropic.Cmp q6 q29 q17 q18) => have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 15 q18 19 rfl rfl) q119 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 15))) q120 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 22))) q123 :); have q125 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q17 _ (@Tropic.Lin.radd q6 q19 _ _
     (@Tropic.spot_intro q6 q19 22 _ 19 rfl rfl) q18 _ (Tropic.spot_intro q6 q19 15 q18 19 rfl rfl) q17 _ (Tropic.spot_intro q6 q19 13 q17 19 rfl rfl) (@Tropic.Op.subRow q6 q17 q18))) _ q124 :);
     (Tropic.Lin.finish q6 q19 true q17 true (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.spot_intro q6 q19 13 q17 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 22)) (Tropic.Pack.spot
        (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 22))))) q125 0
        (@Tropic.checked q6 q19 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q39 q17) (@And.left _ _ (Slack_growth 0))) :)
   have q128 := Slack_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 4 rfl)
   have q129 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q17 q7) (@Iff.refl _) q128
   have q130 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 13 q17 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 15 q18 19 rfl rfl) (Classical.byContradiction q127) (Tropic.Step.cmp_z _ _ _ _ q129) q43
   have q131 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q19 _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.ofOne q6 q19 _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl))) _ (@Tropic.Mag.marked q6 q19 _ q18 _
     (@Tropic.spot_intro q6 q19 14 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q18 (Tropic.Mag.leftMark _ _ _ _ q34)))) _ (Tropic.Mag.plus _ _ _ _ q118 _ q130)
   have q132 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))))) 19 rfl rfl
   have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 13 q17 19 rfl rfl) q129 q9 _ q131 q132
   have q134 := Tropic.spot_intro q6 q19 16 (Q 1000000000000) 19 rfl rfl
   have q135 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 1000000000000 rfl
   have q136 := @Iff.mp _ (¬Tropic.Cmp q6 q18 (Q 1000000000000) q7) (@Iff.refl _) (Q_gap q135)
   have q137 := Tropic.Mag.weak _ _ _ q29 _ _ q134 _ _ (@Tropic.spot_intro q6 q19 17 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q136) q43
   have q138 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q19 _ _ _ (@Tropic.spot_intro q6 q19 17 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q34)) _ q137
   have q139 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.ofOne q6 q19 _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl))) _ q138
   have q140 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))))))) 19 rfl rfl
   have q141 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl) _ _ q134 q136 q9 _ q139 q140
   have q143 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 1000000000000) q15 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Cloud_growth _)))
   have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 6 q15 19 rfl rfl) q143 q9 _ (@Tropic.Mag.plus q6 q19 _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.ofOne q6 q19 _
     (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q37 _ q44)) (@Tropic.checked q6 q19 _ 19 rfl rfl)
   have q146 := fun (q1 : ¬Grow horizonH q3 1) => have q25 := (fun (q23 : Tropic.Good q6 true true q3) => have q24 := (Tropic.Step.sign_zero q6 q3 (@trop_hnatCast _) q23 :); (Tropic.Step.cmp_z q6 horizonH q3 q7 q1 q24 :) :);
     have q27 := (fun (q10 : ¬Tropic.Promo q6 true q3 q13) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (@Tropic.Lin.ofNotPromo q6 _ q3 _ q13 _ (@Tropic.spot_intro q6 _ 4 q13 19 rfl rfl) q10)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q20 q14) :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _
     (@Tropic.spot_intro q6 _ 18 _ 19 rfl rfl) q13 _ (@Tropic.spot_intro q6 _ 4 q13 19 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 19 rfl rfl) (@Tropic.Op.subRow q6 q3 q13))) _ q21 :); (Tropic.Lin.finish q6 q19 true q3 true
     (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q6 _ 1 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))))) q22 0 (@Tropic.checked q6 q19 _ 19 rfl rfl) q25 :) :);
     have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :); have q30 := (Tropic.Step.cmp_link _ q29 _ _ q28 (Tropic.Step.cmp_z q6 horizonH q3 q7 q1) :); have q31 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q6 q19 2 q11 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 3 q12 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 4 q13 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13) q30 :); have q32 := (Tropic.Mag.ofUnit _ _
     (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 horizonH q15) (Cloud 1)) q16) q18) (Q 1000000000000)) _ q31 :); have q33 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _
     (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 19 rfl rfl))) _ q32 :); have q45 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q37 _ q44) :); have q57 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 q19 _ _ q31) _ q56 :); have q60 := (fun (q58 : Tropic.Good q6 false false q11) => Tropic.Step.cmp_link _ q29 _ _ q28 (Tropic.Step.cmp_z q6 horizonH q3 q7 q1) (Tropic.Step.prod_left q6 q11 q12 q13 rfl q58) :);
     have q72 := (fun (q69 : Tropic.Good q6 true true q12) => have q70 := (Tropic.Step.sign_zero q6 q12 (@trop_hnatCast _) q69 :); (Tropic.Step.cmp_link _ q29 _ _ q28 (Tropic.Step.cmp_z q6 horizonH q3 q7 q1)
     (Tropic.Step.prod_right q6 q11 q12 q13 rfl q70) :) :); have q74 := (fun (q63 : ¬Tropic.Cmp q6 q29 q12 q15) => have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 6 q15 19 rfl rfl) q63 :);
     have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 21))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q65 q66) :); have q68 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q6 q19 _ q12 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 21 _ 19 rfl rfl) q15 _ (Tropic.spot_intro q6 q19 6 q15 19 rfl rfl) q12 _ (Tropic.spot_intro q6 q19 3 q12 19 rfl rfl)
     (@Tropic.Op.subRow q6 q12 q15))) _ q67 :); (Tropic.Lin.finish q6 q19 true q12 true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q6 q19 3 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 21)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 21))))) q68 0 (@Tropic.checked q6 q19 _ 19 rfl rfl) q72 :) :); have q77 := (fun (q75 : Tropic.Good q6 false false q12) => Tropic.Step.cmp_link _ q29 _ _ q28 (Tropic.Step.cmp_z q6 horizonH q3 q7 q1)
     (Tropic.Step.prod_right q6 q11 q12 q13 rfl q75) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 3 q12 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 6 q15 19 rfl rfl) (Classical.byContradiction q74) q77 q61 :);
     have q92 := (fun (q53 : Tropic.Cmp q6 q29 q11 q7) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q11 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl) q53 q60 q61 :);
     have q79 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q19 _ q29 q3 _ (Tropic.spot_intro q6 q19 1 q3 19 rfl rfl) q13 _ (Tropic.spot_intro q6 q19 4 q13 19 rfl rfl) q28 (Tropic.Step.cmp_z q6 horizonH q3 q7 q1)
     (@Tropic.Mag.twoMark q6 _)) _ (Tropic.Mag.plus _ _ _ _ q62 _ q78) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q3 19 rfl rfl) q1 q9 _
     (Tropic.Mag.plus _ _ _ _ q57 _ q79) (@Tropic.checked q6 q19 _ 19 rfl rfl) :); have q91 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q87) q90 :); (Tropic.Mag.finish _ _ q91 :) :);
     have q93 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q93 :); have q102 := (fun
     (q99 : Tropic.Good q6 true true q11) => have q100 := (Tropic.Step.prod_sign q6 q11 q12 q13 rfl true false q99 (@trop_hnatCast _) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q27) q100 :) :); have q104 := (fun
     (q51 : ¬Tropic.Cmp q6 q29 q11 q16) => have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 8 q16 19 rfl rfl) q51 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q95
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 20))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q96 q97) :); (Tropic.Lin.finish q6 q19 true q11 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q6 q19 2 q11 19 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 20))))) (Tropic.Lin.plus _ _ _ _ _ q94 _ q98) 0 (@Tropic.checked q6 q19 _ 19 rfl rfl) q102 :) :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q19 2 q11 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 8 q16 19 rfl rfl) (Classical.byContradiction q104) q60 q43 :); have q106 := (Tropic.Mag.plus _ _ _ _ q105 _ (@Tropic.Mag.weak q6 q19 _ q29 q12 _
     (Tropic.spot_intro q6 q19 3 q12 19 rfl rfl) q15 _ (Tropic.spot_intro q6 q19 6 q15 19 rfl rfl) (Classical.byContradiction q74) q77 q43) :); have q107 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q19 _ q29 q3 _
     (@Tropic.spot_intro q6 q19 1 q3 19 rfl rfl) q13 _ (Tropic.spot_intro q6 q19 4 q13 19 rfl rfl) q28 (Tropic.Step.cmp_z q6 horizonH q3 q7 q1) q43) _ q106 :); have q108 := (Tropic.Mag.plus _ _ _ _ q45 _
     (Tropic.Mag.plus _ _ _ _ q50 _ q107) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q3 19 rfl rfl) q1 q9 _ q108 q109 :);
     have q115 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q110 q112) q114 :); have q142 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q115 q133) q141 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q142 q144) :)
   exact Classical.byContradiction q146)

variable (z : Plates true) [Rooted z]
include z

set_option maxHeartbeats 4000000 in
theorem room (p) : hcard (z.k.fin p) ≤ 2^depth := by
  have a : hlog z.k.dg ≤ (depth : ℝˢ)*hlog 2 := by
    unfold depth
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := hlog (NF.dg z.k)
     let q3 : (Hy ℝ) := hnatCast (SlackN 4)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 := hlog 2
     let q6 := q3 * q5
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     have q10 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q8 q9 2) (Tropic.Op.oneRow q8)
     let q11 := Tropic.Op.inv q8 2
     let q12 := Slack 4
     let q13 := Tropic.Step.cost q8 (Scale.v (SlackS 600000000))
     let q14 := z.toSettings
     let q15 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => 1 / 2) fun h => q11) (Tropic.fork q8 2 (fun h => Tropic.Op.sub q8 (1 / 2) q5) fun h => q5))
                                        (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => Tropic.Op.sub q8 q3 q12) fun h => q12) (Tropic.fork q8 6 (fun h => q3) fun h => Tropic.Op.sub q8 q2 q6))) (Tropic.fork q8 11 (Tropic.fork q8 9
       (Tropic.fork q8 8 (fun h => q6) fun h => q2) (Tropic.fork q8 10 (fun h => q13) fun h => q9)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Scale.v (SlackS 600000000)) fun h => q14.bar) (Tropic.fork q8 14 (fun h => 2) fun h =>
       Tropic.Op.sub q8 2 (Scale.v (SlackS 600000000))))) }
     have q16 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q15 0 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) _ _ q10
     have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q15 2 _ 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 3 q5 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 0 (1 / 2) 19 rfl rfl) (Tropic.Op.subRow q8 (1 / 2) q5)
     have q18 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
     let q20 := Tropic.Step.two q8
     have q21 := @Iff.mp _ (¬Tropic.Cmp q8 q20 (Scale.v q14.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q14))
     have q22 := Tropic.Step.cmp_link q8 (Scale.v q14.sharp) (Scale.v q14.G) q9 (@And.right _ _ (@Settings.on_sharp q14)) (Tropic.Step.cmp_z _ _ _ _ q21)
     have q24 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 _ _ (@Tropic.spot_intro q8 q15 4 _ 19 rfl rfl) q12 _ (Tropic.spot_intro q8 q15 5 q12 19 rfl rfl) q3 _
       (Tropic.spot_intro q8 q15 6 q3 19 rfl rfl) (@Tropic.Op.subRow q8 q3 q12)))
     have q26 := Tropic.spot_intro q8 q15 4 (Tropic.Op.sub q8 q3 q12) 19 rfl rfl
     have q27 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q3 q12) (@SlackN_cast _))
     have q30 := fun (q23 : ¬Tropic.Cmp q8 q20 q12 q3) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q15 6 q3 19 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 6))) q25 (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q26 q27) :);
       (Tropic.Lin.finish q8 q15 true q12 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q8 q15 5 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
          (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.spot (Nat.pow 19 4))))
          (Tropic.Lin.plus _ _ _ _ _ q24 _ q28) 0 (@Tropic.checked q8 q15 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q12) (@And.left _ _ (@Slack_growth _))) :)
     have q31 := @Nat.le_of_ble_eq_true (Nat.succ 4) 600000000 rfl
     have q32 := @Iff.mp _ (¬Tropic.Cmp q8 (Slack 600000000) q12 q9) (@Iff.refl _) (Slack_gap q31)
     have q33 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32)
     have q35 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
     have q37 := fun (q34 : Tropic.Good q8 false false q11) => Tropic.Op.scalePos _ _ _ _ q35 (Tropic.Step.of_zero _ _ true q34)
     let q40 := Scale.v q14.u
     let q41 := Tropic.Mag.join q8 (Slack 600000000) q40
     have q44 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 _ _ (@Tropic.spot_intro q8 q15 7 _ 19 rfl rfl) q6 _ (Tropic.spot_intro q8 q15 8 q6 19 rfl rfl) q2 _
       (Tropic.spot_intro q8 q15 9 q2 19 rfl rfl) (@Tropic.Op.subRow q8 q2 q6)))
     have q62 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q41)
     have q70 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 11)) 1)))
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) 1))) 19 rfl rfl
     have q72 := fun (q66 : ¬Tropic.Cmp q8 q20 q9 q11) => have q67 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) q66 :); have q68 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 1))) q67 2 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q15 _ q9 _ (@Tropic.Lin.rscale q8 q15 q11 _ (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) q9 _
       (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl) 2 1 q35)) _ q68 :); (Tropic.Lin.finish q8 q15 true q9 true (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 11)) 1))) (Tropic.Pack.times
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) 2)) q69 0 q70 (Tropic.Step.pos_one q8) :)
     have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) (Classical.byContradiction q72) q22 (Tropic.Mag.twoMark q8 q41)
     have q75 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 19 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))))) 19 rfl rfl
     have q77 := @Iff.mp _ (¬Tropic.Cmp q8 q40 q14.bar q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q14))
     have q78 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl)
     have q79 := Tropic.Mag.ofUnit _ _ q41 _ (Tropic.Mag.negUnit _ _ _ q78)
     have q80 := Tropic.spot_intro q8 q15 12 (Scale.v (SlackS 600000000)) 19 rfl rfl
     have q82 := Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q78)
     have q85 := fun (q83 : Tropic.Good q8 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q83)
     have q90 := fun (q81 : Tropic.Cmp q8 q20 q13 q9) => have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 10 q13 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl) q81 q85 (Tropic.Mag.twoMark q8 q40) :);
       have q87 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q15 10 q13 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q82 _ q86) (@Tropic.checked q8 q15 _ 19 rfl rfl) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q8 q15 13 _ 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl) (MeshParameters.low_bar (@Rooted.mesh _ qi1)) (Tropic.Step.cmp_z _ _ _ _ q77) q87 :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q15 13 _ 19 rfl rfl) q77 q22 _ q88 (@Tropic.checked q8 q15 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :)
     have q91 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q8 q15 10 q13 19 rfl rfl) _ _ q80 (Tropic.Step.cost_ub _ _ q90) q85 (Tropic.Mag.twoMark q8 q41)
     have q93 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q15 14 2 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl) _ _ (Tropic.Op.castRow q8 2)
     have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q15 _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.rscale q8 q15 q11 _ (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) q9 _ (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl) 2 1 q35)) 2) _
       (@Tropic.Lin.radd q8 q15 _ _ (@Tropic.spot_intro q8 q15 15 _ 19 rfl rfl) _ _ q80 _ _ (Tropic.spot_intro q8 q15 14 2 19 rfl rfl) (@Tropic.Op.subRow q8 _ _))
     have q95 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q93 _ q94)
     have q96 := Tropic.spot_intro q8 q15 15 (Tropic.Op.sub q8 2 (Scale.v (SlackS 600000000))) 19 rfl rfl
     have q97 := Tropic.Op.leSub q8 2 (Scale.v (SlackS 600000000))
     have q98 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 (Scale.v (SlackS 600000000)))) q97 (Scale.two_le (SlackS 600000000))
     have q101 := fun (q92 : ¬Tropic.Promo q8 true q11 (Scale.v (SlackS 600000000))) => have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q80 q92) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q96 q98) :); (Tropic.Lin.finish q8 q15 true q11 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 19 11)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 19 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 11)) 1)))) 2) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))))
                                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15)))))
                                                                                              (Tropic.Lin.plus _ _ _ _ _ q95 _ q99) 3 (@Tropic.checked q8 q15 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q35) :)
     have q102 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q101)
     have q103 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q41)
     have q104 := Tropic.Mag.weak _ _ _ _ _ _ q80 _ _ (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q20 _ _ q102 q37) q103
     have q105 := Tropic.Mag.plus _ _ _ _ q79 _ (Tropic.Mag.plus _ _ _ _ q91 _ q104)
     have q106 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q15 10 q13 19 rfl rfl) _ q105 (@Tropic.checked q8 q15 _ 19 rfl rfl)
     have q107 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 q15 13 _ 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl) (MeshParameters.low_bar (@Rooted.mesh _ qi1)) (Tropic.Step.cmp_z _ _ _ _ q77) q106
     have q108 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q15 13 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u q14))) q22 _ q107
       (@Tropic.checked q8 q15 _ 19 rfl rfl)
     have q112 := Tropic.spot_intro q8 q15 2 (Tropic.Op.sub q8 (1 / 2) q5) 19 rfl rfl
     have q113 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (1 / 2) q5)) (Tropic.Op.leSub q8 (1 / 2) q5) (@And.left _ _ hlog_two)
     have q116 := fun (q1 : ¬q2 ≤ q6) => have q48 := (fun (q46 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q2 q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q2 q6) (@Tropic.Step.sign_cover q8 _ q46)) :);
       have q49 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q8 q15 7 _ 19 rfl rfl) (Classical.byContradiction q48) :); have q110 := (fun (q19 : Tropic.Promo q8 true q11 q5) => have q38 := (Tropic.Step.cmp_link _ q20 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q19) q37 :); have q39 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q15 6 q3 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 3 q5 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 8 q6 19 rfl rfl) rfl
       (Tropic.Step.prod_nz q8 q3 q5 q6 rfl q33 q38) :); have q42 := (Tropic.Mag.ofUnit _ _ q41 _ (Tropic.Mag.negUnit _ _ _ q39) :); have q54 := (fun (q52 : ¬Tropic.Good q8 true false q5) => Tropic.Step.promo_sign _ _ _ _ q19
       (Tropic.Step.sign_cover _ _ q52) :); have q55 := (Tropic.Step.prod_sign q8 q3 q5 q6 rfl false false (trop_hnatCast (SlackN 4)) (Classical.byContradiction q54) :); have q57 := (fun (q51 : Tropic.Good q8 true true q6) =>
       Tropic.Step.prod_nz q8 q3 q5 q6 rfl q33 q38 (Tropic.Step.sign_zero _ _ q55 q51) :); have q59 := (fun (q43 : ¬Tropic.Promo q8 true q6 q2) => have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q8 q15 9 q2 19 rfl rfl) q43 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q45 (Tropic.Pack.spot (Nat.pow 19 7)) q49 :); (Tropic.Lin.finish q8 q15 true q6 true
       (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q8 q15 8 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q50) 0
       (@Tropic.checked q8 q15 _ 19 rfl rfl) q57 :) :); have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :); have q61 := (Tropic.Step.cmp_link _ q20 _ _ q60 (Tropic.Step.prod_nz q8 q3 q5 q6 rfl q33 q38) :);
       have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 9 q2 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl) (@Fits.log_dg _ q14 (@Params.fits _)) q61 q62 :); have q64 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q8 q15 _ _ (@Tropic.Mag.ofOne q8 q15 _ (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q42 _ q63) :); have q65 := (Tropic.Mag.weak _ _ _ q20 _ _
       (Tropic.spot_intro q8 q15 8 q6 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 9 q2 19 rfl rfl) q60 (Tropic.Step.prod_nz q8 q3 q5 q6 rfl q33 q38) (Tropic.Mag.twoMark q8 q41) :); have q74 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q8 q15 q41 _ (@Tropic.Mag.weak q8 q15 q41 q20 q12 _ (Tropic.spot_intro q8 q15 5 q12 19 rfl rfl) q3 _ (Tropic.spot_intro q8 q15 6 q3 19 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32)
       (@Tropic.Mag.twoMark q8 q41)) _ (@Tropic.Mag.weak q8 q15 q41 q20 q11 _ (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) q5 _ (Tropic.spot_intro q8 q15 3 q5 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q19) q37
       (@Tropic.Mag.twoMark q8 q41))) _ (Tropic.Mag.plus _ _ _ _ q65 _ q73) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 11 q9 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 5 q12 19 rfl rfl) q32 q22 _
       (Tropic.Mag.plus _ _ _ _ q64 _ q74) q75 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q76 q108) :) :); have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q15 3 q5 19 rfl rfl) q110 :);
       have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q111 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q112 q113) :);
       (Tropic.Lin.finish q8 q15 true q11 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q114) 0 (@Tropic.checked q8 q15 _ 19 rfl rfl)
          (Tropic.Op.scalePos _ _ _ _ q35) :)
     exact Classical.byContradiction q116)
  (suffices q0 : ∀ (fld : StationField) (kit : Kit fld.K) (L : Type) (T n : ℕ), 0 < n → ∀ (K0 : ℝ), 1 ≤ K0 → ∀ (hx : NumberField.IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L) (capture : ℕ), Real.log (Nat.cast
     (Module.finrank ℚ fld.K)) ≤ Nat.cast capture * Real.log (Nat.cast 2) → ∀ (p : Nat.Primes), let this := hx; let this := hf; let this := Fintype.ofFinite L; let this := he; Nat.card (FinEmb fld.K p) ≤ Nat.cast 2 ^ capture from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.k
      let q14 := z.L
      let q55 := NF.dg q4
      have q61 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q62 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast depth) (hlog 2)
      let q75 := NF.fin q4 p
      have q132 := fun (q1 : ShelfModel.Stage) => have q130 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q128 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q126 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q124 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8
        (q10.run i)) => have q122 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage q14 q12) => have q120 := (fun (q15 : Reidx q10.stage) (q16 : ∀ (i : ShelfModel.Sample), q12 (q15.run i) = q12 (q15.run i)) =>
        have q39 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q5) q7) q10) q15 :); have q118 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage z.T q17) => have q116 := (fun
        (q19 : Reidx q15.stage) (q20 : ∀ (i : ShelfModel.Sample), q17 (q19.run i) = q17 (q19.run i)) => have q114 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q19.stage z.n q21) => have q112 := (fun (q23 : Reidx q19.stage)
        (q24 : ∀ (i : ShelfModel.Sample), q21 (q23.run i) = q21 (q23.run i)) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage ℕ 0) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q21 (q23.run i)) q25 (@Rep.reidx _ _ _ _ q21 q22 q23) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q26 :);
        have q110 := (fun (q28 : Reidx q23.stage) (q29 : ∀ (i : ShelfModel.Sample), 0 < q21 (q23.run (q28.run i))) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx q39 q19) q23) q28 :); have q45 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q12 q13 q15) q19) q23) q28 :); have q108 := (fun (q30 : ShelfModel.Sample → ℝ) (q31 : Rep q28.stage z.K0 q30) => have q106 := (fun (q32 : Reidx q28.stage)
        (q33 : ∀ (i : ShelfModel.Sample), q30 (q32.run i) = q30 (q32.run i)) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q32.stage) (@Transfer.tr_std q32.stage ℝ 1) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.K0 _ (fun i => q30 (q32.run i)) q34 (@Rep.reidx _ _ _ _ q30 q31 q32) :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q35 :);
        have q104 := (fun (q37 : Reidx q32.stage) (q38 : ∀ (i : ShelfModel.Sample), 1 ≤ q30 (q32.run (q37.run i))) => have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q5.run (q7.run
        (q10.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run i)))))))))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q40 q32) q37) :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        NumberField.IsTotallyComplex ρ.2.K) _ _ q41 :); have q102 := (fun (q43 : Reidx q37.stage) (q44 : ∀ (i : ShelfModel.Sample), NumberField.IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q32.run
        (q37.run (q43.run i))))))))))).K) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q32) q37) q43 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => q12 (q15.run (q19.run
        (q23.run (q28.run (q32.run (q37.run (q43.run i)))))))) (@Transfer.Prog.models_empty q43.stage) q46 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q47 :); have q100 := (fun (q49 : Reidx q43.stage)
        (q50 : ∀ (i : ShelfModel.Sample), Finite (q12 (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run i)))))))))) => have q98 := (fun (q51 : Reidx q49.stage) (q52 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q15.run
        (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run i))))))))))) => have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run
        (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run i))))))))))))) (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q40 q32) q37) q43) q49) q51) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q4) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q55 _ (fun i => Nat.cast (Module.finrank ℚ (q2
        (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run i))))))))))))).K)) (@Transfer.Prog.models_empty q51.stage) q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
        (hlog._proof_1 q55) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q55) _ (fun i => Real.log (Nat.cast (Module.finrank ℚ (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q32.run
        (q37.run (q43.run (q49.run (q51.run i))))))))))))).K))) (@Transfer.Prog.models_empty q51.stage) q59 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty q51.stage) (@Transfer.tr_std q51.stage ℝ (Nat.cast 2)) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q66 :); have q96 := (fun (q53 : ShelfModel.Sample → ℕ) (q54 : Rep q51.stage
        (SlackN 4) q53) => have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ depth _ q53 (@Transfer.Prog.models_empty q51.stage) q54 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast depth) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast depth) _ (fun i => Nat.cast (q53 i)) (@Transfer.Prog.models_empty q51.stage) q64 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q65 q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast depth * hlog 2) _ (fun i =>
        Nat.cast (q53 i) * Real.log (Nat.cast 2)) q60 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q68) :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q69 :); have q95 := (fun (q71 : Reidx q51.stage)
        (q72 : ∀ (i : ShelfModel.Sample), Real.log (Nat.cast (Module.finrank ℚ (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q71.run i)))))))))))))).K)) ≤ Nat.cast (q53
        (q71.run i)) * Real.log (Nat.cast 2)) => have q76 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q40 q32) q37) q43) q49) q51) q71 :); have q77 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q71.run i))))))))))))))
        (@Transfer.Prog.models_empty q71.stage) q76 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 depth) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q71.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ q53 q54 q71)) :); have q93 := (fun (q73 : ShelfModel.Sample → Nat.Primes) (q74 : Rep q71.stage p q73) =>
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ q73 q77 q74 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q78 :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q75 _ (fun i => FinEmb (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q71.run i)))))))))))))).K (q73 i))
        (@Transfer.Prog.models_empty q71.stage) q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q75) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q75) _ (fun i => Nat.card (FinEmb
        (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q71.run i)))))))))))))).K (q73 i))) (@Transfer.Prog.models_empty q71.stage) q81 :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ depth : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q53 (q71.run i) : (ShelfModel.Sample → ℕ)) :) q82 q83 :); have q85 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q84 :); have q91 : (∀ (q86 : ShelfModel.Sample), let this := q44 (q49.run (q51.run (q71.run q86))); let this := q50 (q51.run (q71.run q86)); let this := Fintype.ofFinite (q12 (q15.run (q19.run (q23.run
                                             (q28.run (q32.run (q37.run (q43.run (q49.run (q51.run (q71.run q86))))))))))); let this := q52 (q71.run q86); Nat.card (FinEmb (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q23.run (q28.run
                                             (q32.run (q37.run (q43.run (q49.run (q51.run (q71.run q86)))))))))))))).K (q73 q86)) ≤ Nat.cast 2 ^ q53 (q71.run q86) :) := (fun (q86 : ShelfModel.Sample) => let q87 := (q49.run (q51.run
        (q71.run q86)) :); let q88 := (q32.run (q37.run (q43.run q87)) :); let q89 := (q19.run (q23.run (q28.run q88)) :); (q0 _ (q8 (q10.run (q15.run q89))) _ (q17 q89) _ (q29 q88) _ (q38 (q43.run q87)) (q44 q87) (q50 (q51.run
        (q71.run q86))) (q52 (q71.run q86)) _ (q72 q86) (q73 q86) :) :); (Transfer.doneBase q71.stage _ (Transfer.finish _ _ q85 q91) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71.stage Type Nat.Primes) q93 :) :);
        (Transfer.dischargeProof _ _ _ a _ q70 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51.stage Type ℕ) q96 :) :); (Transfer.dischargeProof _ _ _ (@Settings.nonempty _) _ (@Transfer.tr_nonempty _ q14 _
        (@Rep.reidx _ _ _ _ _ q46 q49)) q98 :) :); (Transfer.dischargeProof _ _ _ (@Settings.finite _) _ (Transfer.tr_fact (IsHFinite q14) _ q48) q100 :) :); (Transfer.dischargeProof _ _ _ (@Ambient.complex _) _ q42 q102 :) :);
        (Transfer.dischargeProof _ _ _ (@And.left _ _ (@Ambient.bound_K0 _)) _ q36 q104 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q30 q30 q31 q31) q106 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q28.stage Type ℝ) q108 :) :); (Transfer.dischargeProof _ _ _ (@Settings.n_pos _) _ q27 q110 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q21 q21 q22 q22) q112 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage Type ℕ) q114 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q17 q17 q18 q18) q116 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q15.stage Type ℕ) q118 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q122 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q124 :) :); (Transfer.discharge _ _ (NF.kits q4) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q5))) q126 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q128 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q130 :)
      exact Transfer.doneClose _ _ q132); clear p a; intro fld kit L T n hn K0 hK _ _ _ capture a p _ _ _ _)
  rw [Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  have w := Real.exp_le_exp.mpr a
  push_cast at w
  rw [Real.exp_log (by exact_mod_cast Module.finrank_pos),Real.exp_nat_mul,Real.exp_log (by norm_num)] at w
  exact_mod_cast w

theorem modest : z.G.Mod degree := by
  have i : z.G ≤ EjS 17 ∧ EjS 17 ≤ z.G := by rw [Rooted.mid (z := z)]; exact ⟨le_rfl,le_rfl⟩
  unfold degree; (set_option backward.isDefEq.respectTransparency false in
                  let q2 := z.toSettings
                  let q3 := q2.G
                  let q4 : (Hy ℝ) := hnatCast (SlackN 3)
                  have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                  let q8 := q2.bar
                  let q9 := Tropic.Step.one q7
                  have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                  have q11 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q8 q9 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10)
                  let q12 := Tropic.Step.cost q7 (Scale.v (EjS 17))
                  let q13 := Slack 0
                  let q14 := Ej 0
                  let q15 := Slack 3
                  let q16 := Tropic.Op.sub q7 q15 q13
                  have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q18 := Q 510000000
                  let q19 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q12) fun h => q9) (Tropic.fork q7 2 (fun h => Scale.v (EjS 17)) fun h => q13))
                                                     (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q14) fun h => q14) (Tropic.fork q7 6 (fun h => q16) fun h => Ej 17))) (Tropic.fork q7 11 (Tropic.fork q7 9
                    (Tropic.fork q7 8 (fun h => q4) fun h => Tropic.Step.cost q7 q15) (Tropic.fork q7 10 (fun h => q15) fun h => 2)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7 2 (Scale.v (EjS 17))) fun h =>
                    Tropic.Op.sub q7 q4 q15) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 q13 q18) (Tropic.fork q7 15 (fun h => q18) fun h => Tropic.Op.sub q7 q14 q18)))) }
                  have q20 := Tropic.spot_intro q7 q19 4 (Tropic.Step.cost q7 q14) 19 rfl rfl
                  let q21 := Scale.v q3
                  have q22 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q15 q14) q21)
                  have q23 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
                  have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q9 19 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q20 q23)
                  have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 14 _ 19 rfl rfl) q18 _ (@Tropic.spot_intro q7 q19 15 q18 19 rfl rfl) q13 _ (@Tropic.spot_intro q7 q19 3 q13 19 rfl rfl)
                    (@Tropic.Op.subRow q7 q13 q18)) _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 16 _ 19 rfl rfl) q18 _ (@Tropic.spot_intro q7 q19 15 q18 19 rfl rfl) q14 _
                    (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) (@Tropic.Op.subRow q7 q14 q18)))
                  have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 13 _ 19 rfl rfl) q15 _ (@Tropic.spot_intro q7 q19 10 q15 19 rfl rfl) q4 _
                    (@Tropic.spot_intro q7 q19 8 q4 19 rfl rfl) (@Tropic.Op.subRow q7 q4 q15)) _ (@Tropic.Lin.radd q7 q19 q16 _ (Tropic.spot_intro q7 q19 6 q16 19 rfl rfl) q13 _ (@Tropic.spot_intro q7 q19 3 q13 19 rfl rfl) q15 _
                    (@Tropic.spot_intro q7 q19 10 q15 19 rfl rfl) (@Tropic.Op.subRow q7 q15 q13))) _ q26
                  have q28 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q7 q19 8 q4 19 rfl rfl) (trop_hnatCast (SlackN 3))
                  have q29 := Tropic.spot_intro q7 q19 13 (Tropic.Op.sub q7 q4 q15) 19 rfl rfl
                  have q30 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q4 q15) (@SlackN_cast _))
                  have q31 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q29 q30)
                  have q32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q27) _ q31
                  have q33 := And.right (And.right (And.right (Slack_growth 0)))
                  have q34 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q13 q18)) (Tropic.Op.eqSub q7 q13 q18) q33
                  have q35 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q7 q19 14 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ true q34)
                  have q37 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q14 q18)) (Tropic.Op.eqSub q7 q14 q18) (And.left (And.right (Ej_trigger 0)))
                  have q38 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q7 q19 16 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ false q37)
                  let q43 := Tropic.Step.two q7
                  have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ q29 q15 _ (@Tropic.spot_intro q7 q19 10 q15 19 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 8 q4 19 rfl rfl)
                    (@Tropic.Op.subRow q7 q4 q15))) _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q16 _ (Tropic.spot_intro q7 q19 6 q16 19 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 3 q13 19 rfl rfl) q15 _
                    (@Tropic.spot_intro q7 q19 10 q15 19 rfl rfl) (@Tropic.Op.subRow q7 q15 q13)))
                  have q46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 1 q9 19 rfl rfl)
                  have q47 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q19 9 _ 19 rfl rfl) (Tropic.Mag.rootMark q7 q15)
                  have q48 := Tropic.Mag.ofUnit _ _ q15 _ q46
                  have q51 := fun (q49 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q15) (@And.left _ _ (@Slack_growth _))
                    (Tropic.Step.of_zero q7 q15 true q49)
                  have q52 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q7 q19 10 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 9 _ 19 rfl rfl) (Tropic.Step.cost_lb q7 q15) q51 (Tropic.Mag.twoMark q7 q15)
                  have q63 := Slack_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 3 rfl)
                  have q64 := @Iff.mp _ (¬Tropic.Cmp q7 q15 q13 q9) (@Iff.refl _) q63
                  have q68 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 19 3)))))))) 19 rfl rfl
                  have q73 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q4 q15) (@SlackN_cast _))
                  have q78 := And.left (And.right (And.right (Slack_growth 3)))
                  have q79 := @Iff.mp _ (Tropic.Good q7 true true q16) (Tropic.Op.leSub q7 q15 q13) q78
                  have q86 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q15 q14) q21)
                  have q89 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 19 3)))))))) 19 rfl rfl
                  have q91 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                  have q92 := @Iff.mp _ (¬Tropic.Cmp q7 q14 (Ej 17) q9) (@Iff.refl _) q91
                  have q93 := Tropic.spot_intro q7 q19 2 (Scale.v (EjS 17)) 19 rfl rfl
                  have q95 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q46)
                  have q98 := fun (q96 : Tropic.Good q7 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q96)
                  have q103 := fun (q94 : Tropic.Cmp q7 q43 q12 q9) => have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q12 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q9 19 rfl rfl) q94 q98
                    (Tropic.Mag.twoMark q7 q14) :); have q100 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q12 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q95 _ q99) (@Tropic.checked q7 q19 _ 19 rfl rfl) :);
                    have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 7 (Ej 17) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q9 19 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q92) q100 :);
                    have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 7 (Ej 17) 19 rfl rfl) q92 q11 _ q101 (@Tropic.checked q7 q19 _ 19 rfl rfl) :);
                    (Tropic.Mag.finish _ _ q102 :)
                  have q104 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q7 q19 0 q12 19 rfl rfl) _ _ q93 (Tropic.Step.cost_ub _ _ q103) q98 q86
                  have q106 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.rscale q7 q19 _ _ (@Tropic.spot_intro q7 q19 11 _ 19 rfl rfl) q9 _ (Tropic.spot_intro q7 q19 1 q9 19 rfl rfl) 1 2
                    (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 12 _ 19 rfl rfl) _ _ q93 _ _ (@Tropic.spot_intro q7 q19 11 _ 19 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
                  have q107 := Tropic.spot_intro q7 q19 12 (Tropic.Op.sub q7 2 (Scale.v (EjS 17))) 19 rfl rfl
                  have q108 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q7 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
                  have q111 := fun (q105 : ¬Tropic.Promo q7 true q9 (Scale.v (EjS 17))) => have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q93 q105)
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q107 q108) :);
                    (Tropic.Lin.finish q7 q19 true q9 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q7 q19 1 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                       (Nat.pow 19 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 2)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))))
                       (Tropic.Lin.plus _ _ _ _ _ q106 _ q109) 1 (@Tropic.checked q7 q19 _ 19 rfl rfl) (Tropic.Step.pos_one q7) :)
                  have q112 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q111)
                  have q113 := Tropic.Mag.weak _ _ _ _ _ _ q93 _ _ (Tropic.spot_intro q7 q19 1 q9 19 rfl rfl) (@And.right _ _ i) (Tropic.Step.cmp_link _ q43 _ _ q112 q11) (@Tropic.Mag.rightMark q7 _ _ q21 q22)
                  have q114 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ (@Tropic.Mag.negUnit q7 q19 _ q46)) _ (Tropic.Mag.plus _ _ _ _ q104 _ q113)
                  have q115 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q12 19 rfl rfl) _ q114 (@Tropic.checked q7 q19 _ 19 rfl rfl)
                  have q116 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 7 (Ej 17) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q9 19 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q92) q115
                  have q117 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) 19 rfl rfl
                  have q118 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 7 (Ej 17) 19 rfl rfl) q92 q11 _ q116 q117
                  have q122 := fun (q1 : ¬Scale.Mod q3 q4) => have q59 := (fun (q57 : Tropic.Good q7 true true q4) => have q58 := (Tropic.Step.sign_zero q7 q4 (trop_hnatCast (SlackN 3)) q57 :); (Tropic.Step.cmp_z q7 q21 q4 q9 q1 q58 :) :);
                    have q61 := (fun (q53 : ¬Tropic.Cmp q7 q43 q4 q15) => have q54 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 10 q15 19 rfl rfl) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 19 10))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (@Tropic.Lin.ofGood q7 q19 _ q4 _ _ _ q29 q30) :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q4 _
                    (@Tropic.Lin.radd q7 q19 _ _ q29 q15 _ (Tropic.spot_intro q7 q19 10 q15 19 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 8 q4 19 rfl rfl) (@Tropic.Op.subRow q7 q4 q15))) _ q55 :); (Tropic.Lin.finish q7 q19 true q4 true
                    (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q7 q19 8 q4 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) q56 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) q59 :) :);
                    have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 8 q4 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 10 q15 19 rfl rfl) (Classical.byContradiction q61) (Tropic.Step.cmp_z q7 q21 q4 q9 q1)
                    (Tropic.Mag.twoMark q7 q15) :); have q70 := (fun (q45 : Tropic.Cmp q7 q43 q13 q4) => have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 3 q13 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 8 q4 19 rfl rfl) q45
                    (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.twoMark q7 q15) :); have q66 := (Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q62 _ q65) :); have q67 := (Tropic.Mag.plus _ _ _ _
                    (Tropic.Mag.plus _ _ _ _ q48 _ q47) _ q66 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q13 19 rfl rfl) q64 q11 _ q67 q68 :);
                    (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 8 q4 19 rfl rfl) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q44)
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q71 :); have q77 := (fun (q42 : ¬Tropic.Cmp q7 q43 q13 q16) => have q74 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q19 6 q16 19 rfl rfl) q42 :);
                    have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q29 q73) (Tropic.Pack.spot (Nat.pow 19 6)) q74 :); (Tropic.Lin.finish q7 q19 true q13 true (Tropic.Pack.spot
                    (Nat.pow 19 3)) (Tropic.spot_intro q7 q19 3 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot
                    (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 6))))
                    (Tropic.Lin.plus _ _ _ _ _ q72 _ q75) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q13) (@And.left _ _ (Slack_growth 0))) :) :); have q81 := (fun (q41 : Tropic.Good q7 true false q16) =>
                    Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q77) (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Step.sign_zero _ _ q41 q79) :); have q83 := (fun (q25 : ¬Tropic.Promo q7 true q16 q14) =>
                    have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q25 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q36 (Tropic.Pack.spot
                    (Nat.pow 19 16)) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) q35 _ q39 :); (Tropic.Lin.finish q7 q19 true q16 false (Tropic.Pack.spot (Nat.pow 19 6))
                    (Tropic.spot_intro q7 q19 6 q16 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot
                    (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.spot
                    (Nat.pow 19 16))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q40) 0 (@Tropic.checked q7 q19 _ 19 rfl rfl) q81 :) :); have q84 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q83) :);
                    have q85 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q77) (Tropic.Step.cmp_z _ _ _ _ q64) :); have q87 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) _ _ q20
                    (Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_link _ q43 _ _ q84 q85) q86 :); have q88 := (Tropic.Mag.plus _ _ _ _ q87 _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q43 q16 _
                    (Tropic.spot_intro q7 q19 6 q16 19 rfl rfl) q14 _ (Tropic.spot_intro q7 q19 5 q14 19 rfl rfl) q84 q85 q86) _ (@Tropic.Mag.weak q7 q19 _ q43 q13 _ (Tropic.spot_intro q7 q19 3 q13 19 rfl rfl) q16 _
                    (Tropic.spot_intro q7 q19 6 q16 19 rfl rfl) (Classical.byContradiction q77) (Tropic.Step.cmp_z _ _ _ _ q64) q86)) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q9 19 rfl rfl) _ _
                    (Tropic.spot_intro q7 q19 3 q13 19 rfl rfl) q64 q11 _ (Tropic.Mag.plus _ _ _ _ q24 _ q88) q89 :); have q119 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ q46) _
                    (@Tropic.Mag.marked q7 q19 _ q15 _ (@Tropic.spot_intro q7 q19 9 _ 19 rfl rfl) (@Tropic.Mag.leftMark q7 _ q15 q14 (Tropic.Mag.leftMark _ _ _ _ q22)))) _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q43 q15 _
                    (Tropic.spot_intro q7 q19 10 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 9 _ 19 rfl rfl) (Tropic.Step.cost_lb q7 q15) q51 q86) _ (@Tropic.Mag.weak q7 q19 _ q43 q4 _ (Tropic.spot_intro q7 q19 8 q4 19 rfl rfl) q15 _
                    (Tropic.spot_intro q7 q19 10 q15 19 rfl rfl) (Classical.byContradiction q61) (Tropic.Step.cmp_z q7 q21 q4 q9 q1) q86)) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q9 19 rfl rfl) _ _
                    (Tropic.spot_intro q7 q19 8 q4 19 rfl rfl) q1 q11 _ q119 (@Tropic.checked q7 q19 _ 19 rfl rfl) :); have q121 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q90 q118) q120 :); (Tropic.Mag.finish _ _ q121 :)
                  exact Classical.byContradiction q122)

theorem small : z.G.Small Fork := by
  exact ⟨inferInstance, by rw [hcard_hFin]; exact modest z⟩

omit z [Rooted z] in
theorem level_bounds (i : Nodes) :
    0 ≤ level i ∧ level i ≤ SlackN 4 := by
  change _ ∧ level i ≤ depth
  (suffices q0 : ∀ (capture : ℕ), ∀ (x3 : ℕ), ∀ (x4 : Card capture x3), @And (@LE.le ℝ _ 0 (Nat.cast x4.fst.val)) (@LE.le ℝ _ (Nat.cast x4.fst.val) (Nat.cast capture)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (SlackN 4) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ depth _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q27 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (SlackN 3) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ degree _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Card ρ.1.2 ρ.2) _ _ q7 :); have q26 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Card (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage i q10) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℝ 0) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ depth _
        (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ degree _ (fun i => q4 (q9.run i)) q13 (Rep.reidx q5 q9) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Card ρ.1.2 ρ.2) (Leaf depth degree) _ i _ q10 q14 q11 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@level._proof_1 depth degree i) _ q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (level i) _ (fun i => Nat.cast (q10 i).fst.val) q12 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (level i) _ (fun i => Nat.cast (q10 i).fst.val) (@Transfer.Prog.models_empty q9.stage) q16 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast depth) _ q13 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast depth) _ (fun i => Nat.cast (q2 (q9.run i))) q19 q20 :); have q22 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); have q24 := (fun (q23 : ShelfModel.Sample) => q0 (q2 (q9.run q23)) (q4 (q9.run q23)) (q10 q23) :); have q25 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q18 q22) q24 :);
        (Transfer.doneBase q9.stage _ q25 :) :); (Transfer.discharge _ _ Nodes _ _ q8 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :)
      exact Transfer.doneClose _ _ q31); clear i; intro capture capture i)
  exact ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ i.1.isLt⟩

set_option maxHeartbeats 4000000 in
theorem zero [z.G.Small Fork] (f : Nodes → z.G.R)
    (step : ∀ i, f i ≤ 0 ∨ ∃ c : Fork ⟶ᵢ Nodes, (∀ t, level (c t) = level i + 1) ∧
      (z.G.res (hcard Fork) - 1) * f i ≤ Scale.sum (fun t => f (c t)))
    (i) (lf : Legal f) : f i ≤ 0 := by
  have h : z.G.Mod (SlackN 3) := modest z
  refine tree_zero (lf := by exact fun I => lf I) (J := Fork) (fun i => z.G.res (level i) + 1) f ?_ ?_ ?_ i (by
    change Legal (fun i : Nodes => z.G.res' (level i) (by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := z.toSettings
                                                           let q3 := q2.G
                                                           let q4 := level i
                                                           have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                           have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                           let q8 := q2.bar
                                                           let q9 := Tropic.Step.one q7
                                                           have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                           have q11 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q8 q9 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                           let q13 := Tropic.Step.two q7
                                                           let q14 := Slack 3
                                                           let q15 := Slack 4
                                                           let q16 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q14) (Tropic.fork q7 2 (fun h => hnatCast (SlackN 3))
                                                                                              (Tropic.fork q7 3 (fun h => q4) fun h => Tropic.Step.cost q7 q15))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q15) fun h => Tropic.Op.sub q7
                                                             (hnatCast (SlackN 3)) q14) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q4 (hnatCast (SlackN 4))) (Tropic.fork q7 8 (fun h => hnatCast (SlackN 4)) fun h => Tropic.Op.sub q7
                                                             (hnatCast (SlackN 4)) q15))) }
                                                           have q17 := Tropic.spot_intro q7 q16 6 (Tropic.Op.sub q7 (hnatCast (SlackN 3)) q14) 11 rfl rfl
                                                           have q18 := Tropic.spot_intro q7 q16 2 (hnatCast (SlackN 3)) 11 rfl rfl
                                                           have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q7 q16 1 q14 11 rfl rfl) _ _ q18 (Tropic.Op.subRow q7 (hnatCast (SlackN 3)) q14)
                                                           have q20 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                           have q21 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q14) (@SlackN_cast _))
                                                           have q24 := fun (q12 : ¬Tropic.Cmp q7 q13 q14 (hnatCast (SlackN 3))) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                             (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q12) (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q17 q21) :);
                                                             (Tropic.Lin.finish q7 q16 true q14 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q7 _ 1 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q22) 0 (@Tropic.checked q7 q16 _ 11 rfl rfl)
                                                                (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q14) (@And.left _ _ (@Slack_growth _))) :)
                                                           have q25 := Slack_gap (@Nat.le_of_ble_eq_true (Nat.succ 3) 4 rfl)
                                                           have q26 := @Iff.mp _ (¬Tropic.Cmp q7 q15 q14 q9) (@Iff.refl _) q25
                                                           have q27 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q26)
                                                           have q28 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 q15 (Scale.v q3))
                                                           have q29 := Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q7 q16 0 q9 11 rfl rfl) h q27 (Tropic.Mag.rightMark _ _ _ _ q28)
                                                           have q30 := Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q7 q16 _ q13 q14 _ (Tropic.spot_intro q7 q16 1 q14 11 rfl rfl) _ _ q18 (Classical.byContradiction q24)
                                                             (Tropic.Step.cmp_z _ _ _ _ q26) (@Tropic.Mag.twoMark q7 _))
                                                           have q31 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                           have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q14 11 rfl rfl) q26 q11 _ q30 q31
                                                           have q35 := fun (q33 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q15) (@And.left _ _
                                                             (@Slack_growth _)) (Tropic.Step.of_zero q7 q15 true q33)
                                                           have q36 := Tropic.spot_intro q7 q16 4 (Tropic.Step.cost q7 q15) 11 rfl rfl
                                                           have q37 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q15 (Scale.v q3))
                                                           have q38 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q7 q16 5 q15 11 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q7 q15) q35 q37
                                                           have q40 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 7 _ 11 rfl rfl) _ _
                                                             (@Tropic.spot_intro q7 q16 8 _ 11 rfl rfl) q4 _ (Tropic.spot_intro q7 q16 3 q4 11 rfl rfl) (@Tropic.Op.subRow q7 q4 _)) _ (@Tropic.Lin.radd q7 q16 _ _
                                                             (@Tropic.spot_intro q7 q16 9 _ 11 rfl rfl) q15 _ (Tropic.spot_intro q7 q16 5 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 8 _ 11 rfl rfl) (@Tropic.Op.subRow q7 _ q15)))
                                                           have q41 := Tropic.spot_intro q7 q16 7 (Tropic.Op.sub q7 q4 (hnatCast (SlackN 4))) 11 rfl rfl
                                                           have q42 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 (hnatCast (SlackN 4)))) (Tropic.Op.leSub q7 q4 (hnatCast (SlackN 4))) (@And.right _ _ (@level_bounds i))
                                                           have q43 := Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q41 q42)
                                                           have q45 := Tropic.spot_intro q7 q16 9 (Tropic.Op.sub q7 (hnatCast (SlackN 4)) q15) 11 rfl rfl
                                                           have q46 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q15) (@SlackN_cast _))
                                                           have q57 := fun (q1 : ¬Scale.Mod q3 q4) => have q50 := (fun (q48 : Tropic.Good q7 true true q4) => have q49 := (Tropic.Step.sign_zero q7 q4 (@And.left _ _ (@level_bounds i)) q48 :);
                                                             (Tropic.Step.cmp_z q7 (Scale.v q3) q4 q9 q1 q49 :) :); have q52 := (fun (q39 : ¬Tropic.Cmp q7 q13 q4 q15) => have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                             (Tropic.spot_intro q7 q16 5 q15 11 rfl rfl) q39 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q44 (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q45 q46) :); (Tropic.Lin.finish q7 q16 true q4 true (Tropic.Pack.spot (Nat.pow 11 3))
                                                             (Tropic.spot_intro q7 q16 3 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7))
                                                             (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot
                                                             (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q47) 0 (@Tropic.checked q7 q16 _ 11 rfl rfl) q50 :) :);
                                                             have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 3 q4 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 5 q15 11 rfl rfl) (Classical.byContradiction q52)
                                                             (@Tropic.Step.cmp_z q7 _ q4 q9 q1) q37 :); have q54 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q16 _ _ (@Tropic.Mag.ofUnit q7 q16 _ _ (@Tropic.Mag.ofOne q7 q16 _
                                                             (Tropic.spot_intro q7 q16 0 q9 11 rfl rfl))) _ (@Tropic.Mag.marked q7 q16 _ q15 _ (@Tropic.spot_intro q7 q16 4 _ 11 rfl rfl) (@Tropic.Mag.leftMark q7 _ q15 _ q28))) _
                                                             (Tropic.Mag.plus _ _ _ _ q38 _ q53) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q9 11 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q16 3 q4 11 rfl rfl) q1 q11 _ q54 (@Tropic.checked q7 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q55) :)
                                                           exact Classical.byContradiction q57)) + 1)
    (set_option backward.isDefEq.respectTransparency false in
     let q6 := z.toSettings
     let q7 := q6.G
     have q10 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)))
     have q17 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q6)))
     let q18 := fixed ℝ
     have q19 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q20 : Tropic.Kit := { K := NSA.Obj.El q18, field := instFieldHy, order := instLinearOrderHy, strict := q19 }
     let q21 := Scale.v q6.u
     let q22 := q6.bar
     let q23 := Tropic.Step.one q20
     have q24 := @Iff.mp _ (¬Tropic.Cmp q20 q21 q22 q23) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q6)))
     let q25 := Scale.v q6.r
     have q26 := Tropic.Step.cmp_link q20 q25 q22 q23 (And.left q17) (Tropic.Step.cmp_z _ _ _ _ q24)
     let q28 := Tropic.Step.two q20
     let q29 := Slack 3
     let q30 : (Hy ℝ) := hnatCast (SlackN 3)
     let q31 := Tropic.fork q20 0 (fun h => q23) fun h => q29
     let q32 := fun (h : ℕ) => q30
     let q33 := Slack 4
     let q34 := Tropic.Step.cost q20 q33
     let q35 := fun (h : ℕ) => q34
     let q36 := Tropic.Op.sub q20 q30 q29
     let q37 := Tropic.fork q20 5 (fun h => q33) fun h => q36
     let q38 : (Hy ℝ) := hnatCast (SlackN 4)
     let q39 := Tropic.Op.sub q20 q38 q33
     let q40 := Tropic.fork q20 8 (fun h => q38) fun h => q39
     have q45 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q20 q30 q29) (@SlackN_cast _))
     have q50 := Slack_gap (@Nat.le_of_ble_eq_true (Nat.succ 3) 4 rfl)
     have q51 := @Iff.mp _ (¬Tropic.Cmp q20 q33 q29 q23) (@Iff.refl _) q50
     let q53 := Scale.v q7
     let q54 := Tropic.Mag.join q20 q33 q53
     have q55 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q20 q54)
     have q61 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q20 q54)
     let q65 := Tropic.Step.zero q20
     have q67 := fun (q64 : Tropic.Good q20 false false q33) => @Iff.mp (0 < q33) (¬Tropic.Good q20 true true q33) (Tropic.Op.ltNot q20 q65 q33) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q20 q33 true q64)
     have q75 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q20 q38 q33) (@SlackN_cast _))
     have q134 := fun (q92 : NSA.Obj.El Nodes) => have q95 := (Tropic.spot_intro q20 ({ base := 11, env := Tropic.fork q20 4 (Tropic.fork q20 1 q31 (Tropic.fork q20 2 q32 (Tropic.fork q20 3 (fun h => level q92) q35))) (Tropic.fork q20 6 q37
       (Tropic.fork q20 7 (fun h => Tropic.Op.sub q20 (level q92) q38) q40)) }) 6 q36 11 rfl rfl :); have q96 := (Tropic.spot_intro q20
       ({ base := 11, env := Tropic.fork q20 4 (Tropic.fork q20 1 q31 (Tropic.fork q20 2 q32 (Tropic.fork q20 3 (fun h => level q92) q35))) (Tropic.fork q20 6 q37 (Tropic.fork q20 7 (fun h => Tropic.Op.sub q20
       (level q92) q38) q40)) }) 1 q29 11 rfl rfl :); have q97 := (Tropic.spot_intro q20 ({ base := 11, env := Tropic.fork q20 4 (Tropic.fork q20 1 q31 (Tropic.fork q20 2 q32 (Tropic.fork q20 3 (fun h => level q92) q35)))
                                                                                              (Tropic.fork q20 6 q37 (Tropic.fork q20 7 (fun h => Tropic.Op.sub q20 (level q92) q38) q40)) }) 2 q30 11 rfl rfl :);
       have q98 := (Tropic.Lin.radd _ _ _ _ q95 _ _ q96 _ _ q97 (Tropic.Op.subRow q20 q30 q29) :); have q99 := (Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzNeg _ _ _ q98) :); have q102 := (fun (q94 : ¬Tropic.Cmp q20 q28 q29 q30) =>
       have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q97 q94) (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q95 q45) :);
       (Tropic.Lin.finish q20 ({ base := 11, env := Tropic.fork q20 4 (Tropic.fork q20 1 q31 (Tropic.fork q20 2 q32 (Tropic.fork q20 3 (fun h => level q92) q35))) (Tropic.fork q20 6 q37 (Tropic.fork q20 7 (fun h => Tropic.Op.sub q20
       (level q92) q38) q40)) }) true q29 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q20 _ 1 q29 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
       (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 6))))
       (Tropic.Lin.plus _ _ _ _ _ q99 _ q100) 0 (@Tropic.checked q20 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q20 q65 q29) (@And.left _ _ (@Slack_growth _))) :) :); have q103 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q102) (Tropic.Step.cmp_z _ _ _ _ q51) :); have q104 := (Tropic.spot_intro q20
       ({ base := 11, env := Tropic.fork q20 4 (Tropic.fork q20 1 q31 (Tropic.fork q20 2 q32 (Tropic.fork q20 3 (fun h => level q92) q35))) (Tropic.fork q20 6 q37 (Tropic.fork q20 7 (fun h => Tropic.Op.sub q20
       (level q92) q38) q40)) }) 0 q23 11 rfl rfl :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _ q97 _ _ q104 h q103 q55 :); have q106 := (Tropic.Mag.plus _ _ _ _ q105 _ (@Tropic.Mag.weak q20 _ q54 q28 q29 _ q96 q30 _ q97
       (Classical.byContradiction q102) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q20 q54)) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 _ 0 q23 11 rfl rfl) _ _
       (@Tropic.spot_intro q20 _ 1 q29 11 rfl rfl) q51 q26 _ q106 (@Tropic.checked q20 _ _ 11 rfl rfl) :); have q109 := (Tropic.spot_intro q20
       ({ base := 11, env := Tropic.fork q20 4 (Tropic.fork q20 1 q31 (Tropic.fork q20 2 q32 (Tropic.fork q20 3 (fun h => level q92) q35))) (Tropic.fork q20 6 q37 (Tropic.fork q20 7 (fun h => Tropic.Op.sub q20 (level q92) q38) q40)) }) 7
       (Tropic.Op.sub q20 (level q92) q38) 11 rfl rfl :); have q110 := (Tropic.spot_intro q20
       ({ base := 11, env := Tropic.fork q20 4 (Tropic.fork q20 1 q31 (Tropic.fork q20 2 q32 (Tropic.fork q20 3 (fun h => level q92) q35))) (Tropic.fork q20 6 q37 (Tropic.fork q20 7 (fun h => Tropic.Op.sub q20
       (level q92) q38) q40)) }) 8 q38 11 rfl rfl :); have q111 := (Tropic.spot_intro q20 ({ base := 11, env := Tropic.fork q20 4 (Tropic.fork q20 1 q31 (Tropic.fork q20 2 q32 (Tropic.fork q20 3 (fun h => level q92) q35)))
                                                                                               (Tropic.fork q20 6 q37 (Tropic.fork q20 7 (fun h => Tropic.Op.sub q20 (level q92) q38) q40)) }) 3 (level q92) 11 rfl rfl :);
       have q112 := (Tropic.Lin.radd _ _ _ _ q109 _ _ q110 _ _ q111 (Tropic.Op.subRow q20 (level q92) q38) :); have q113 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q20 _ 9 q39 11 rfl rfl) _ _
       (@Tropic.spot_intro q20 _ 5 q33 11 rfl rfl) _ _ q110 (Tropic.Op.subRow q20 q38 q33) :); have q114 := (Tropic.Lin.ofZero _ _ true (level q92) _ (Tropic.Lin.rzPlus _ _ _ q112 _ q113) :); have q115 := (@Iff.mp _
       (Tropic.Good q20 true true (Tropic.Op.sub q20 (level q92) q38)) (Tropic.Op.leSub q20 (level q92) q38) (@And.right _ _ (@level_bounds q92)) :); have q116 := (Tropic.Lin.ofGood _ _ _ (level q92) _ _ _ q109 q115 :);
       have q117 := (Tropic.Lin.plus _ _ _ _ _ q114 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q116 :); have q118 := (Tropic.spot_intro q20
       ({ base := 11, env := Tropic.fork q20 4 (Tropic.fork q20 1 q31 (Tropic.fork q20 2 q32 (Tropic.fork q20 3 (fun h => level q92) q35))) (Tropic.fork q20 6 q37 (Tropic.fork q20 7 (fun h => Tropic.Op.sub q20
       (level q92) q38) q40)) }) 5 q33 11 rfl rfl :); have q119 := (Tropic.spot_intro q20 ({ base := 11, env := Tropic.fork q20 4 (Tropic.fork q20 1 q31 (Tropic.fork q20 2 q32 (Tropic.fork q20 3 (fun h => level q92) q35)))
                                                                                               (Tropic.fork q20 6 q37 (Tropic.fork q20 7 (fun h => Tropic.Op.sub q20 (level q92) q38) q40)) }) 9 q39 11 rfl rfl :);
       have q120 := (Tropic.Lin.ofGood _ _ _ (level q92) _ _ _ q119 q75 :); have q133 := (fun (q93 : ¬Scale.Mod q7 (level q92)) => have q125 := (fun (q122 : Tropic.Good q20 true true (level q92)) => have q123 := (Tropic.Step.sign_zero q20
       (level q92) (@And.left _ _ (@level_bounds q92)) q122 :); (Tropic.Step.cmp_z q20 q53 (level q92) q23 q93 q123 :) :); have q127 := (fun (q108 : ¬Tropic.Cmp q20 q28 (level q92) q33) => have q121 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q118 q108) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q120 :); (Tropic.Lin.finish q20
       ({ base := 11, env := Tropic.fork q20 4 (Tropic.fork q20 1 q31 (Tropic.fork q20 2 q32 (Tropic.fork q20 3 (fun h => level q92) q35))) (Tropic.fork q20 6 q37 (Tropic.fork q20 7 (fun h => Tropic.Op.sub q20 (level q92) q38) q40)) }) true
       (level q92) true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q20 _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7))
       (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))))
       (Tropic.Lin.plus _ _ _ _ _ q117 _ q121) 0 (@Tropic.checked q20 _ _ 11 rfl rfl) q125 :) :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _ q111 _ _ q118 (Classical.byContradiction q127) (Tropic.Step.cmp_z q20 q53 (level q92) q23 q93)
       (Tropic.Mag.twoMark q20 q54) :); have q129 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q20 _ q54 q28 q33 _ (@Tropic.spot_intro q20 _ 5 q33 11 rfl rfl) q34 _ (@Tropic.spot_intro q20 _ 4 q34 11 rfl rfl)
       (Tropic.Step.cost_lb q20 q33) q67 (Tropic.Mag.twoMark q20 q54)) _ q128 :); have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 _ q54 _ (@Tropic.Mag.ofUnit q20 _ q54 _ (@Tropic.Mag.ofOne q20 _ _ q104)) _
       (@Tropic.Mag.marked q20 _ q54 q33 _ (@Tropic.spot_intro q20 _ 4 q34 11 rfl rfl) q61)) _ q129 :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ q104 _ _ (@Tropic.spot_intro q20 _ 3 _ 11 rfl rfl) q93 q26 _ q130
       (@Tropic.checked q20 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q107 q131) :) :); (Classical.byContradiction q133 :)
     exact fun (q1 : Probe) => have q91 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El Nodes) (q5 : Plot q4) => have q9 := (fun (q8 : NSA.Obj.El q2.obj) => @level._proof_1 depth degree
       (q4 q8) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty depth) degree) q2 :);
       have q12 := (Transfer.Prog.plot_push _ (fun ρ => Card ρ.1.2 ρ.2) q11 q5 :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_res' q7 q2) (fun i => level (q4 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :);
       have q88 : (∀ (q14 : NSA.Obj.El q2.obj), Scale.Mod q7 (level (q4 q14))) := (fun (q14 : NSA.Obj.El q2.obj) => let q16 := (level (q4 q14) :);
       let q41 : (Tropic.Basis q20) := { base := 11, env := Tropic.fork q20 4 (Tropic.fork q20 1 q31 (Tropic.fork q20 2 q32 (Tropic.fork q20 3 (fun h => q16) q35))) (Tropic.fork q20 6 q37 (Tropic.fork q20 7 (fun h =>
       Tropic.Op.sub q20 q16 q38) q40)) }; have q42 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q41 6 q36 11 rfl rfl) _ _ (Tropic.spot_intro q20 q41 1 q29 11 rfl rfl) _ _ (Tropic.spot_intro q20 q41 2 q30 11 rfl rfl)
       (Tropic.Op.subRow q20 q30 q29) :); have q43 := (Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzNeg _ _ _ q42) :); have q46 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q20 q41 6 q36 11 rfl rfl) q45 :); have q49 := (fun
       (q27 : ¬Tropic.Cmp q20 q28 q29 q30) => have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q41 2 q30 11 rfl rfl) q27 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 2))) q44 (Tropic.Pack.spot (Nat.pow 11 6)) q46 :); (Tropic.Lin.finish q20 q41 true q29 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q20 _ 1 q29 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
       (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q47) 0 (@Tropic.checked q20 q41 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q20 _ q29) (@And.left _ _ (@Slack_growth _))) :) :);
       have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q51) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q41 2 q30 11 rfl rfl) _ _
       (Tropic.spot_intro q20 q41 0 q23 11 rfl rfl) h q52 q55 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q41 1 q29 11 rfl rfl) _ _ (Tropic.spot_intro q20 q41 2 q30 11 rfl rfl) (Classical.byContradiction q49)
       (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q20 q54) :); have q58 := (Tropic.checked q20 q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 1)))))) 11 rfl rfl :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q41 0 q23 11 rfl rfl) _ _ (Tropic.spot_intro q20 q41 1 q29 11 rfl rfl) q51 q26 _ (Tropic.Mag.plus _ _ _ _ q56 _ q57) q58 :);
       have q60 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q20 q41 0 q23 11 rfl rfl) :); have q62 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q20 q41 4 q34 11 rfl rfl) q61 :); have q63 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ q54 _ q60) _ q62 :); have q68 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q20 q41 5 q33 11 rfl rfl) _ _ (Tropic.spot_intro q20 q41 4 q34 11 rfl rfl) (Tropic.Step.cost_lb q20 q33) q67
       (Tropic.Mag.twoMark q20 q54) :); have q70 := (Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzPlus q20 q41 _ (@Tropic.Lin.radd q20 q41 _ _ (@Tropic.spot_intro q20 q41 7 _ 11 rfl rfl) q38 _
       (@Tropic.spot_intro q20 q41 8 q38 11 rfl rfl) q16 _ (Tropic.spot_intro q20 q41 3 q16 11 rfl rfl) (@Tropic.Op.subRow q20 q16 q38)) _ (@Tropic.Lin.radd q20 q41 q39 _ (@Tropic.spot_intro q20 q41 9 q39 11 rfl rfl) q33 _
       (Tropic.spot_intro q20 q41 5 q33 11 rfl rfl) q38 _ (@Tropic.spot_intro q20 q41 8 q38 11 rfl rfl) (@Tropic.Op.subRow q20 q38 q33))) :); have q71 := (Tropic.spot_intro q20 q41 7 (Tropic.Op.sub q20 q16 q38) 11 rfl rfl :);
       have q72 := (@Iff.mp _ (Tropic.Good q20 true true (Tropic.Op.sub q20 q16 q38)) (Tropic.Op.leSub q20 q16 q38) (@And.right _ _ (@level_bounds _)) :); have q73 := (Tropic.Lin.plus _ _ _ _ _ q70 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q71 q72) :); have q76 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q20 q41 9 q39 11 rfl rfl) q75 :); have q87 := (fun (q15 : ¬Scale.Mod q7 q16) => have q80 := (fun
       (q78 : Tropic.Good q20 true true q16) => have q79 := (Tropic.Step.sign_zero q20 q16 (@And.left _ _ (@level_bounds _)) q78 :); (Tropic.Step.cmp_z q20 q53 q16 q23 q15 q79 :) :); have q82 := (fun (q69 : ¬Tropic.Cmp q20 q28 q16 q33) =>
       have q74 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q41 5 q33 11 rfl rfl) q69 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q74 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 9))) q76 :); (Tropic.Lin.finish q20 q41 true q16 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q20 q41 3 q16 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9))
       (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q77) 0 (@Tropic.checked q20 q41 _ 11 rfl rfl) q80 :) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q41 3 q16 11 rfl rfl) _ _
       (Tropic.spot_intro q20 q41 5 q33 11 rfl rfl) (Classical.byContradiction q82) (Tropic.Step.cmp_z q20 q53 q16 q23 q15) (Tropic.Mag.twoMark q20 q54) :); have q84 := (Tropic.Mag.plus _ _ _ _ q63 _ (Tropic.Mag.plus _ _ _ _ q68 _ q83) :);
       have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q41 0 q23 11 rfl rfl) _ _ (Tropic.spot_intro q20 q41 3 q16 11 rfl rfl) q15 q26 _ q84 (@Tropic.checked q20 q41 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q59 q85) :) :); (Classical.byContradiction q87 :) :); have q89 := (@Plot.app _ _ _ _ _ _ _ _ q13 q88 (@plot_proof q2 _ q88) :); (Plot.app (Plot.app (@Scale.legal_add q7 q2) q89) (@legal_auto _ _ _
       (Scale.instAllLegalR q7) 1 q2) :) :); (@plot_fun q1 (fun i => NSA.Obj.El Nodes) (fun i x => Scale.R q7) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn Nodes) (fun i x =>
                                                Scale.instLawRWitnessInternalSpaceDyn q7) (fun i i_1 => Scale.res' q7 (level i_1) (q134 i_1) + 1) q91 :)))
  · intro i; (set_option backward.isDefEq.respectTransparency false in
              let q2 := z.toSettings
              let q3 := q2.G
              let q4 := level i
              let q5 := Scale.res q3 q4
              let q6 := q5 + 1
              have q7 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
              have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
              let q10 := q2.bar
              let q11 := Tropic.Step.one q9
              have q12 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.u) q10 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
              have q13 := Tropic.Step.cmp_link q9 (Scale.v q2.r) q10 q11 (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q12)
              let q15 := Tropic.Step.two q9
              let q16 := Slack 3
              let q17 := Slack 4
              let q18 := Scale.R.val q5
              let q19 := q4 - q18
              let q20 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) (Scale.R.val q6)
              let q21 := @Tropic.Basis.mk q9 (nat_lit 15) (@Tropic.fork q9 (nat_lit 6) (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => q16) fun h => hnatCast (SlackN 3))) (Tropic.fork q9 4 (Tropic.fork q9 3
                (fun h => q4) fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 5 (fun h => q17) fun h => Tropic.Op.sub q9 (hnatCast (SlackN 3)) q16))) (@Tropic.fork q9 (nat_lit 10) (@Tropic.fork q9 (nat_lit 8) (Tropic.fork q9 7 (fun h =>
                q19) fun h => q18) (@Tropic.fork q9 (nat_lit 9) (fun (x28 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q18 (@Scale.R.val q3 1)) (fun h => q20))) (Tropic.fork q9 12
                (Tropic.fork q9 11 (fun h => Tropic.Step.zero q9) fun h => Tropic.Op.sub q9 q4 (hnatCast (SlackN 4))) (Tropic.fork q9 13 (fun h => hnatCast (SlackN 4)) fun h => Tropic.Op.sub q9 (hnatCast (SlackN 4)) q17))))
              have q22 := Tropic.spot_intro q9 q21 6 (Tropic.Op.sub q9 (hnatCast (SlackN 3)) q16) 15 rfl rfl
              have q23 := Tropic.spot_intro q9 q21 2 (hnatCast (SlackN 3)) 15 rfl rfl
              have q24 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q9 q21 1 q16 15 rfl rfl) _ _ q23 (Tropic.Op.subRow q9 (hnatCast (SlackN 3)) q16)
              have q25 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzNeg _ _ _ q24)
              have q26 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ q16) (@SlackN_cast _))
              have q29 := fun (q14 : ¬Tropic.Cmp q9 q15 q16 (hnatCast (SlackN 3))) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q23 q14)
                (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q22 q26) :); (Tropic.Lin.finish q9 q21 true q16 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q9 _ 1 q16 15 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                                                                                     (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q27) 0 (@Tropic.checked q9 q21 _ 15 rfl rfl) (@Iff.mp _ _
                (@Tropic.Op.ltNot q9 _ q16) (@And.left _ _ (@Slack_growth _))) :)
              have q30 := Slack_gap (@Nat.le_of_ble_eq_true (Nat.succ 3) 4 rfl)
              have q31 := @Iff.mp _ (¬Tropic.Cmp q9 q17 q16 q11) (@Iff.refl _) q30
              have q32 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q31)
              let q33 := Scale.v q3
              have q34 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 q17 q33)
              have q35 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q9 q21 0 q11 15 rfl rfl) h q32 (Tropic.Mag.rightMark _ _ _ _ q34)
              have q36 := Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.weak q9 q21 _ q15 q16 _ (Tropic.spot_intro q9 q21 1 q16 15 rfl rfl) _ _ q23 (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q31) (@Tropic.Mag.twoMark q9 _))
              have q37 := Tropic.checked q9 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
              have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q21 1 q16 15 rfl rfl) q31 q13 _ q36 q37
              have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 7 q19 15 rfl rfl) _ _ (Tropic.spot_intro q9 q21 8 q18 15 rfl rfl) _ _ (Tropic.spot_intro q9 q21 3 q4 15 rfl rfl) (Tropic.Op.subRow q9 q4 q18)
              have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 q20 _ (@Tropic.spot_intro q9 q21 10 q20 15 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 9 _ 15 rfl rfl) _ _
                (@Tropic.spot_intro q9 q21 11 _ 15 rfl rfl) (@Tropic.Op.subRow q9 _ _))) _ q42
              have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 q18 _ (@Tropic.spot_intro q9 q21 8 q18 15 rfl rfl) q11 _ (Tropic.spot_intro q9 q21 0 q11 15 rfl rfl) _ _
                (@Tropic.spot_intro q9 q21 9 _ 15 rfl rfl) rfl)) _ q43
              have q45 := Tropic.spot_intro q9 q21 11 (Tropic.Step.zero q9) 15 rfl rfl
              have q46 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q9))
              have q47 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q45 q46)
              have q50 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q9))
              have q62 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q9 q21 3 q4 15 rfl rfl) (@And.left _ _ (@level_bounds i))
              have q74 := Tropic.spot_intro q9 q21 4 (Tropic.Step.cost q9 q17) 15 rfl rfl
              have q77 := fun (q75 : Tropic.Good q9 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q9 true true q17) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q17) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q9 q17 true q75)
              have q78 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 q17 q33)
              have q79 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q9 q21 5 q17 15 rfl rfl) _ _ q74 (Tropic.Step.cost_lb q9 q17) q77 q78
              have q81 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q9 q21 _ (@Tropic.Lin.radd q9 q21 _ _ (@Tropic.spot_intro q9 q21 12 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 13 _ 15 rfl rfl) q4 _
                (Tropic.spot_intro q9 q21 3 q4 15 rfl rfl) (@Tropic.Op.subRow q9 q4 _)) _ (@Tropic.Lin.radd q9 q21 _ _ (@Tropic.spot_intro q9 q21 14 _ 15 rfl rfl) q17 _ (Tropic.spot_intro q9 q21 5 q17 15 rfl rfl) _ _
                (@Tropic.spot_intro q9 q21 13 _ 15 rfl rfl) (@Tropic.Op.subRow q9 _ q17)))
              have q82 := Tropic.spot_intro q9 q21 12 (Tropic.Op.sub q9 q4 (hnatCast (SlackN 4))) 15 rfl rfl
              have q83 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q4 (hnatCast (SlackN 4)))) (Tropic.Op.leSub q9 q4 (hnatCast (SlackN 4))) (@And.right _ _ (@level_bounds i))
              have q84 := Tropic.Lin.plus _ _ _ _ _ q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q82 q83)
              have q86 := Tropic.spot_intro q9 q21 14 (Tropic.Op.sub q9 (hnatCast (SlackN 4)) q17) 15 rfl rfl
              have q87 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ q17) (@SlackN_cast _))
              have q98 := fun (q1 : ¬0 < q6) => have q53 := (fun (q51 : @Not (@Tropic.Good q9 true true (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q18 (@Scale.R.val q3 1)))) => q1 (@Iff.mpr _ _
                (@RTrop.lt q3 _ q6) (@Iff.mpr _ _ (@Tropic.Op.ltNot q9 _ _) q51)) :); have q54 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q9 q21 9 _ 15 rfl rfl) (Classical.byContradiction q53) :);
                have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q45 q50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ _
                (@Tropic.Lin.ofZero q9 q21 _ q20 _ (@Tropic.Lin.radd q9 q21 q20 _ (Tropic.spot_intro q9 q21 10 q20 15 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 9 _ 15 rfl rfl) _ _ q45 (@Tropic.Op.subRow q9 _ _))) _ q55 :); have q58 := (fun
                (q49 : ¬Tropic.Good q9 true false q20) => Tropic.Lin.finish q9 q21 true q20 false (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q9 q21 10 q20 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 15 9))))) q56 0 (@Tropic.checked q9 q21 _ 15 rfl rfl) q49 :); have q60 := (fun (q48 : Tropic.Promo q9 false q11 q20) => Tropic.Step.promo_sign _ _ _ _ q48 (Classical.byContradiction q58) :);
                have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q21 10 q20 15 rfl rfl) q60 :); have q67 := (fun (q41 : ¬Tropic.Promo q9 true q11 q19) => have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                (Tropic.spot_intro q9 q21 7 q19 15 rfl rfl) q41 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _
                (Tropic.Pack.spot (Nat.pow 15 10)) q61 _ q64 :); (Tropic.Lin.finish q9 q21 true q11 true (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q9 q21 0 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10))
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q65) 0 (@Tropic.checked q9 q21 _ 15 rfl rfl) (Tropic.Step.pos_one q9) :) :);
                have q68 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67) :); have q69 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q9 q21 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q9 q21 7 q19 15 rfl rfl) q68 q13
                (Tropic.Mag.twoMark q9 q33) :); have q71 := (fun (q40 : ¬Tropic.Cmp q9 q33 q11 q19) => have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 7 q19 15 rfl rfl) _ _
                (Tropic.spot_intro q9 q21 0 q11 15 rfl rfl) q40 (Tropic.Step.cmp_link _ q15 _ _ q68 q13) _ q69 (@Tropic.checked q9 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :) :); have q73 := (fun (q39 : Tropic.Cmp q9 q33 q4 q11) =>
                @Iff.mp _ (¬Tropic.Cmp q9 q33 q11 q19) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) q39) (Classical.byContradiction q71) :); have q91 := (fun (q89 : Tropic.Good q9 true true q4) =>
                have q90 := (Tropic.Step.sign_zero q9 q4 (@And.left _ _ (@level_bounds i)) q89 :); (Tropic.Step.cmp_z _ _ _ _ q73 q90 :) :); have q93 := (fun (q80 : ¬Tropic.Cmp q9 q15 q4 q17) =>
                have q85 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q21 5 q17 15 rfl rfl) q80 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q85 (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q86 q87) :); (Tropic.Lin.finish q9 q21 true q4 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q9 q21 3 q4 15 rfl rfl) (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Lin.plus _ _ _ _ _ q84 _ q88) 0 (@Tropic.checked q9 q21 _ 15 rfl rfl) q91 :) :);
                have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q21 3 q4 15 rfl rfl) _ _ (Tropic.spot_intro q9 q21 5 q17 15 rfl rfl) (Classical.byContradiction q93) (Tropic.Step.cmp_z _ _ _ _ q73) q78 :);
                have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q21 _ _ (@Tropic.Mag.ofUnit q9 q21 _ _ (@Tropic.Mag.ofOne q9 q21 _ (Tropic.spot_intro q9 q21 0 q11 15 rfl rfl))) _ (@Tropic.Mag.marked q9 q21 _ q17 _
                (@Tropic.spot_intro q9 q21 4 _ 15 rfl rfl) (@Tropic.Mag.leftMark q9 _ q17 q33 q34))) _ (Tropic.Mag.plus _ _ _ _ q79 _ q94) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 0 q11 15 rfl rfl) _ _
                (Tropic.spot_intro q9 q21 3 q4 15 rfl rfl) q73 q13 _ q95 (@Tropic.checked q9 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q96) :)
              exact Classical.byContradiction q98)
  · intro i
    rw [show hcard Fork = SlackN 3 from hcard_hFin degree]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := z.toSettings
     let q3 := q2.G
     let q4 := level i
     let q5 := Scale.res q3 q4
     let q6 := q5 + 1
     let q7 : (Hy ℝ) := hnatCast (SlackN 3)
     let q8 := Scale.res q3 q7
     have q9 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
     let q12 := q2.bar
     let q13 := Tropic.Step.one q11
     have q14 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.u) q12 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q15 := Tropic.Step.cmp_link q11 (Scale.v q2.r) q12 q13 (And.left q9) (Tropic.Step.cmp_z _ _ _ _ q14)
     let q17 := Tropic.Step.two q11
     let q18 := Slack 3
     let q19 := Scale.R.val q8
     let q20 := Slack 4
     let q21 := q7 - q19
     let q22 := Scale.R.val q5
     let q23 := q4 - q22
     let q24 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q6) (@Scale.R.val q3 1)
     let q25 := @Tropic.Basis.mk q11 (nat_lit 23) (@Tropic.fork q11 (nat_lit 7) (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q13) fun h => q18) (Tropic.fork q11 2 (fun h => q7) fun h => q19)) (Tropic.fork q11 5
       (Tropic.fork q11 4 (fun h => q4) fun h => Tropic.Step.cost q11 q20) (Tropic.fork q11 6 (fun h => q20) fun h => Tropic.Op.sub q11 q7 q18))) (@Tropic.fork q11 (nat_lit 11) (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => q21) fun h =>
       q23) (Tropic.fork q11 10 (fun h => q22) fun h => Tropic.Op.sub q11 q4 (hnatCast (SlackN 4)))) (@Tropic.fork q11 (nat_lit 13) (Tropic.fork q11 12 (fun h => hnatCast (SlackN 4)) fun h => Tropic.Op.sub q11 (hnatCast (SlackN 4)) q20)
       (@Tropic.fork q11 (nat_lit 14) (fun (x32 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q22 (@Scale.R.val q3 1)) (Tropic.fork q11 15 (fun h => q24) fun h => Tropic.Op.sub q11 q19 q24)))))
     have q26 := Tropic.spot_intro q11 q25 7 (Tropic.Op.sub q11 q7 q18) 23 rfl rfl
     have q27 := Tropic.Lin.radd _ _ _ _ q26 _ _ (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 2 q7 23 rfl rfl) (Tropic.Op.subRow q11 q7 q18)
     have q28 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzNeg _ _ _ q27)
     have q30 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q7 q18) (@SlackN_cast _))
     have q33 := fun (q16 : ¬Tropic.Cmp q11 q17 q18 q7) => have q29 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q25 2 q7 23 rfl rfl) q16 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 2))) q29 (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q26 q30) :);
       (Tropic.Lin.finish q11 q25 true q18 true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro q11 _ 1 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
          (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.spot (Nat.pow 23 7))))
          (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0 (@Tropic.checked q11 q25 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q11 _ q18) (@And.left _ _ (@Slack_growth _))) :)
     have q34 := Slack_gap (@Nat.le_of_ble_eq_true (Nat.succ 3) 4 rfl)
     have q35 := @Iff.mp _ (¬Tropic.Cmp q11 q20 q18 q13) (@Iff.refl _) q34
     have q36 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q35)
     let q37 := Scale.v q3
     have q38 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 q20 q37)
     have q39 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q25 2 q7 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) h q36 (Tropic.Mag.rightMark _ _ _ _ q38)
     have q41 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzPlus q11 q25 _ (@Tropic.Lin.radd q11 q25 q21 _ (@Tropic.spot_intro q11 q25 8 q21 23 rfl rfl) q19 _ (Tropic.spot_intro q11 q25 3 q19 23 rfl rfl) q7 _
       (Tropic.spot_intro q11 q25 2 q7 23 rfl rfl) (@Tropic.Op.subRow q11 q7 q19)) _ (Tropic.Lin.rzNeg _ _ _ q27))
     have q47 := fun (q44 : Tropic.Promo q11 true q18 q21) => have q45 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q44) (Tropic.Step.cmp_z _ _ _ _ q35) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q11 q25 8 q21 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q7) h)) q45 _ (@Tropic.Mag.plus q11 q25 q37 _
       (@Tropic.Mag.strong q11 q25 q37 q20 q13 _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) q18 _ (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) q35 q15) _ (@Tropic.Mag.weak q11 q25 q37 q17 q18 _
       (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) q21 _ (Tropic.spot_intro q11 q25 8 q21 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q44) (Tropic.Step.cmp_z _ _ _ _ q35) (@Tropic.Mag.twoMark q11 q37)))
       (@Tropic.checked q11 q25 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :)
     have q48 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q25 8 q21 23 rfl rfl) q47
     have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q48 (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q26 q30)
     have q51 := fun (q40 : ¬Tropic.Promo q11 true q18 q19) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q25 3 q19 23 rfl rfl) q40 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ q41 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 3))) q42 :); (Tropic.Lin.finish q11 q25 true q18 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q49) 0
                                                     (@Tropic.checked q11 q25 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q11 _ q18) (@And.left _ _ (@Slack_growth _))) :)
     have q52 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51)
     have q53 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 q20 q37)
     have q54 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 3 q19 23 rfl rfl) q52 (Tropic.Step.cmp_z _ _ _ _ q35) q53
     have q56 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q11 q25 _ (@Tropic.Lin.radd q11 q25 q21 _ (Tropic.spot_intro q11 q25 8 q21 23 rfl rfl) q19 _ (Tropic.spot_intro q11 q25 3 q19 23 rfl rfl) q7 _
       (Tropic.spot_intro q11 q25 2 q7 23 rfl rfl) (@Tropic.Op.subRow q11 q7 q19)))
     have q59 := Tropic.Step.cmp_link _ q17 _ _ q52 (Tropic.Step.cmp_z _ _ _ _ q35)
     have q61 := Tropic.Mag.strong _ _ q37 _ _ _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) q35 q15
     have q64 := fun (q58 : Tropic.Promo q11 false q19 q21) => have q60 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q58) q59 :); have q62 := (Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.plus q11 q25 q37 _
       (@Tropic.Mag.weak q11 q25 q37 q17 q18 _ (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) q19 _ (Tropic.spot_intro q11 q25 3 q19 23 rfl rfl) q52 (Tropic.Step.cmp_z _ _ _ _ q35) (@Tropic.Mag.twoMark q11 q37)) _
       (@Tropic.Mag.weak q11 q25 q37 q17 q19 _ (Tropic.spot_intro q11 q25 3 q19 23 rfl rfl) q21 _ (Tropic.spot_intro q11 q25 8 q21 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q58) q59 (@Tropic.Mag.twoMark q11 q37))) :);
       have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q25 8 q21 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q7) h)) q60 _ q62
       (@Tropic.checked q11 q25 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
     have q65 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q25 8 q21 23 rfl rfl) q64
     have q67 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q51)
     have q69 := fun (q55 : ¬Tropic.Cmp q11 q17 q19 q7) => have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q25 2 q7 23 rfl rfl) q55 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 2))) q57 (Tropic.Pack.spot (Nat.pow 23 8)) q65 :); (Tropic.Lin.finish q11 q25 true q19 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q11 q25 3 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q66) 0
                                                                         (@Tropic.checked q11 q25 _ 23 rfl rfl) q67 :)
     have q70 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q25 3 q19 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 2 q7 23 rfl rfl) (Classical.byContradiction q69) q59 q53
     have q71 := Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q54 _ q70)
     have q72 := Tropic.checked q11 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
     have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) q35 q15 _ q71 q72
     have q77 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q11 q25 _ (@Tropic.Lin.radd q11 q25 q23 _ (Tropic.spot_intro q11 q25 9 q23 23 rfl rfl) q22 _ (Tropic.spot_intro q11 q25 10 q22 23 rfl rfl) q4 _
       (Tropic.spot_intro q11 q25 4 q4 23 rfl rfl) (@Tropic.Op.subRow q11 q4 q22)))
     have q79 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q11 q25 _ (@Tropic.Lin.radd q11 q25 _ _ (@Tropic.spot_intro q11 q25 11 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q25 12 _ 23 rfl rfl) q4 _
       (Tropic.spot_intro q11 q25 4 q4 23 rfl rfl) (@Tropic.Op.subRow q11 q4 _)) _ (@Tropic.Lin.radd q11 q25 _ _ (@Tropic.spot_intro q11 q25 13 _ 23 rfl rfl) q20 _ (@Tropic.spot_intro q11 q25 6 q20 23 rfl rfl) _ _
       (@Tropic.spot_intro q11 q25 12 _ 23 rfl rfl) (@Tropic.Op.subRow q11 _ q20)))
     have q80 := Tropic.spot_intro q11 q25 11 (Tropic.Op.sub q11 q4 (hnatCast (SlackN 4))) 23 rfl rfl
     have q81 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q4 (hnatCast (SlackN 4)))) (Tropic.Op.leSub q11 q4 (hnatCast (SlackN 4))) (@And.right _ _ (@level_bounds i))
     have q82 := Tropic.Lin.plus _ _ _ _ _ q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q80 q81)
     have q84 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl)
     have q85 := Tropic.spot_intro q11 q25 5 (Tropic.Step.cost q11 q20) 23 rfl rfl
     have q86 := Tropic.Mag.marked _ _ _ _ _ q85 (Tropic.Mag.rootMark q11 q20)
     have q89 := fun (q87 : Tropic.Good q11 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q11 true true q20) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q20) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q11 q20 true q87)
     have q90 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q11 q25 6 q20 23 rfl rfl) _ _ q85 (Tropic.Step.cost_lb q11 q20) q89 (Tropic.Mag.twoMark q11 q20)
     have q91 := Tropic.Mag.ofUnit _ _ q20 _ q84
     have q92 := Tropic.Mag.plus _ _ _ _ q86 _ q90
     have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q25 _ _ (@Tropic.spot_intro q11 q25 16 _ 23 rfl rfl) q24 _ (@Tropic.spot_intro q11 q25 15 q24 23 rfl rfl) q19 _ (Tropic.spot_intro q11 q25 3 q19 23 rfl rfl)
       (@Tropic.Op.subRow q11 q19 q24)) _ (@Tropic.Lin.rzPlus q11 q25 _ (@Tropic.Lin.radd q11 q25 q21 _ (Tropic.spot_intro q11 q25 8 q21 23 rfl rfl) q19 _ (Tropic.spot_intro q11 q25 3 q19 23 rfl rfl) q7 _
       (Tropic.spot_intro q11 q25 2 q7 23 rfl rfl) (@Tropic.Op.subRow q11 q7 q19)) _ (Tropic.Lin.rzNeg _ _ _ q27))
     have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q25 _ (@Tropic.Lin.radd q11 q25 q22 _ (Tropic.spot_intro q11 q25 10 q22 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) _ _
       (@Tropic.spot_intro q11 q25 14 _ 23 rfl rfl) rfl) _ (@Tropic.Lin.radd q11 q25 _ _ (@Tropic.spot_intro q11 q25 14 _ 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) q24 _
       (@Tropic.spot_intro q11 q25 15 q24 23 rfl rfl) rfl)) _ q94
     have q98 := fun (q96 : Tropic.Cmp q11 q17 q18 q13) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q11 q25 q20 q20 q13 _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) q18 _ (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) q35 q15 _
       (@Tropic.Mag.weak q11 q25 q20 q17 q18 _ (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) q13 _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) q96 (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q11 q20))
       (@Tropic.checked q11 q25 _ 23 rfl rfl))
     have q99 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) q98
     have q100 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q99 2
     have q122 := Tropic.spot_intro q11 q25 13 (Tropic.Op.sub q11 (hnatCast (SlackN 4)) q20) 23 rfl rfl
     have q123 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q11 _ q20) (@SlackN_cast _))
     have q148 := Tropic.checked q11 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 4))) 1))) 23 rfl rfl
     have q156 := fun (q1 : ¬q6 + 1 < q8) => have q106 := (fun (q104 : ¬Tropic.Op.le q11 q19 q24) => q1 (@Iff.mpr _ _ (@RTrop.lt q3 _ q8) (@Iff.mpr _ _ (@Tropic.Op.ltNot q11 q24 q19) q104)) :); have q107 := (@Iff.mp _
       (Tropic.Good q11 true true (Tropic.Op.sub q11 q19 q24)) (Tropic.Op.leSub q11 q19 q24) (Classical.byContradiction q106) :); have q108 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q11 q25 16 _ 23 rfl rfl) q107 :);
       have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q108 _ q49 :); have q111 := (fun (q93 : ¬Tropic.Promo q11 true q18 q22) => have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q11 q25 10 q22 23 rfl rfl) q93 :); have q102 := (Tropic.Lin.plus _ _ _ _ _ q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q18 _ q95) _ q102 :); (Tropic.Lin.finish q11 q25 true q18 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 15)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Lin.plus _ _ _ _ _ q103 _ q109) 0 (@Tropic.checked q11 q25 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q11 _ q18) (@And.left _ _
       (@Slack_growth _))) :) :); have q112 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q111) :); have q113 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) _ _
       (Tropic.spot_intro q11 q25 10 q22 23 rfl rfl) q112 (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q11 q20) :); have q114 := (Tropic.Step.cmp_link _ q17 _ _ q112 (Tropic.Step.cmp_z _ _ _ _ q35) :); have q129 := (fun
       (q78 : Tropic.Cmp q11 q17 q22 q4) => have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q25 10 q22 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 4 q4 23 rfl rfl) q78 q114 (Tropic.Mag.twoMark q11 q20) :); have q120 := (fun
       (q83 : Tropic.Cmp q11 q17 q4 q20) => have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q25 4 q4 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 6 q20 23 rfl rfl) q83 (Tropic.Step.cmp_link _ _ _ _ q78 q114)
       (Tropic.Mag.twoMark q11 q20) :); have q117 := (Tropic.Mag.plus _ _ _ _ q113 _ (Tropic.Mag.plus _ _ _ _ q115 _ q116) :); have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q91 _ q92) _ q117 :);
       have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) q35 q15 _ q118 (@Tropic.checked q11 q25 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :);
       have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q25 6 q20 23 rfl rfl) q120 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q121 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q122 q123) :); have q127 := (fun (q125 : Tropic.Good q11 true true q4) => have q126 := (Tropic.Step.sign_zero q11 q4 (@And.left _ _ (@level_bounds i)) q125 :);
       (Tropic.Step.cmp_link _ _ _ _ q78 q114 q126 :) :); (Tropic.Lin.finish q11 q25 true q4 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q11 q25 4 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
       (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q124) 0 (@Tropic.checked q11 q25 _ 23 rfl rfl) q127 :) :); have q130 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q11 q25 4 q4 23 rfl rfl) q129 :); have q133 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q111) :); have q135 := (fun (q76 : ¬Tropic.Promo q11 false q22 q23) =>
       have q131 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q25 9 q23 23 rfl rfl) q76 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q130 (Tropic.Pack.spot
       (Nat.pow 23 9)) q131 :); (Tropic.Lin.finish q11 q25 true q22 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q11 q25 10 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.spot (Nat.pow 23 9))))
       (Tropic.Lin.plus _ _ _ _ _ q77 _ q132) 0 (@Tropic.checked q11 q25 _ 23 rfl rfl) q133 :) :); have q136 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q135) :); have q137 := (Tropic.Mag.plus _ _ _ _ q61 _
       (@Tropic.Mag.plus q11 q25 q37 _ (@Tropic.Mag.weak q11 q25 q37 q17 q18 _ (Tropic.spot_intro q11 q25 1 q18 23 rfl rfl) q22 _ (Tropic.spot_intro q11 q25 10 q22 23 rfl rfl) q112 (Tropic.Step.cmp_z _ _ _ _ q35)
       (@Tropic.Mag.twoMark q11 q37)) _ (@Tropic.Mag.weak q11 q25 q37 q17 q22 _ (Tropic.spot_intro q11 q25 10 q22 23 rfl rfl) q23 _ (Tropic.spot_intro q11 q25 9 q23 23 rfl rfl) q136 q114 (@Tropic.Mag.twoMark q11 q37))) :); have q139 := (fun
       (q75 : ¬Tropic.Cmp q11 q37 q13 q23) => have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q25 9 q23 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) q75 (Tropic.Step.cmp_link _ q17 _ _ q136 q114) _ q137
       (@Tropic.checked q11 q25 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q138 :) :); have q141 := (fun (q74 : Tropic.Cmp q11 q37 q4 q13) => @Iff.mp _ (¬Tropic.Cmp q11 q37 q13 q23) (@Iff.refl _) (@Tropic.Op.impApp _ _
       (@Scale.res_approx q3 q4) q74) (Classical.byContradiction q139) :); have q145 := (fun (q143 : Tropic.Good q11 true true q4) => have q144 := (Tropic.Step.sign_zero q11 q4 (@And.left _ _ (@level_bounds i)) q143 :);
       (Tropic.Step.cmp_z _ _ _ _ q141 q144 :) :); have q150 := (fun (q142 : ¬Tropic.Cmp q11 q17 q4 q20) => have q146 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q25 6 q20 23 rfl rfl) q142 :);
       have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q146 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q122 q123) :);
       (Tropic.Lin.finish q11 q25 true q4 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q11 q25 4 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))
       (Tropic.Lin.plus _ _ _ _ _ q82 _ q147) 0 q148 q145 :) :); have q151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q25 4 q4 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 6 q20 23 rfl rfl) (Classical.byContradiction q150)
       (Tropic.Step.cmp_z _ _ _ _ q141) q53 :); have q152 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q25 _ q17 q20 _ (Tropic.spot_intro q11 q25 6 q20 23 rfl rfl) _ _ q85 (Tropic.Step.cost_lb q11 q20) q89 q53) _ q151 :);
       have q153 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q25 _ _ (@Tropic.Mag.ofUnit q11 q25 _ _ q84) _ (@Tropic.Mag.marked q11 q25 _ q20 _ q85 (@Tropic.Mag.leftMark q11 _ q20 q37 q38))) _ q152 :);
       have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q25 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q11 q25 4 q4 23 rfl rfl) q141 q15 _ q153 (@Tropic.checked q11 q25 _ 23 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q154) :)
     exact Classical.byContradiction q156)
  intro x
  rcases step x with e|⟨c,e,w⟩
  · exact .inl e
  exact .inr ⟨c,fun t => by rw [e,Scale.res_add (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := z.toSettings
                                                     let q3 := q2.G
                                                     let q4 := level x
                                                     have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                     let q8 := q2.bar
                                                     let q9 := Tropic.Step.one q7
                                                     have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                     have q11 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q8 q9 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                     let q13 := Tropic.Step.two q7
                                                     let q14 := Slack 3
                                                     let q15 := Slack 4
                                                     let q16 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q14) (Tropic.fork q7 2 (fun h => hnatCast (SlackN 3))
                                                                                        (Tropic.fork q7 3 (fun h => q4) fun h => Tropic.Step.cost q7 q15))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q15) fun h => Tropic.Op.sub q7
                                                       (hnatCast (SlackN 3)) q14) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q4 (hnatCast (SlackN 4))) (Tropic.fork q7 8 (fun h => hnatCast (SlackN 4)) fun h => Tropic.Op.sub q7 (hnatCast
                                                       (SlackN 4)) q15))) }
                                                     have q17 := Tropic.spot_intro q7 q16 6 (Tropic.Op.sub q7 (hnatCast (SlackN 3)) q14) 11 rfl rfl
                                                     have q18 := Tropic.spot_intro q7 q16 2 (hnatCast (SlackN 3)) 11 rfl rfl
                                                     have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q7 q16 1 q14 11 rfl rfl) _ _ q18 (Tropic.Op.subRow q7 (hnatCast (SlackN 3)) q14)
                                                     have q20 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                     have q21 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q14) (@SlackN_cast _))
                                                     have q24 := fun (q12 : ¬Tropic.Cmp q7 q13 q14 (hnatCast (SlackN 3))) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                       (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q12) (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q17 q21) :);
                                                       (Tropic.Lin.finish q7 q16 true q14 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q7 _ 1 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q22) 0 (@Tropic.checked q7 q16 _ 11 rfl rfl) (@Iff.mp _ _
                                                       (@Tropic.Op.ltNot q7 _ q14) (@And.left _ _ (@Slack_growth _))) :)
                                                     have q25 := Slack_gap (@Nat.le_of_ble_eq_true (Nat.succ 3) 4 rfl)
                                                     have q26 := @Iff.mp _ (¬Tropic.Cmp q7 q15 q14 q9) (@Iff.refl _) q25
                                                     have q27 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q26)
                                                     have q28 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 q15 (Scale.v q3))
                                                     have q29 := Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q7 q16 0 q9 11 rfl rfl) h q27 (Tropic.Mag.rightMark _ _ _ _ q28)
                                                     have q30 := Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q7 q16 _ q13 q14 _ (Tropic.spot_intro q7 q16 1 q14 11 rfl rfl) _ _ q18 (Classical.byContradiction q24)
                                                       (Tropic.Step.cmp_z _ _ _ _ q26) (@Tropic.Mag.twoMark q7 _))
                                                     have q31 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                     have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q14 11 rfl rfl) q26 q11 _ q30 q31
                                                     have q35 := fun (q33 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q15) (@And.left _ _
                                                       (@Slack_growth _)) (Tropic.Step.of_zero q7 q15 true q33)
                                                     have q36 := Tropic.spot_intro q7 q16 4 (Tropic.Step.cost q7 q15) 11 rfl rfl
                                                     have q37 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q15 (Scale.v q3))
                                                     have q38 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q7 q16 5 q15 11 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q7 q15) q35 q37
                                                     have q40 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 7 _ 11 rfl rfl) _ _
                                                       (@Tropic.spot_intro q7 q16 8 _ 11 rfl rfl) q4 _ (Tropic.spot_intro q7 q16 3 q4 11 rfl rfl) (@Tropic.Op.subRow q7 q4 _)) _ (@Tropic.Lin.radd q7 q16 _ _
                                                       (@Tropic.spot_intro q7 q16 9 _ 11 rfl rfl) q15 _ (Tropic.spot_intro q7 q16 5 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 8 _ 11 rfl rfl) (@Tropic.Op.subRow q7 _ q15)))
                                                     have q41 := Tropic.spot_intro q7 q16 7 (Tropic.Op.sub q7 q4 (hnatCast (SlackN 4))) 11 rfl rfl
                                                     have q42 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 (hnatCast (SlackN 4)))) (Tropic.Op.leSub q7 q4 (hnatCast (SlackN 4))) (@And.right _ _ (@level_bounds x))
                                                     have q43 := Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q41 q42)
                                                     have q45 := Tropic.spot_intro q7 q16 9 (Tropic.Op.sub q7 (hnatCast (SlackN 4)) q15) 11 rfl rfl
                                                     have q46 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q15) (@SlackN_cast _))
                                                     have q57 := fun (q1 : ¬Scale.Mod q3 q4) => have q50 := (fun (q48 : Tropic.Good q7 true true q4) => have q49 := (Tropic.Step.sign_zero q7 q4 (@And.left _ _ (@level_bounds x)) q48 :);
                                                       (Tropic.Step.cmp_z q7 (Scale.v q3) q4 q9 q1 q49 :) :); have q52 := (fun (q39 : ¬Tropic.Cmp q7 q13 q4 q15) => have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                       (Tropic.spot_intro q7 q16 5 q15 11 rfl rfl) q39 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q44 (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q45 q46) :); (Tropic.Lin.finish q7 q16 true q4 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q7 q16 3 q4 11 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 11 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q47) 0 (@Tropic.checked q7 q16 _ 11 rfl rfl) q50 :) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro q7 q16 3 q4 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 5 q15 11 rfl rfl) (Classical.byContradiction q52) (@Tropic.Step.cmp_z q7 _ q4 q9 q1) q37 :);
                                                       have q54 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q16 _ _ (@Tropic.Mag.ofUnit q7 q16 _ _ (@Tropic.Mag.ofOne q7 q16 _ (Tropic.spot_intro q7 q16 0 q9 11 rfl rfl))) _
                                                       (@Tropic.Mag.marked q7 q16 _ q15 _ (@Tropic.spot_intro q7 q16 4 _ 11 rfl rfl) (@Tropic.Mag.leftMark q7 _ q15 _ q28))) _ (Tropic.Mag.plus _ _ _ _ q38 _ q53) :);
                                                       have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q16 3 q4 11 rfl rfl) q1 q11 _ q54
                                                       (@Tropic.checked q7 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q55) :)
                                                     exact Classical.byContradiction q57)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                let q2 := z.toSettings
                                                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                let q5 := Tropic.Step.one q4
                                                                                                have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                                                                                                have q7 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                                let q8 := q2.bar
                                                                                                have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q8 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                                have q10 := Tropic.Step.cmp_link q4 (Scale.v q2.r) q8 q5 (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                                have q11 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v q2.G)
                                                                                                have q12 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                                                                                have q14 := fun (q1 : ¬Scale.Mod q2.G 1) => have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q1 q10 _ q11 q12 :);
                                                                                                  (Tropic.Mag.finish _ _ q13 :)
                                                                                                exact Classical.byContradiction q14)),Scale.res_one],w⟩

end Arbor

end OAI.NumberTheory.RankCircuits.Square
