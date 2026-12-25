-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Coordinates
public import OAI.NumberTheory.ShaFiniteness.Jets.Moving

/-!
## Local Cauchy estimates for jets

For a regular function bounded on a disk, peeling off its constant term and
dividing by the local parameter gives a tail with a controlled bound. Hence
coefficient growth is at most geometric.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Disk

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Jet Filter

variable {E : Geo} {w : World} {D : Disk E w} {P : Pt}
  {L L' : Chart E P} {A B C : ℝ} {f : FF E} {n : ℕ}

structure Price (D : Disk E w) (L : Chart E P) (C : ℝ) : Prop where
  mem : P ∈ D
  nonneg : 0 ≤ C
  tail : ∀ {A f}, D.Holds f A → D.Holds (L.tail f) (A * C)

lemma Price.mono (h : D.Price L B) (u : B ≤ C) : D.Price L C :=
  ⟨h.mem, h.nonneg.trans u, fun hf =>
    (h.tail hf).mono (mul_le_mul_of_nonneg_left u hf.nonneg)⟩

lemma Price.change (h : D.Price L B) (h' : D.Holds (L.t / L'.t) C) :
    D.Price L' (B*C) := by
  refine ⟨h.mem, mul_nonneg h.nonneg h'.nonneg, ?_⟩
  intro A f hf
  rw [show L'.tail f = L.tail f * (L.t / L'.t) by rw [← mul_div_assoc, L.tail_eq]; rfl,
    ← mul_assoc]
  exact (h.tail hf).mul h'

lemma price_of_shell (hp : P ∈ D) (hj : ∀ Q ∈ D, Q ≠ P → L.t.Jump Q 0)
    (hc : 0 < C) (hl : ∀ b, b < C → ∀ᶠ X in D.shell, b ≤ w.v (L.t.eval X)) :
    D.Price L (w.loss 2 / C) := by
  refine ⟨hp, by (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q3 := World.loss w 2
                  have q5 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                  have q10 := fun (q8 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q8)
                  have q13 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) C
                  have q14 := Tropic.Step.inv_good Mist.kit C (Tropic.Op.inv Mist.kit C) rfl true true
                  have q16 := fun (q12 : ¬Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit C)) => @Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q13 hc (Iff.mp q14 (Tropic.Step.sign_cover _ _ q12))
                  have q25 := fun (q1 : ¬0 ≤ q3 / C) => have q18 := (fun (q6 : q3 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q7 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2)))
                    (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q6) :); have q11 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q7) (Classical.byContradiction q10) :);
                    have q17 := (Tropic.Step.prod_sign Mist.kit q3 (Tropic.Op.inv Mist.kit C) (Tropic.Op.div Mist.kit q3 C) (Tropic.Op.divRow Mist.kit q3 C) false false q11 (Classical.byContradiction q16) :); (q1 q17 :) :);
                    have q19 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q18) :); have q20 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q5 q19 :);
                    have q23 := (fun (q4 : Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => have q21 := (Mist.Rule.bridge_nn q3 (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q20) q4 :);
                    have q22 := (Tropic.Step.prod_sign Mist.kit q3 (Tropic.Op.inv Mist.kit C) (Tropic.Op.div Mist.kit q3 C) (Tropic.Op.divRow Mist.kit q3 C) false false q21 (Classical.byContradiction q16) :); (q1 q22 :) :);
                    (Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q23) :)
                  exact Classical.byContradiction q25), ?_⟩
  intro A f hf
  rw [← mul_div_assoc, mul_comm A]
  apply (hf.sub (holds_constant (hf.le hp))).over _ hc hl
  intro Q hq
  rcases eq_or_ne Q P with rfl|hne
  · exact L.tail_reg (hf.reg hp)
  · exact ((hf.reg hq).sub (reg_constant ..)).over (hj Q hq hne)

lemma Tiny.price (h : D.Tiny) :
    D.Price (Chart.std E D.center) (E.slack w ^ 13 / D.r) := by
  apply Price.mono (price_of_shell (C := D.r / E.slack w ^ 12) D.mem
    (fun _ hq => param_jump (h.lt hq)) (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := Geo.slack E w
                                            let q3 : ℝ := Tropic.Op.pow Mist.kit q2 12
                                            have q4 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q3)) false false
                                            have q7 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) D.r
                                            have q9 := fun (q6 : Tropic.Good Mist.kit false false D.r) => @Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q7 (@pos E w D) (Tropic.Step.of_zero Mist.kit D.r true q6)
                                            have q12 := fun (q10 : ¬Tropic.Good Mist.kit true false D.r) => @Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q7 (@pos E w D) (Tropic.Step.sign_cover _ _ q10)
                                            have q13 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q3)) true false
                                            have q14 := Iff.mpr q13 (Tropic.Step.pow_even Mist.kit q2 q3 6 rfl)
                                            have q15 := Tropic.Step.prod_sign _ _ _ (Tropic.Op.div Mist.kit D.r q3) (Tropic.Op.divRow Mist.kit D.r q3) _ _ (Classical.byContradiction q12) q14
                                            have q17 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (Tropic.Op.div Mist.kit D.r q3)
                                            have q24 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q2
                                            have q25 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q2)) q24 (And.left (Geo.slack_basic E w))
                                            have q27 := fun (q1 : (¬0 < D.r / q2 ^ 12 :)) => have q19 := (fun (q16 : ¬Tropic.Good Mist.kit true true (Tropic.Op.div Mist.kit D.r q3)) => have q18 := (@Iff.mpr (0 < D.r / q2 ^ 12 :)
                                              (¬Tropic.Good Mist.kit true true (Tropic.Op.div Mist.kit D.r q3)) q17 q16 :); (q1 q18 :) :); have q20 := (Tropic.Step.sign_zero _ _ q15 (Classical.byContradiction q19) :); have q22 := (fun
                                              (q5 : ¬Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q3)) => Tropic.Step.prod_nz Mist.kit D.r (Tropic.Op.inv Mist.kit q3) (Tropic.Op.div Mist.kit D.r q3)
                                              (Tropic.Op.divRow Mist.kit D.r q3) q9 q5 q20 :); have q23 := (@Iff.mp (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false q2)
                                              (Tropic.Step.pow_zero_link Mist.kit q2 q3 11 rfl) (Iff.mp q4 (Classical.byContradiction q22)) :); have q26 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q2 true q25
                                              (Tropic.Step.of_zero Mist.kit q2 true q23) :); (Tropic.Step.pos_one _ q26 :)
                                            exact Classical.byContradiction q27)) _) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                          let q3 := World.loss w 2
                                                                                          let q4 := Geo.slack E w
                                                                                          let q5 : ℝ := Tropic.Op.pow Mist.kit q4 12
                                                                                          let q6 : ℝ := Tropic.Op.div Mist.kit D.r q5
                                                                                          let q7 : ℝ := Tropic.Op.inv Mist.kit q6
                                                                                          let q8 : ℝ := Tropic.Op.div Mist.kit q3 q6
                                                                                          let q9 := Real.log q8
                                                                                          let q10 : ℝ := Tropic.Op.pow Mist.kit q4 13
                                                                                          let q11 : ℝ := Tropic.Op.inv Mist.kit D.r
                                                                                          let q12 : ℝ := Tropic.Op.div Mist.kit q10 D.r
                                                                                          let q13 := Real.log q12
                                                                                          let q14 : ℝ := Tropic.Op.sub Mist.kit q9 q13
                                                                                          have q15 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 2 (Real.log (Tropic.Op.inv Mist.kit q5)) 67 rfl rfl
                                                                                          have q16 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 0 (Real.log q5) 67 rfl rfl
                                                                                          have q17 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 3 (Tropic.Step.zero Mist.kit) 67 rfl rfl
                                                                                          have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 (Mist.Rule.log_inv q5)
                                                                                          have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 4 _ 67 rfl rfl) _ _ q15 _ _
                                                                                            (@Tropic.spot_intro _ _ 5 _ 67 rfl rfl) rfl)
                                                                                          have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 67 rfl rfl) _ _
                                                                                            (@Tropic.spot_intro _ _ 1 _ 67 rfl rfl) 1 12 (@Mist.Rule.log_pow q4 12))) _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
                                                                                          have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 8 _ 67 rfl rfl) _ _
                                                                                            (@Tropic.spot_intro _ _ 7 _ 67 rfl rfl) _ _ q17 (@Mist.Rule.log_inv q6))) _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 67 rfl rfl) _ _
                                                                                            (@Tropic.spot_intro _ _ 8 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 _ 67 rfl rfl) rfl)
                                                                                          have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 67 rfl rfl) _ _
                                                                                            (@Tropic.spot_intro _ _ 5 _ 67 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q21
                                                                                          have q23 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 11 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) 67 rfl rfl
                                                                                          have q24 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 12 q9 67 rfl rfl
                                                                                          have q25 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 10 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) 67 rfl rfl
                                                                                          have q26 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9
                                                                                          have q27 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 q26)
                                                                                          have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 13 _ 67 rfl rfl) _ _
                                                                                            (@Tropic.spot_intro _ _ 1 _ 67 rfl rfl) 1 13 (@Mist.Rule.log_pow q4 13)) _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 14 _ 67 rfl rfl) _ _
                                                                                            (@Tropic.spot_intro _ _ 4 _ 67 rfl rfl) _ _ q17 (@Mist.Rule.log_inv _))
                                                                                          have q29 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 13 (Real.log q10) 67 rfl rfl
                                                                                          have q30 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 14 (Real.log q11) 67 rfl rfl
                                                                                          have q31 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 15 (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) 67 rfl rfl
                                                                                          have q32 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11))
                                                                                          have q33 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q31 q32)
                                                                                          have q34 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 16 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) q13) 67 rfl rfl
                                                                                          have q35 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 17 q13 67 rfl rfl
                                                                                          have q36 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) q13
                                                                                          have q37 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.radd _ _ _ _ q34 _ _ q35 _ _ q31 q36)
                                                                                          have q38 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 18 q14 67 rfl rfl) _ _ q35 _ _ q24 (Tropic.Op.subRow Mist.kit q9 q13)
                                                                                          have q39 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
                                                                                          have q40 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 19 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) 67 rfl rfl
                                                                                          have q41 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 1 (Real.log q4) 67 rfl rfl
                                                                                          have q42 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 9 (Real.log q3) 67 rfl rfl
                                                                                          have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q38) _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q41 _ _ q42 q39)
                                                                                          have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28) _ (Tropic.Lin.rzPlus _ _ _ q37 _ q43)
                                                                                          have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22) _ q44
                                                                                          have q47 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) D.r
                                                                                          have q48 := Tropic.Step.inv_good Mist.kit D.r q11 rfl true true
                                                                                          have q49 := Tropic.Step.inv_good Mist.kit D.r q11 rfl false false
                                                                                          have q52 := fun (q46 : Tropic.Good Mist.kit false false D.r) => have q50 := (Tropic.Step.of_zero Mist.kit q11 true (Iff.mpr q49 q46) :);
                                                                                            (@Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q47 (@pos E w D) (Iff.mp q48 q50) :)
                                                                                          have q58 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q4
                                                                                          have q59 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q4)) q58 (And.left
                                                                                            (Geo.slack_basic E w))
                                                                                          have q62 := fun (q57 : ¬Tropic.Good Mist.kit true false q10) => have q60 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q4 q10 6 rfl true)
                                                                                            (Tropic.Step.sign_cover _ _ q57) :); have q61 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q4 true q59 q60 :); (Tropic.Step.pos_one _ q61 :)
                                                                                          have q65 := fun (q63 : ¬Tropic.Good Mist.kit true false q11) => @Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q47 (@pos E w D) (Iff.mp q48
                                                                                            (Tropic.Step.sign_cover _ _ q63))
                                                                                          have q66 := Tropic.Step.prod_sign _ _ _ q12 (Tropic.Op.divRow Mist.kit q10 D.r) _ _ (Classical.byContradiction q62) (Classical.byContradiction q65)
                                                                                          have q68 := Tropic.Step.inv_good Mist.kit q6 q7 (@Eq.refl ℝ q7) true false
                                                                                          have q69 := Tropic.Step.inv_good Mist.kit D.r q11 rfl true false
                                                                                          have q70 := Tropic.Step.inv_good Mist.kit q5 (Tropic.Op.inv Mist.kit q5) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q5)) true false
                                                                                          have q71 := Iff.mpr q70 (Tropic.Step.pow_even Mist.kit q4 q5 6 rfl)
                                                                                          have q72 := Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit D.r q5) _ _ (Iff.mp q69 (Classical.byContradiction q65)) q71
                                                                                          have q75 := Tropic.Step.inv_good Mist.kit q6 q7 (@Eq.refl ℝ q7) true true
                                                                                          have q76 := Tropic.Step.inv_good Mist.kit q5 (Tropic.Op.inv Mist.kit q5) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q5)) true true
                                                                                          have q84 := Tropic.spot_intro Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1
                                                                                                                                      (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                                                                      Real.log (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                                                      fun h => Real.log D.r))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                                                                                      (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit
                                                                                                                                      (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6))
                                                                                                                                      (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                                                                                                                      Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9)
                                                                                            (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11))) (Tropic.fork Mist.kit 16
                                                                                            (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14) fun h => Tropic.Op.sub Mist.kit
                                                                                            (Real.log q3) (Real.log q4))))) }) 6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q5)))
                                                                                            (Real.log q6)) 67 rfl rfl
                                                                                          have q85 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                                                          have q92 := Tropic.Step.inv_good Mist.kit q6 q7 (@Eq.refl ℝ q7) false false
                                                                                          have q108 := fun (q105 : Tropic.Good Mist.kit false false q11) => have q106 := (Iff.mp q48 (Tropic.Step.of_zero Mist.kit q11 true q105) :);
                                                                                            (@Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q47 (@pos E w D) q106 :)
                                                                                          have q115 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) (Tropic.Op.leSub Mist.kit q3 q4) (And.right
                                                                                            (Geo.slack_basic E w))
                                                                                          have q123 := fun (q1 : (¬q3 / (D.r / q4 ^ 12) ≤ q4 ^ 13 / D.r :)) => have q56 := (fun (q54 : Tropic.Good Mist.kit true true
                                                                                            (Tropic.Op.sub Mist.kit q8 q12)) => have q55 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q12))
                                                                                            (Tropic.Op.leSub Mist.kit q8 q12) q54 :); (q1 q55 :) :); have q74 := (fun (q67 : ¬Tropic.Good Mist.kit true false q3) =>
                                                                                            have q73 := (Tropic.Step.prod_sign _ q3 _ q8 (Tropic.Op.divRow Mist.kit q3 q6) true _ (Tropic.Step.sign_cover _ _ q67) (Iff.mpr q68 q72) :);
                                                                                            (Mist.Rule.bridge_pn q8 q12 false q56 q66 q73 :) :); have q80 := (fun (q53 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q5)) =>
                                                                                            have q77 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Step.inv_good _ q5 _ (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q5)) _ _) q53) :);
                                                                                            have q78 := (Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit D.r q5) _ _ (Iff.mp q69 (Classical.byContradiction q65))
                                                                                            (Iff.mpr q76 q77) :); have q79 := (Tropic.Step.prod_sign _ _ _ q8 (Tropic.Op.divRow Mist.kit q3 q6) _ _ (Classical.byContradiction q74)
                                                                                            (Iff.mpr q75 q78) :); (Mist.Rule.bridge_pn q8 q12 false q56 q66 q79 :) :); have q81 := (Tropic.Step.prod_nz Mist.kit D.r
                                                                                            (Tropic.Op.inv Mist.kit q5) q6 (Tropic.Op.divRow Mist.kit D.r q5) q52 q80 :); have q82 := (Mist.Rule.log_mul _ _ _
                                                                                            (Tropic.Op.divRow Mist.kit D.r q5) q81 :); have q83 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
                                                                                            (Real.log (Tropic.Op.inv Mist.kit q5))) (Real.log q6)) true q82 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 3))
                                                                                            (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q17 q85) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q84 q83) :);
                                                                                            have q87 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q45) _ q86 :); have q90 := (fun
                                                                                            (q88 : Tropic.Good Mist.kit false false q3) => have q89 := (Tropic.Step.prod_sign _ _ _ q8 (Tropic.Op.divRow Mist.kit q3 q6) _ _
                                                                                            (Tropic.Step.of_zero Mist.kit q3 true q88) (Iff.mpr q68 q72) :); (Mist.Rule.bridge_pn q8 q12 false q56 q66 q89 :) :); have q94 := (fun
                                                                                            (q91 : Tropic.Good Mist.kit false false q7) => Tropic.Step.prod_nz Mist.kit D.r (Tropic.Op.inv Mist.kit q5) q6
                                                                                            (Tropic.Op.divRow Mist.kit D.r q5) q52 q80 (Iff.mp q92 q91) :); have q95 := (Tropic.Step.prod_nz Mist.kit q3 q7 q8
                                                                                            (Tropic.Op.divRow Mist.kit q3 q6) q90 q94 :); have q96 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q3 q6) q95 :);
                                                                                            have q97 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) false q96 :);
                                                                                            have q104 := (fun (q98 : Tropic.Good Mist.kit false false q10) => have q99 := (@Iff.mp (Tropic.Good Mist.kit false false q10)
                                                                                            (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q10 12 rfl) q98 :); have q100 := (@Iff.mpr
                                                                                            (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q5 11 rfl) q99 :);
                                                                                            have q101 := (Iff.mpr q76 (Tropic.Step.of_zero Mist.kit q5 true q100) :); have q102 := (Tropic.Step.prod_sign _ _ _ q6
                                                                                            (Tropic.Op.divRow Mist.kit D.r q5) _ _ (Iff.mp q69 (Classical.byContradiction q65)) q101 :); have q103 := (Tropic.Step.prod_sign _ _ _ q8
                                                                                            (Tropic.Op.divRow Mist.kit q3 q6) _ _ (Classical.byContradiction q74) (Iff.mpr q75 q102) :); (Mist.Rule.bridge_pn q8 q12 false q56 q66 q103 :) :);
                                                                                            have q109 := (Tropic.Step.prod_nz Mist.kit q10 q11 q12 (Tropic.Op.divRow Mist.kit q10 D.r) q104 q108 :); have q110 := (Mist.Rule.log_mul _ _ _
                                                                                            (Tropic.Op.divRow Mist.kit q10 D.r) q109 :); have q111 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                            (Real.log q10) (Real.log q11)) q13) true q110 :); have q114 := (fun (q112 : Tropic.Good Mist.kit true true q3) =>
                                                                                            have q113 := (Tropic.Step.prod_sign _ _ _ q8 (Tropic.Op.divRow Mist.kit q3 q6) _ _ q112 (Iff.mpr q68 q72) :);
                                                                                            (Mist.Rule.bridge_pn q8 q12 false q56 q66 q113 :) :); have q116 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q40
                                                                                            (Mist.Rule.bridge_lr q3 q4 false q115 q114) :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16)))
                                                                                            (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q34 q111) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19))) q116 :); have q118 := (Tropic.Lin.plus _ _ _ _
                                                                                            (Tropic.Pack.spot (Nat.pow 67 11)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q23 q97) _ q117 :); have q121 := (fun
                                                                                            (q119 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit q10 q11 q12 (Tropic.Op.divRow Mist.kit q10 D.r) q104 q108
                                                                                            (Tropic.Step.sign_zero _ _ q66 q119) :);
                                                                                            (Tropic.Lin.finish Mist.kit ({ base := 67, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0
                                                                                                                             (fun h => Real.log q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => Real.log
                                                                                                                             (Tropic.Op.inv Mist.kit q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log D.r)))
                                                                                                                             (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log
                                                                                                                             (Tropic.Op.inv Mist.kit q5))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log
                                                                                                                             (Tropic.Op.inv Mist.kit q5))) (Real.log q6)) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8
                                                                                                                             (fun h => Real.log q7) fun h => Real.log q3)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                                                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                               (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 12 (fun h => q9) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Real.log q11)))
                                                                                               (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit
                                                                                               (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) q13) (Tropic.fork Mist.kit 17 (fun h => q13) (Tropic.fork Mist.kit 18 (fun h => q14)
                                                                                               fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4))))) }) true q14 true (Tropic.Pack.spot (Nat.pow 67 18))
                                                                                               (@Tropic.spot_intro _ _ 18 _ 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                               (Tropic.Pack.spot (Nat.pow 67 1)) 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 2))
                                                                                               (Tropic.Pack.spot (Nat.pow 67 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.spot (Nat.pow 67 4)) (Tropic.Pack.spot (Nat.pow 67 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 5))))))) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 6)) (Tropic.Pack.spot (Nat.pow 67 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 67 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 8)) (Tropic.Pack.spot
                                                                                               (Nat.pow 67 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 9))
                                                                                               (Tropic.Pack.spot (Nat.pow 67 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 11)) (Tropic.Pack.spot (Nat.pow 67 12))) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 67 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 13)) 1)
                                                                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 1)) 13))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 67 14)) (Tropic.Pack.spot (Nat.pow 67 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 13)) (Tropic.Pack.spot (Nat.pow 67 14))) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 67 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 16)) (Tropic.Pack.spot (Nat.pow 67 17)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 67 18)) (Tropic.Pack.spot (Nat.pow 67 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.spot (Nat.pow 67 19)) (Tropic.Pack.spot (Nat.pow 67 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 9)))))))) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 11))
                                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19))))))
                                                                                               (Tropic.Lin.plus _ _ _ _ _ q87 _ q118) 0 (@Tropic.checked _ _ _ 67 rfl rfl) (Mist.Rule.bridge_s q8 q12 false q56 q121) :)
                                                                                          exact Classical.byContradiction q123))
  intro b hb
  have hb' : b * E.slack w ^ 12 < D.r := by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := Geo.slack E w
                                             let q3 : ℝ := Tropic.Op.pow Mist.kit q2 12
                                             let q4 : ℝ := Tropic.Op.mul Mist.kit b q3
                                             let q5 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q3)) (Real.log q4)
                                             let q6 : ℝ := Tropic.Op.div Mist.kit D.r q3
                                             let q7 := Real.log q6
                                             let q8 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q3))) q7
                                             let q9 : ℝ := Tropic.Op.sub Mist.kit q7 (Real.log b)
                                             let q10 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log b) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                      Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log b) (Real.log q3))) (Tropic.fork Mist.kit 3 (fun h => q5) (Tropic.fork Mist.kit 4 (fun h =>
                                                                                      Real.log q4) fun h => Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log D.r)
                                               (Tropic.fork Mist.kit 7 (fun h => Real.log (Tropic.Op.inv Mist.kit q3)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit
                                               (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q3))) fun h => q8) (Tropic.fork Mist.kit 11 (fun h => q7) fun h => q9))) }
                                             have q11 := Tropic.spot_intro Mist.kit q10 4 (Real.log q4) 27 rfl rfl
                                             have q12 := Tropic.spot_intro Mist.kit q10 2 (Tropic.Op.add Mist.kit (Real.log b) (Real.log q3)) 27 rfl rfl
                                             have q13 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q3)) (Real.log q4)
                                             have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 3 q5 27 rfl rfl) _ _ q11 _ _ q12 q13
                                             have q15 := Tropic.spot_intro Mist.kit q10 6 (Real.log D.r) 27 rfl rfl
                                             have q16 := Tropic.spot_intro Mist.kit q10 5 (Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q4)) 27 rfl rfl
                                             have q17 := Tropic.Op.subRow Mist.kit (Real.log D.r) (Real.log q4)
                                             have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q11 _ _ q15 q17)
                                             have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _
                                               (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q18)
                                             have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q10 _ _ (@Tropic.spot_intro _ q10 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q10 1 _ 27 rfl rfl) _ _
                                               (@Tropic.spot_intro _ q10 8 _ 27 rfl rfl) (@Mist.Rule.log_inv q3)) _ (@Tropic.Lin.rzNeg _ q10 _ (@Tropic.Lin.radd _ q10 _ _ q15 _ _ (@Tropic.spot_intro _ q10 7 _ 27 rfl rfl) _ _
                                               (@Tropic.spot_intro _ q10 9 _ 27 rfl rfl) rfl))
                                             have q21 := Tropic.spot_intro Mist.kit q10 0 (Real.log b) 27 rfl rfl
                                             have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 12 q9 27 rfl rfl) _ _ q21 _ _ (Tropic.spot_intro Mist.kit q10 11 q7 27 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log b))
                                             have q23 := Tropic.spot_intro Mist.kit q10 9 (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q3))) 27 rfl rfl
                                             have q24 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q3))) q7
                                             have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 10 q8 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 11 q7 27 rfl rfl) _ _ q23 q24
                                             have q26 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q22)
                                             have q27 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q26)
                                             have q28 := Tropic.spot_intro Mist.kit q10 8 (Tropic.Step.zero Mist.kit) 27 rfl rfl
                                             have q29 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                             have q30 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q28 q29)
                                             let q33 : ℝ := Tropic.Op.sub Mist.kit q6 b
                                             have q35 := fun (q32 : Tropic.Good Mist.kit true true q33) => have q34 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q33) (Tropic.Op.leSub Mist.kit q6 b) q32 :);
                                               (Iff.mp (Tropic.Op.ltNot Mist.kit b q6) hb q34 :)
                                             have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q10 _ (@Tropic.Lin.radd _ q10 _ _ (@Tropic.spot_intro _ q10 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q10 1 _ 27 rfl rfl) _ _ q28
                                               (@Mist.Rule.log_inv q3))) _ (@Tropic.Lin.radd _ q10 _ _ q15 _ _ (@Tropic.spot_intro _ q10 7 _ 27 rfl rfl) _ _ q23 rfl)
                                             have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzPlus _ q10 _ (@Tropic.Lin.rzNeg _ q10 _ q25) _ (@Tropic.Lin.rzNeg _ q10 _ q22))
                                             have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q10 _ (@Tropic.Lin.radd _ q10 _ _ q21 _ _ (@Tropic.spot_intro _ q10 1 _ 27 rfl rfl) _ _ q12 rfl) _ (@Tropic.Lin.rzPlus _ q10 _
                                               (@Tropic.Lin.rzNeg _ q10 _ q14) _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q11 _ _ q15 q17))) _ q38
                                             have q40 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                             have q41 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q28 q40)
                                             have q51 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q2
                                             have q52 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q2)) q51 (And.left (Geo.slack_basic E w))
                                             have q54 := fun (q49 : Tropic.Good Mist.kit false false q3) => have q50 := (@Iff.mp (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false q2)
                                               (Tropic.Step.pow_zero_link Mist.kit q2 q3 11 rfl) q49 :); have q53 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q2 true q52 (Tropic.Step.of_zero Mist.kit q2 true q50) :);
                                               (Tropic.Step.pos_one _ q53 :)
                                             have q60 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q3)) false false
                                             have q63 := fun (q59 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q3)) => have q61 := (@Iff.mp (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false q2)
                                               (Tropic.Step.pow_zero_link Mist.kit q2 q3 11 rfl) (Iff.mp q60 q59) :); have q62 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q2 true q52 (Tropic.Step.of_zero Mist.kit q2 true q61) :);
                                               (Tropic.Step.pos_one _ q62 :)
                                             have q75 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q3)) true false
                                             have q76 := Iff.mpr q75 (Tropic.Step.pow_even Mist.kit q2 q3 6 rfl)
                                             have q86 := fun (q84 : ¬Tropic.Good Mist.kit true false q33) => have q85 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q33) (Tropic.Op.leSub Mist.kit q6 b) (Tropic.Step.sign_cover _ _ q84) :);
                                               (Iff.mp (Tropic.Op.ltNot Mist.kit b q6) hb q85 :)
                                             have q105 := fun (q1 : (¬b * q2 ^ 12 < D.r :)) => have q45 := (fun (q43 : ¬Tropic.Op.le Mist.kit D.r q4) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q4 D.r) q43) :); have q46 := (@Iff.mp _
                                               (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q4)) (Tropic.Op.leSub Mist.kit D.r q4) (Classical.byContradiction q45) :); have q74 := (fun
                                               (q36 : ¬Tropic.Good Mist.kit true true D.r) => have q48 := (fun (q42 : Tropic.Good Mist.kit false false b) => have q47 := (Tropic.Step.prod_sign Mist.kit b q3 q4 (@Eq.refl ℝ q4) true false
                                               (Tropic.Step.of_zero Mist.kit b true q42) (Tropic.Step.pow_even Mist.kit q2 q3 6 rfl) :); (q36 (Mist.Rule.bridge_nn D.r q4 true q46 q47) :) :); have q55 := (Mist.Rule.log_mul _ _ _ rfl
                                               (Tropic.Step.prod_nz Mist.kit b q3 q4 rfl q48 q54) :); have q56 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q10 3 q5 27 rfl rfl)
                                               (Tropic.Step.of_zero Mist.kit q5 false q55) :); have q58 := (fun (q57 : Tropic.Good Mist.kit false false D.r) => q36 (Tropic.Step.of_zero Mist.kit D.r true q57) :);
                                               have q64 := (Tropic.Step.prod_nz Mist.kit D.r (Tropic.Op.inv Mist.kit q3) q6 (Tropic.Op.divRow Mist.kit D.r q3) q58 q63 :); have q65 := (Mist.Rule.log_mul _ _ _
                                               (Tropic.Op.divRow Mist.kit D.r q3) q64 :); have q66 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q10 10 q8 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q8 false q65) :);
                                               have q67 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q16 (Mist.Rule.bridge_lr D.r q4 false q46 q36) :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 27 5))) q67 (Tropic.Pack.spot (Nat.pow 27 10)) q66 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 3)) q56 _ q68 :); have q72 := (fun
                                               (q70 : Tropic.Good Mist.kit true true b) => have q71 := (Tropic.Step.prod_sign Mist.kit b q3 q4 (@Eq.refl ℝ q4) true false q70 (Tropic.Step.pow_even Mist.kit q2 q3 6 rfl) :); (q36
                                               (Mist.Rule.bridge_nn D.r q4 true q46 q71) :) :); (Tropic.Lin.finish Mist.kit q10 true q9 true (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.spot_intro Mist.kit q10 12 q9 27 rfl rfl)
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
                                               (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7))
                                               (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot
                                               (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10))
                                               (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12))
                                               (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 27 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q69) 0
                                               (@Tropic.checked _ q10 _ 27 rfl rfl) (Mist.Rule.bridge_s q6 b false q35 q72) :) :); have q77 := (Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit D.r q3) _ _
                                               (Classical.byContradiction q74) q76 :); have q79 := (fun (q31 : Tropic.Good Mist.kit false false b) => Mist.Rule.bridge_pn q6 b false q35 (Tropic.Step.of_zero Mist.kit b false q31) q77 :);
                                               have q80 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit b q3 q4 rfl q79 q54) :); have q81 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q10 3 q5 27 rfl rfl)
                                               (Tropic.Step.of_zero Mist.kit q5 true q80) :); have q88 := (fun (q83 : ¬Tropic.Good Mist.kit true true b) => Mist.Rule.bridge_np q6 b false (Classical.byContradiction q86) q83 q77 :);
                                               have q89 := (Tropic.Step.prod_sign Mist.kit b q3 q4 (@Eq.refl ℝ q4) true false (Classical.byContradiction q88) (Tropic.Step.pow_even Mist.kit q2 q3 6 rfl) :); have q91 := (fun
                                               (q82 : Tropic.Good Mist.kit true false q4) => Tropic.Step.prod_nz Mist.kit b q3 q4 rfl q79 q54 (Tropic.Step.sign_zero _ _ q82 q89) :); have q92 := (Tropic.Lin.ofGood _ _ true q9 false _ _ q16
                                               (Mist.Rule.bridge_l D.r q4 true q46 q91) :); have q95 := (fun (q93 : Tropic.Good Mist.kit false false D.r) => Mist.Rule.bridge_np D.r q4 true q46 q91
                                               (Tropic.Step.of_zero Mist.kit D.r false q93) :); have q96 := (Tropic.Step.prod_nz Mist.kit D.r (Tropic.Op.inv Mist.kit q3) q6 (Tropic.Op.divRow Mist.kit D.r q3) q95 q63 :);
                                               have q97 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit D.r q3) q96 :); have q98 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q10 10 q8 27 rfl rfl)
                                               (Tropic.Step.of_zero Mist.kit q8 true q97) :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 5)) q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q98 :);
                                               have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q81 _ q99 :); have q103 := (fun (q101 : Tropic.Good Mist.kit true false q6) =>
                                               Tropic.Step.prod_nz Mist.kit D.r (Tropic.Op.inv Mist.kit q3) q6 (Tropic.Op.divRow Mist.kit D.r q3) q95 q63 (Tropic.Step.sign_zero _ _ q101 q77) :);
                                               (Tropic.Lin.finish Mist.kit q10 true q9 false (Tropic.Pack.spot (Nat.pow 27 12)) (@Tropic.spot_intro _ _ 12 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))))
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 27 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))))
                                                  (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 27 10)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q100) 0 (@Tropic.checked _ q10 _ 27 rfl rfl) (Mist.Rule.bridge_sr q6 b true q35 q103) :)
                                             exact Classical.byContradiction q105)
  filter_upwards [D.near, D.far hb'] with X hx hx'
  rw [Chart.std_t]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (eval (FF.param E D.center) X)
   let q3 := Real.log q2
   let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log b) q3
   let q5 : ℝ := Tropic.Op.pow Mist.kit (Geo.slack E w) 12
   let q6 : ℝ := Tropic.Op.mul Mist.kit b q5
   let q7 := Model.rho E.toModel w (X - D.center)
   let q8 : ℝ := Tropic.Op.mul Mist.kit q2 q5
   have q9 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q3) fun h => Real.log b)) (Tropic.fork Mist.kit 3
                                              (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5))
                                              (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) fun h =>
     Real.log q7)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q3 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)) (Tropic.fork Mist.kit 11
     (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)))) }) 2 (Real.log b) 27 rfl rfl
   have q10 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q3) fun h => Real.log b)) (Tropic.fork Mist.kit 3
                                               (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5))
                                               (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) fun h =>
     Real.log q7)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q3 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)) (Tropic.fork Mist.kit 11
     (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)))) }) 3 (Real.log q5) 27 rfl rfl
   have q11 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q3) fun h => Real.log b)) (Tropic.fork Mist.kit 3
                                               (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5))
                                               (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) fun h =>
     Real.log q7)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q3 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)) (Tropic.fork Mist.kit 11
     (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)))) }) 4 (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) 27 rfl rfl
   have q12 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5))
   have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q12)
   have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 27 rfl rfl) _ _ q11 (@Tropic.Op.subRow _ _ _)
   have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 q4 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 27 rfl rfl) _ _ q9 (Tropic.Op.subRow Mist.kit (Real.log b) q3)
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
   have q17 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q3) fun h => Real.log b)) (Tropic.fork Mist.kit 3
                                               (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5))
                                               (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) fun h =>
     Real.log q7)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q3 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)) (Tropic.fork Mist.kit 11
     (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)))) }) 7 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) 27 rfl rfl
   have q18 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q3) fun h => Real.log b)) (Tropic.fork Mist.kit 3
                                               (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5))
                                               (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) fun h =>
     Real.log q7)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q3 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)) (Tropic.fork Mist.kit 11
     (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)))) }) 6 (Real.log q6) 27 rfl rfl
   have q19 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q3) fun h => Real.log b)) (Tropic.fork Mist.kit 3
                                               (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5))
                                               (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) fun h =>
     Real.log q7)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q3 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)) (Tropic.fork Mist.kit 11
     (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)))) }) 8 (Real.log q7) 27 rfl rfl
   have q20 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q6)
   have q21 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q20)
   have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 1 q3 27 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro _ _ 9 _ 27 rfl rfl) rfl
   have q23 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q3) fun h => Real.log b)) (Tropic.fork Mist.kit 3
                                               (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5))
                                               (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) fun h =>
     Real.log q7)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q3 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)) (Tropic.fork Mist.kit 11
     (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)))) }) 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)) 27 rfl rfl
   have q24 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q3) fun h => Real.log b)) (Tropic.fork Mist.kit 3
                                               (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5))
                                               (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) fun h =>
     Real.log q7)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q3 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)) (Tropic.fork Mist.kit 11
     (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)))) }) 11 (Real.log q8) 27 rfl rfl
   have q25 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q3) fun h => Real.log b)) (Tropic.fork Mist.kit 3
                                               (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5))
                                               (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) fun h =>
     Real.log q7)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q3 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)) (Tropic.fork Mist.kit 11
     (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)))) }) 9 (Tropic.Op.add Mist.kit q3 (Real.log q5)) 27 rfl rfl
   have q26 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)
   have q27 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 q26)
   have q28 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q3) fun h => Real.log b)) (Tropic.fork Mist.kit 3
                                               (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5))
                                               (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) fun h =>
     Real.log q7)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q3 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)) (Tropic.fork Mist.kit 11
     (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)))) }) 12 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)) 27 rfl rfl
   have q29 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q8)
   have q30 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q24 _ _ q19 q29)
   have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22) _ q30
   have q32 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q31)
   let q41 : ℝ := Tropic.Op.sub Mist.kit q7 q6
   have q43 := fun (q40 : Tropic.Good Mist.kit true true q41) => have q42 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q41) (Tropic.Op.leSub Mist.kit q7 q6) q40 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q6 q7) hx' q42 :)
   have q47 := Tropic.Step.pow_even Mist.kit (Geo.slack E w) q5 6 rfl
   have q49 := And.right (@And.right _ _ (@param_local E w _ X (@lt E w X D h hx)))
   have q50 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q8)) (Tropic.Op.leSub Mist.kit q7 q8) q49
   have q56 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q3) fun h => Real.log b)) (Tropic.fork Mist.kit 3
                                               (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5))
                                               (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) fun h =>
     Real.log q7)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q3 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)) (Tropic.fork Mist.kit 11
     (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)))) }) 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) (Real.log q6)) 27 rfl rfl
   have q60 := fun (q58 : ¬Tropic.Good Mist.kit true false q41) => have q59 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q41) (Tropic.Op.leSub Mist.kit q7 q6) (Tropic.Step.sign_cover _ _ q58) :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q6 q7) hx' q59 :)
   have q79 := fun (q1 : ¬b ≤ q2) => have q36 := (fun (q34 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit b q2)) => have q35 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit b q2))
     (Tropic.Op.leSub Mist.kit b q2) q34 :); (q1 q35 :) :); have q38 := (fun (q33 : Tropic.Good Mist.kit false false b) => Mist.Rule.bridge_pn b q2 false q36 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     (Tropic.Step.of_zero Mist.kit b true q33) :); have q46 := (fun (q44 : ¬Tropic.Good Mist.kit true false b) => Mist.Rule.bridge_pn b q2 false q36 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q44) :);
     have q48 := (Tropic.Step.prod_sign Mist.kit b q5 q6 (@Eq.refl ℝ q6) false false (Classical.byContradiction q46) q47 :); have q53 := (fun (q39 : Tropic.Good Mist.kit false false q5) =>
     have q51 := (Tropic.Step.prod_sign _ q2 _ q8 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q5 true q39) :); (Mist.Rule.bridge_pn q7 q6 false q43 q48 (Mist.Rule.bridge_nn q7 q8 true q50 q51) :) :);
     have q54 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit b q5 q6 rfl q38 q53) :); have q55 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5))
     (Real.log q6)) true q54 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q56 q55) :); have q63 := (fun (q61 : Tropic.Good Mist.kit true true q6) =>
     Tropic.Step.prod_nz Mist.kit b q5 q6 rfl q38 q53 (Tropic.Step.sign_zero _ _ q48 q61) :); have q64 := (Mist.Rule.bridge_l q7 q6 false (Classical.byContradiction q60) q63 :); have q68 := (fun
     (q65 : Tropic.Good Mist.kit false false q2) => have q66 := (Tropic.Step.prod_sign Mist.kit q2 q5 q8 (@Eq.refl ℝ q8) true false (Tropic.Step.of_zero Mist.kit q2 true q65) q47 :); (Mist.Rule.bridge_pn q7 q6 false q43 q48
     (Mist.Rule.bridge_nn q7 q8 true q50 q66) :) :); have q69 := (Tropic.Step.prod_nz Mist.kit q2 q5 q8 rfl q68 q53 :); have q70 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5))
     (Real.log q8)) false (Mist.Rule.log_mul _ _ _ rfl q69) :); have q71 := (Mist.Rule.bridge_lr q7 q8 false q50 (Mist.Rule.bridge_pn q7 q6 false q43 q48) :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 10))
     (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q23 q70) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ true q4 true _ _ q28 q71) :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 7))
     (Tropic.Lin.ofGood _ _ true q4 false _ _ q17 q64) _ q72 :); have q77 := (fun (q74 : Tropic.Good Mist.kit true true q2) => have q75 := (Tropic.Step.prod_sign Mist.kit q2 q5 q8 (@Eq.refl ℝ q8) true false q74 q47 :);
     (Mist.Rule.bridge_pn q7 q6 false q43 q48 (Mist.Rule.bridge_nn q7 q8 true q50 q75) :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q3) fun h => Real.log b)) (Tropic.fork Mist.kit 3 (fun h =>
                                      Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log b) (Real.log q5)) (Real.log q6))))
                                      (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) fun h => Real.log q7))
        (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q3 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q5)) (Real.log q8)) (Tropic.fork Mist.kit 11 (fun h =>
        Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)))) }) true q4 true (Tropic.Pack.spot (Nat.pow 27 0)) (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5))
        (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot
        (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q73) 0 (@Tropic.checked _ _ _ 27 rfl rfl)
        (Mist.Rule.bridge_s b q2 false q36 q77) :)
   exact Classical.byContradiction q79)

lemma Holds.cauchy (hf : D.Holds f A) (h : D.Price L C) (i : Fin n) :
    w.v (cf i ((L.jet n).get f)) ≤ A * C ^ i.val := by
  obtain ⟨i, hi⟩ := i
  induction i generalizing A f with
  | zero =>
    rw [L.get_peel (hf.reg h.mem) n, map_add, cf_con,
      ← pow_one (ind : Jet n ℂ), cf_mul_ind_pow]
    simpa using hf.le h.mem
  | succ i ih =>
    rw [L.get_peel (hf.reg h.mem) n, map_add, cf_con,
      ← pow_one (ind : Jet n ℂ), cf_mul_ind_pow]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    rw [if_pos (by omega), show diff (⟨i+1,hi⟩ : Fin n) 1 = ⟨i,by omega⟩
      from Fin.ext (by simp [diff_val]), pow_succ', ← mul_assoc]
    exact ih (h.tail hf) _

lemma Holds.taylor (hf : D.Holds f A) (h : D.Tiny) (i : Fin n) :
    w.v (cf i ((taylorAt E n D.center).get f)) ≤ A * (E.slack w ^ 13 / D.r) ^ i.val :=
  hf.cauchy h.price i

lemma Holds.moving (hf : D.Holds f A) (h : D.Tiny) (i : Fin n) :
    D.half.Holds (cf i (OAI.NumberTheory.ShaFiniteness.Jets.moving n f)) (A * (E.slack w ^ 14 / D.r) ^ i.val) := by
  refine ⟨fun hp => moving_reg i (hf.reg (D.half_sub _ hp)), ?_⟩
  intro P hp
  rw [moving_eval i (hf.reg (D.half_sub _ hp))]
  exact (hf.restrict (D.half_sub' hp)).cauchy ((h.half.recenter P).price.mono
    (by rw [recenter_r, half_r]; (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := Geo.slack E w
                                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q4 := World.loss w 2
                                  let q5 : ℝ := Tropic.Op.pow Mist.kit q2 13
                                  let q6 : ℝ := Tropic.Op.div Mist.kit D.r q4
                                  let q7 : ℝ := Tropic.Op.div Mist.kit q5 q6
                                  let q8 := Real.log q7
                                  let q9 : ℝ := Tropic.Op.pow Mist.kit q2 14
                                  let q10 : ℝ := Tropic.Op.div Mist.kit q9 D.r
                                  let q11 := Real.log q10
                                  let q12 : ℝ := Tropic.Op.sub Mist.kit q8 q11
                                  have q13 := Tropic.spot_intro Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                              (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                    (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                    (Tropic.Op.inv Mist.kit q6))) q8) (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16
                                    (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                                    (Tropic.Op.inv Mist.kit D.r))) q11) (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) 2 (Real.log
                                    (Tropic.Op.inv Mist.kit q4)) 69 rfl rfl
                                  have q14 := Tropic.spot_intro Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                              (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                    (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                    (Tropic.Op.inv Mist.kit q6))) q8) (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16
                                    (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                                    (Tropic.Op.inv Mist.kit D.r))) q11) (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) 3
                                    (Real.log q4) 69 rfl rfl
                                  have q15 := Tropic.spot_intro Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                              (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                    (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                    (Tropic.Op.inv Mist.kit q6))) q8) (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16
                                    (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                                    (Tropic.Op.inv Mist.kit D.r))) q11) (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) 4
                                    (Tropic.Step.zero Mist.kit) 69 rfl rfl
                                  have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Mist.Rule.log_inv q4)
                                  have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 69 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro _ _ 6 _ 69 rfl rfl) rfl)
                                  have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 69 rfl rfl) 1 13
                                    (@Mist.Rule.log_pow q2 13))) _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                  have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 _ 69 rfl rfl) _ _ q15 (@Mist.Rule.log_inv q6))) _
                                    (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ _ 9 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 _ 69 rfl rfl) rfl)
                                  have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 69 rfl rfl)
                                    (@Tropic.Op.subRow _ _ _)) _ q19
                                  have q21 := Tropic.spot_intro Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                              (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                    (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                    (Tropic.Op.inv Mist.kit q6))) q8) (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16
                                    (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                                    (Tropic.Op.inv Mist.kit D.r))) q11) (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) 11
                                    (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) q8) 69 rfl rfl
                                  have q22 := Tropic.spot_intro Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                              (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                    (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                    (Tropic.Op.inv Mist.kit q6))) q8) (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16
                                    (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                                    (Tropic.Op.inv Mist.kit D.r))) q11) (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) 12 q8 69 rfl rfl
                                  have q23 := Tropic.spot_intro Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                              (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                    (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                    (Tropic.Op.inv Mist.kit q6))) q8) (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16
                                    (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                                    (Tropic.Op.inv Mist.kit D.r))) q11) (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) 10
                                    (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) 69 rfl rfl
                                  have q24 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) q8
                                  have q25 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q23 q24)
                                  have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 13 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 69 rfl rfl) 1 14 (@Mist.Rule.log_pow q2 14)) _
                                    (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 14 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 69 rfl rfl) _ _ q15 (@Mist.Rule.log_inv _))
                                  have q27 := Tropic.spot_intro Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                              (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                    (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                    (Tropic.Op.inv Mist.kit q6))) q8) (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16
                                    (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                                    (Tropic.Op.inv Mist.kit D.r))) q11) (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) 13
                                    (Real.log q9) 69 rfl rfl
                                  have q28 := Tropic.spot_intro Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                              (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                    (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                    (Tropic.Op.inv Mist.kit q6))) q8) (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16
                                    (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                                    (Tropic.Op.inv Mist.kit D.r))) q11) (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) 14 (Real.log
                                    (Tropic.Op.inv Mist.kit D.r)) 69 rfl rfl
                                  have q29 := Tropic.spot_intro Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                              (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                    (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                    (Tropic.Op.inv Mist.kit q6))) q8) (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16
                                    (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                                    (Tropic.Op.inv Mist.kit D.r))) q11) (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) 15
                                    (Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) 69 rfl rfl
                                  have q30 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r)))
                                  have q31 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q29 q30)
                                  have q32 := Tropic.spot_intro Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                              (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                    (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                    (Tropic.Op.inv Mist.kit q6))) q8) (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16
                                    (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                                    (Tropic.Op.inv Mist.kit D.r))) q11) (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) 16
                                    (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) q11) 69 rfl rfl
                                  have q33 := Tropic.spot_intro Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                              (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                    (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                    (Tropic.Op.inv Mist.kit q6))) q8) (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16
                                    (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                                    (Tropic.Op.inv Mist.kit D.r))) q11) (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) 17 q11 69 rfl rfl
                                  have q34 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) q11
                                  have q35 := Tropic.Lin.rzPlus _ _ _ q31 _ (Tropic.Lin.radd _ _ _ _ q32 _ _ q33 _ _ q29 q34)
                                  have q36 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 18 q12 69 rfl rfl) _ _ q33 _ _ q22 (Tropic.Op.subRow Mist.kit q8 q11)
                                  have q37 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q2)
                                  have q38 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 19 _ 69 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 69 rfl rfl) _ _ q14 q37
                                  have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) _ q38
                                  have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26) _ (Tropic.Lin.rzPlus _ _ _ q35 _ q39)
                                  have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20) _ q40
                                  have q47 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) D.r
                                  have q49 := fun (q46 : ¬Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit D.r)) => @Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q47 (@pos E w D) (@Iff.mp _ _
                                    (@Tropic.Step.inv_good _ _ _ rfl _ _) (@Tropic.Step.sign_cover _ _ q46))
                                  have q50 := Tropic.Step.prod_sign Mist.kit q9 (Tropic.Op.inv Mist.kit D.r) q10 (Tropic.Op.divRow Mist.kit q9 D.r) false false (Tropic.Step.pow_even Mist.kit q2 q9 7 rfl) (Classical.byContradiction q49)
                                  have q51 := Tropic.Step.inv_good Mist.kit q6 (Tropic.Op.inv Mist.kit q6) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q6)) false false
                                  have q57 := Tropic.spot_intro Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                              (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                    (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                    (Tropic.Op.inv Mist.kit q6))) q8) (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16
                                    (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                                    (Tropic.Op.inv Mist.kit D.r))) q11) (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) 7
                                    (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) 69 rfl rfl
                                  have q58 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                  have q74 := fun (q72 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit D.r)) => @Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q47 (@pos E w D) (@Iff.mp _ _
                                    (@Tropic.Step.inv_good _ _ _ rfl _ _) (@Tropic.Step.of_zero _ _ _ q72))
                                  have q80 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q2
                                  have q81 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q2)) q80 (And.left (Geo.slack_basic E w))
                                  have q84 := fun (q79 : ¬Tropic.Good Mist.kit true false q5) => have q82 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q2 q5 6 rfl true) (Tropic.Step.sign_cover _ _ q79) :); have q83 := (Mist.Rule.bridge_nn
                                    (Tropic.Step.one Mist.kit) q2 true q81 q82 :); (Tropic.Step.pos_one _ q83 :)
                                  have q86 := Tropic.Step.inv_good Mist.kit q6 (Tropic.Op.inv Mist.kit q6) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q6)) true true
                                  have q89 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q2)) (Tropic.Op.leSub Mist.kit q4 q2) (And.right (Geo.slack_basic E w))
                                  have q90 := Tropic.spot_intro Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                              (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                    (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                    (Tropic.Op.inv Mist.kit q6))) q8) (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16
                                    (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                                    (Tropic.Op.inv Mist.kit D.r))) q11) (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) 19
                                    (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) 69 rfl rfl
                                  have q98 := fun (q1 : (¬q2 ^ 13 / (D.r / q4) ≤ q2 ^ 14 / D.r :)) => have q45 := (fun (q43 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q10)) => have q44 := (@Iff.mpr _
                                    (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q10)) (Tropic.Op.leSub Mist.kit q7 q10) q43 :); (q1 q44 :) :); have q54 := (fun (q42 : Tropic.Good Mist.kit false false q6) =>
                                    have q52 := (Tropic.Step.prod_right _ q5 _ q7 (Tropic.Op.divRow Mist.kit q5 q6) (Iff.mpr q51 q42) :); (Mist.Rule.bridge_pn q7 q10 false q45 q50 (Tropic.Step.of_zero Mist.kit q7 true q52) :) :);
                                    have q55 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit D.r q4) q54 :); have q56 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log
                                    (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) true q55 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q15 q58) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 69 7))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q57 q56) :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q41) _ q59 :); have q63 := (fun
                                    (q61 : Tropic.Good Mist.kit false false q7) => Mist.Rule.bridge_pn q7 q10 false q45 q50 (Tropic.Step.of_zero Mist.kit q7 true q61) :); have q64 := (Mist.Rule.log_mul _ _ _
                                    (Tropic.Op.divRow Mist.kit q5 q6) q63 :); have q65 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) q8) false q64 :);
                                    have q71 := (fun (q66 : Tropic.Good Mist.kit false false q9) => have q67 := (@Iff.mp (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false q2)
                                    (Tropic.Step.pow_zero_link Mist.kit q2 q9 13 rfl) q66 :); have q68 := (@Iff.mpr (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false q2)
                                    (Tropic.Step.pow_zero_link Mist.kit q2 q5 12 rfl) q67 :); have q69 := (Tropic.Step.prod_left _ _ (Tropic.Op.inv Mist.kit q6) q7 (Tropic.Op.divRow Mist.kit q5 q6) q68 :);
                                    (Mist.Rule.bridge_pn q7 q10 false q45 q50 (Tropic.Step.of_zero Mist.kit q7 true q69) :) :); have q75 := (Tropic.Step.prod_nz Mist.kit q9 (Tropic.Op.inv Mist.kit D.r) q10
                                    (Tropic.Op.divRow Mist.kit q9 D.r) q71 q74 :); have q76 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q9 D.r) q75 :); have q77 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                                    (Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) q11) true q76 :); have q88 := (fun (q78 : Tropic.Good Mist.kit true true q4) => have q85 := (Tropic.Step.prod_sign _ _ _ q6
                                    (Tropic.Op.divRow Mist.kit D.r q4) _ _ (@Iff.mp _ _ (@Tropic.Step.inv_good _ _ _ rfl _ _) (Classical.byContradiction q49)) (@Iff.mpr _ _ (@Tropic.Step.inv_good _ q4 _ rfl _ _) q78) :);
                                    have q87 := (Tropic.Step.prod_sign _ _ _ q7 (Tropic.Op.divRow Mist.kit q5 q6) _ _ (Classical.byContradiction q84) (Iff.mpr q86 q85) :); (Mist.Rule.bridge_pn q7 q10 false q45 q50 q87 :) :);
                                    have q91 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q90 (Mist.Rule.bridge_lr q4 q2 false q89 q88) :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16)))
                                    (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q32 q77) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 19))) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 11))
                                    (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q21 q65) _ q92 :); have q96 := (fun (q94 : Tropic.Good Mist.kit true true q10) => Tropic.Step.prod_nz Mist.kit q9 (Tropic.Op.inv Mist.kit D.r) q10
                                    (Tropic.Op.divRow Mist.kit q9 D.r) q71 q74 (Tropic.Step.sign_zero _ _ q50 q94) :);
                                    (Tropic.Lin.finish Mist.kit ({ base := 69, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q2)
                                                                     (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.inv Mist.kit q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Step.zero Mist.kit)))
                                                                     (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4)))
                                                                     (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6))
                                                                     (Tropic.fork Mist.kit 8 (fun h => Real.log q6) fun h => Real.log (Tropic.Op.inv Mist.kit q6))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10
                                       (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q6))) q8)
                                       (Tropic.fork Mist.kit 12 (fun h => q8) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Real.log (Tropic.Op.inv Mist.kit D.r)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                       Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit D.r))) q11)
                                       (Tropic.fork Mist.kit 17 (fun h => q11) (Tropic.fork Mist.kit 18 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2))))) }) true q12 true (Tropic.Pack.spot (Nat.pow 69 18))
                                       (@Tropic.spot_intro _ _ 18 _ 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 69 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 1)) 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 69 2)) (Tropic.Pack.spot (Nat.pow 69 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 5))
                                       (Tropic.Pack.spot (Nat.pow 69 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 7)) (Tropic.Pack.spot
                                       (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot
                                       (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0)) (Tropic.Pack.spot (Nat.pow 69 9))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 69 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 11)) (Tropic.Pack.spot (Nat.pow 69 12)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 69 1)) 14))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 14)) (Tropic.Pack.spot (Nat.pow 69 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 4))))))
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 13)) (Tropic.Pack.spot (Nat.pow 69 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 69 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 16)) (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 15))))) (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 18)) (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12))))) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 19)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 3)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 4))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 11)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 69 19)))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q93) 0 (@Tropic.checked _ _ _ 69 rfl rfl) (Mist.Rule.bridge_s q7 q10 false q45 q96) :)
                                  exact Classical.byContradiction q98))) i

end OAI.NumberTheory.ShaFiniteness.Jets.Disk
