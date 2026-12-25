-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Saturation
public import OAI.NumberTheory.RankCircuits.Trop
public import OAI.NumberTheory.RankCircuits.NSA.Real

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth

/-!
# Scales

Growth classes, linearly ordered; least scale is for bounded/infinitesimal comparisons.
-/

def scaleSetoid : Setoid ℝˢ where
  r x y := (x ≼ₐ[y] 1) ∧ (y ≼ₐ[x] 1)
  iseqv := by
    constructor
    · intro x; (set_option backward.isDefEq.respectTransparency false in
                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                let q5 := Tropic.Step.one q4
                have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => x) fun h => Tropic.Step.cost q4 x) }) 0 q5 7 rfl rfl
                have q11 := Tropic.Mag.ofUnit _ _ x _ (Tropic.Mag.ofOne _ _ _ q10)
                have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => x) fun h => Tropic.Step.cost q4 x) }) 2 (Tropic.Step.cost q4 x) 7 rfl rfl
                have q13 := Tropic.Mag.marked _ _ _ _ _ q12 (Tropic.Mag.rootMark q4 x)
                have q16 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => x) fun h => Tropic.Step.cost q4 x) }) 1 x 7 rfl rfl
                have q17 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => x) fun h => Tropic.Step.cost q4 x) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                have q19 := fun (q1 : ¬(Grow x x 1 ∧ Grow x x 1)) => have q6 := (fun (q2 : Tropic.Cmp q4 x x q5) => q1 (@And.intro (Grow x x 1) (Grow x x 1) q2 q2) :); have q14 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _
                  (@Tropic.spot_intro q4 _ 1 x 7 rfl rfl) _ _ q12 (Tropic.Step.cost_lb q4 x) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q4 x) :); have q15 := (Tropic.Mag.plus _ _ _ _ q11 _ (Tropic.Mag.plus _ _ _ _ q13 _ q14) :);
                  have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q16 q6 q9 _ q15 q17 :); (Tropic.Mag.finish _ _ q18 :)
                exact Classical.byContradiction q19)
    · exact fun h => h.symm
    · intro x y z h j; (set_option backward.isDefEq.respectTransparency false in
                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                        let q5 := Tropic.Step.one q4
                        have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                        let q10 := Tropic.Step.cost q4 y
                        let q11 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q5) (Tropic.fork q4 2 (fun h => y) (Tropic.fork q4 3 (fun h => z) fun h => x)) }
                        have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl)
                        have q13 := Tropic.Mag.ofUnit _ _ z _ (Tropic.Mag.negUnit _ _ _ q12)
                        let q15 := Tropic.Step.two q4
                        have q18 := fun (q16 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q16)
                        have q31 := fun (q6 : ¬Tropic.Cmp q4 z x q5) => have q23 := (fun (q14 : Tropic.Cmp q4 q15 q10 q5) => have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q10 7 rfl rfl) _ _
                          (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) q14 q18 (Tropic.Mag.twoMark q4 z) :); have q20 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q10 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q13 _ q19)
                          (@Tropic.checked q4 q11 _ 7 rfl rfl) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 4 x 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) (And.left h)
                          (Tropic.Step.cmp_z _ _ _ _ q6) q20 :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 x 7 rfl rfl) q6 q9 _ q21
                          (@Tropic.checked q4 q11 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :) :); have q24 := (Tropic.Mag.weak q4 q11 z q15 q10 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q4 q11 0 q10 7 rfl rfl) y
                          (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q4 q11 2 y 7 rfl rfl) (Tropic.Step.cost_ub _ _ q23) q18 (Tropic.Mag.twoMark q4 z) :); have q25 := (Tropic.Step.cmp_link _ q15 _ _
                          (Tropic.Step.cost_ub _ _ q23) q18 :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 y 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) (And.left j) q25 (Tropic.Mag.rootMark q4 z) :);
                          have q27 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q24 _ q26) :); have q28 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) _ q27 (@Tropic.checked q4 q11 _ 7 rfl rfl) :);
                          have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 4 x 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) (And.left h) (Tropic.Step.cmp_z _ _ _ _ q6) q28 :);
                          have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q5 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 x 7 rfl rfl) q6 q9 _ q29 (@Tropic.checked q4 q11 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :)
                        have q34 := Tropic.Mag.ofUnit _ _ x _ (Tropic.Mag.negUnit _ _ _ q12)
                        have q46 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                        have q48 := fun (q1 : ¬(Grow z x 1 ∧ Grow x z 1)) => have q33 := (fun (q2 : Tropic.Cmp q4 x z q5) => have q32 := (@And.intro (Grow z x 1) (Grow x z 1) (Classical.byContradiction q31) q2 :); (q1 q32 :) :);
                          have q39 := (fun (q35 : Tropic.Cmp q4 q15 q10 q5) => have q36 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q10 7 rfl rfl) _ (@Tropic.Mag.plus q4 q11 x _ q34 _ (@Tropic.Mag.weak q4 q11 x q15 q10 _
                          (Tropic.spot_intro q4 q11 0 q10 7 rfl rfl) q5 _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) q35 q18 (@Tropic.Mag.twoMark q4 x))) (@Tropic.checked q4 q11 _ 7 rfl rfl) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _
                          (Tropic.spot_intro q4 q11 3 z 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) (And.right j) (Tropic.Step.cmp_z _ _ _ _ q33) q36 :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
                          (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 z 7 rfl rfl) q33 q9 _ q37 (@Tropic.checked q4 q11 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :);
                          have q40 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q4 q11 0 q10 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 y 7 rfl rfl) (Tropic.Step.cost_ub _ _ q39) q18 (Tropic.Mag.twoMark q4 x) :);
                          have q41 := (Tropic.Step.cmp_link _ q15 _ _ (Tropic.Step.cost_ub _ _ q39) q18 :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 y 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl)
                          (And.right h) q41 (Tropic.Mag.rootMark q4 x) :); have q43 := (Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q40 _ q42) :); have q44 := (Tropic.Mag.forceMark _ _ _ _ _
                          (Tropic.spot_intro q4 q11 0 q10 7 rfl rfl) _ q43 (@Tropic.checked q4 q11 _ 7 rfl rfl) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 3 z 7 rfl rfl) _ _
                          (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) (And.right j) (Tropic.Step.cmp_z _ _ _ _ q33) q44 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) _ _
                          (Tropic.spot_intro q4 q11 3 z 7 rfl rfl) q33 q9 _ q45 q46 :); (Tropic.Mag.finish _ _ q47 :)
                        exact Classical.byContradiction q48)


def horizonH : ℝˢ := horizonN

theorem horizon_inf :
    0 < horizonH ∧ 1 ≺ horizonH := by
  unfold horizonH
  have h := horizonN_gt 0
  have p : (0 : ℝˢ) < horizonN := by (suffices q0 : ∀ (capture : ℕ), (0 < capture) → @LT.lt ℝ _ 0 (Nat.cast capture) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q19 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 0) _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                           have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2 q4 q3 :);
                                           have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q16 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) =>
                                           have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 0) :); have q10 := (Transfer.Prog.models_push _
                                           (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@hnatCast._proof_1 ℝ Real.instNatCast horizonN) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast horizonN) _ (fun i => Nat.cast (q2 (q7.run i))) q9 q11 :);
                                           have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0 _ (q8 q14)) :);
                                           (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ h _ q6 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                         exact Transfer.doneClose _ _ q19); clear h; intro capture h); exact_mod_cast h
  refine ⟨p,?_⟩
  rintro ⟨n,h⟩
  norm_num [abs_of_pos p] at h
  have b := horizonN_gt (2^n)
  (suffices q0 : ∀ (capture : ℕ), Nat.cast capture ≤ HPow.hPow (α := ℝ) (Nat.cast (nat_lit 2)) n → OfNat.ofNat (nat_lit 2) ^ n < capture → False from (by
      set_option backward.isDefEq.respectTransparency false in
      have q7 := @instNPowHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow n 2
      have q25 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q23 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast horizonN) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast horizonN) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (2 ^ n) _ (fun i => Nat.cast 2 ^ n) q6 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q8) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :);
        have q22 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q11.run i)) ≤ HPow.hPow (α := ℝ) (Nat.cast (nat_lit 2)) n) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (2 ^ n)) _
        (fun i => 2 ^ n) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℕ (2 ^ n)) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q2 (q11.run i)) q13 (Rep.reidx q3 q11) :);
        have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q14 :); have q21 := (fun (q16 : Reidx q11.stage) (q17 : ∀ (i : ShelfModel.Sample), 2 ^ n < q2 (q11.run (q16.run i))) => have q19 := (fun
        (q18 : ShelfModel.Sample) => q0 _ (q12 (q16.run q18)) (q17 q18) :); have q20 := (Transfer.finish _ _ (@Transfer.tr_const q16.stage False) q19 :); (Transfer.doneBase q16.stage _ q20 :) :);
        (Transfer.dischargeProof _ _ _ b _ q15 q21 :) :); (Transfer.dischargeProof _ _ _ h _ q10 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
      exact Transfer.doneClose _ _ q25); clear h b; intro capture h b)
  exact not_le_of_gt b (by exact_mod_cast h)

def BelowHorizon (x : ℝˢ) := 1 ≺ₐ[x] horizonH

/-- A polynomial scale, represented by a number ≥ 2 up to powers.
For sparse legality, scales run in the open interval below the horizon. -/
@[ext] structure Scale where
  cls : Quotient scaleSetoid
  bound : BelowHorizon cls.out

namespace Scale

def of (x : ℝˢ) (h : BelowHorizon x) : Scale :=
  ⟨Quotient.mk _ x, by
    let y := (Quotient.mk scaleSetoid x).out
    have r : (y ≼ₐ[x] 1) ∧ (x ≼ₐ[y] 1) :=
      @Quotient.exact _ scaleSetoid _ _ (Quotient.out_eq _)
    change BelowHorizon y; (set_option backward.isDefEq.respectTransparency false in
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := Tropic.Step.one q4
                            have q8 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) horizonH
                            have q10 := fun (q7 : Tropic.Good q4 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q4 true true horizonH) q8 (And.left horizon_inf) (Tropic.Step.of_zero q4 horizonH true q7)
                            let q12 := Tropic.Step.cost q4 y
                            have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q5) (Tropic.fork q4 2 (fun h => y) fun h => horizonH) }) 1 q5 7 rfl rfl
                            have q14 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q13)
                            let q16 := Tropic.Step.two q4
                            have q19 := fun (q17 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q17)
                            have q21 := Tropic.Mag.ofUnit q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q5) (Tropic.fork q4 2 (fun h => y) fun h => horizonH) }) x (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 7 1))) q14
                            have q26 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q5) (Tropic.fork q4 2 (fun h => y) fun h => horizonH) }) 0 q12 7 rfl rfl
                            have q27 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q5) (Tropic.fork q4 2 (fun h => y) fun h => horizonH) }) 2 y 7 rfl rfl
                            have q31 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q5) (Tropic.fork q4 2 (fun h => y) fun h => horizonH) }) 3 horizonH 7 rfl rfl
                            have q33 := @Iff.mp _ (¬Tropic.Cmp q4 x horizonH q5) (Iff.refl (¬Grow x horizonH 1)) h
                            have q34 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q5) (Tropic.fork q4 2 (fun h => y) fun h => horizonH) }) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                            have q36 := fun (q1 : ¬BelowHorizon y) => have q6 := (fun (q2 : ¬Tropic.Cmp q4 y horizonH q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q11 := (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q6) q10 :); have q25 := (fun (q15 : Tropic.Cmp q4 q16 q12 q5) => have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q12 7 rfl rfl) _ _ q13 q15 q19
                              (Tropic.Mag.twoMark q4 x) :); have q22 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q12 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q21 _ q20) (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                              have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _ q13 (Classical.byContradiction q6) q10 q22 :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _
                              (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q11 _ q23 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :) :); have q28 := (Tropic.Mag.weak _ _ _ q16 _ _ q26 _ _ q27
                              (Tropic.Step.cost_ub _ _ q25) q19 (Tropic.Mag.twoMark q4 x) :); have q29 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q4 _ x x y _ q27 q5 _ q13 (@And.left _ _ r) (@Tropic.Step.cmp_link q4 q16 q12 y
                              (Tropic.Step.cost_ub _ _ q25) q19) (@Tropic.Mag.rootMark q4 x)) :); have q30 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q21 _ q29)
                              (@Tropic.checked q4 _ _ 7 rfl rfl) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q13 (Classical.byContradiction q6) q10 q30 :);
                              have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q31 q33 q11 _ q32 q34 :); (Tropic.Mag.finish _ _ q35 :)
                            exact Classical.byContradiction q36)⟩

theorem of_eq_of {x y h k} :
    of x h = of y k ↔ (x ≼ₐ[y] 1) ∧ (y ≼ₐ[x] 1) :=
  Scale.ext_iff.trans Quotient.eq

instance : Bot Scale := ⟨of (h := by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q3 := fun (q1 : ¬BelowHorizon 2) => q1 (And.right horizon_inf)
                            exact Classical.byContradiction q3)) 2⟩

def v (G : Scale) : ℝˢ := by
  classical
  exact if G = ⊥ then 2 else max 2 |G.cls.out|

@[simp] theorem v_bot : v ⊥ = 2 := by simp [v]

variable {G H : Scale}

theorem two_le (G : Scale) : 2 ≤ G.v := by
  unfold v
  split
  · exact le_rfl
  · exact le_max_left ..


theorem below (G : Scale) : BelowHorizon G.v := by
  unfold v
  split
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q4 := fun (q1 : ¬BelowHorizon 2) => q1 (@Iff.mpr _ _ (@Iff.refl _) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ horizon_inf)))
     exact Classical.byContradiction q4)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := Quotient.out G.cls
     let q4 := |q3|
     let q5 := max 2 q4
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     let q12 := Tropic.Step.zero q8
     have q14 := fun (q11 : Tropic.Good q8 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q8 true true horizonH) (Tropic.Op.ltNot q8 q12 horizonH) (And.left horizon_inf) (Tropic.Step.of_zero q8 horizonH true q11)
     let q17 := Tropic.Step.two q8
     let q18 := Tropic.Step.cost q8 q5
     let q19 := Tropic.Op.sub q8 q5 2
     let q20 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => 2) (Tropic.fork q8 1 (fun h => q9) fun h => Tropic.Op.sub q8 q4 q3)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q3)
                                        fun h => q4) (Tropic.fork q8 5 (fun h => q19) fun h => q5))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Tropic.Op.sub q8 q5 q4) (Tropic.fork q8 8 (fun h => Tropic.Op.neg q8 q3) fun h => q12))
       (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Tropic.Op.sub q8 q4 (Tropic.Op.neg q8 q3)) fun h => q18) (Tropic.fork q8 12 (fun h => horizonH) fun h => Tropic.Step.cost q8 q3))) }
     have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl)
     have q22 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q21)
     have q25 := fun (q23 : Tropic.Good q8 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q23)
     have q29 := @Iff.mp _ (¬Tropic.Cmp q8 q3 horizonH q9) (@Iff.refl _) (bound G)
     have q30 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 12))))) 23 rfl rfl
     have q34 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 13 _ 23 rfl rfl) (Tropic.Mag.rootMark q8 q3)
     have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q19 _ (Tropic.spot_intro q8 q20 5 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 0 _ 23 rfl rfl) q5 _ (Tropic.spot_intro q8 q20 6 q5 23 rfl rfl)
       (@Tropic.Op.subRow q8 q5 _))) _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 7 _ 23 rfl rfl) q4 _ (@Tropic.spot_intro q8 q20 4 q4 23 rfl rfl) q5 _ (Tropic.spot_intro q8 q20 6 q5 23 rfl rfl) (@Tropic.Op.subRow q8 q5 q4))
     have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q20 _ (@Tropic.Lin.rscale q8 q20 _ _ (@Tropic.spot_intro q8 q20 0 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) 1 2 (@Tropic.Op.castRow q8 2)) _
       (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 2 _ 23 rfl rfl) q3 _ (Tropic.spot_intro q8 q20 3 q3 23 rfl rfl) q4 _ (@Tropic.spot_intro q8 q20 4 q4 23 rfl rfl) (@Tropic.Op.subRow q8 q4 q3))) _ q36
     have q40 := fun (q38 : ¬Tropic.Good q8 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q38)
     have q41 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) (Classical.byContradiction q40)
     have q42 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q41 2
     have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q37) _ q42
     have q47 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q20 0 2 23 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) _ _ (Tropic.Op.castRow q8 2)
     have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 8 _ 23 rfl rfl) q3 _ (Tropic.spot_intro q8 q20 3 q3 23 rfl rfl) q12 _
       (@Tropic.spot_intro q8 q20 9 q12 23 rfl rfl) (@Tropic.Op.negRow q8 q3)))
     have q49 := Tropic.Lin.rzPlus _ _ _ q48 _ (@Tropic.Lin.rzPlus q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 8 _ 23 rfl rfl) q4 _
       (@Tropic.spot_intro q8 q20 4 q4 23 rfl rfl) (@Tropic.Op.subRow q8 q4 _)) _ q36)
     have q50 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q12)
     have q51 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q8 q20 9 q12 23 rfl rfl) q50
     have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q51 _ q42
     have q53 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q49) _ q52
     have q56 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q8 q20 _ (@Tropic.Lin.rzNeg q8 q20 _ q47) _ (@Tropic.Lin.radd q8 q20 q19 _ (Tropic.spot_intro q8 q20 5 q19 23 rfl rfl) _ _ (Tropic.spot_intro q8 q20 0 2 23 rfl rfl) q5 _
       (Tropic.spot_intro q8 q20 6 q5 23 rfl rfl) (@Tropic.Op.subRow q8 q5 _)))
     have q58 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q21)
     have q70 := Tropic.Lin.rzPlus _ _ _ q47 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q19 _ (Tropic.spot_intro q8 q20 5 q19 23 rfl rfl) _ _ (Tropic.spot_intro q8 q20 0 2 23 rfl rfl) q5 _
       (Tropic.spot_intro q8 q20 6 q5 23 rfl rfl) (@Tropic.Op.subRow q8 q5 _)))
     have q72 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q8 q20 5 q19 23 rfl rfl) (Tropic.Op.maxX q8 2 q4)
     have q76 := fun (q69 : ¬Tropic.Promo q8 true q9 q5) => have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q5 23 rfl rfl) q69 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 6))) q71 (Tropic.Pack.spot (Nat.pow 23 5)) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q70) _ q73 :);
       (Tropic.Lin.finish q8 q20 true q9 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 5)))) q74 1 (@Tropic.checked q8 q20 _ 23 rfl rfl) (Tropic.Step.pos_one q8) :)
     have q77 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q76)
     have q92 := Tropic.spot_intro q8 q20 7 (Tropic.Op.sub q8 q5 q4) 23 rfl rfl
     have q117 := fun (q1 : ¬BelowHorizon q5) => have q10 := (fun (q6 : ¬Tropic.Cmp q8 q5 horizonH q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q6) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q10) q14 :);
       have q32 := (fun (q16 : Tropic.Cmp q8 q17 q18 q9) => have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 11 q18 23 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) q16 q25 (Tropic.Mag.twoMark q8 q3) :);
       have q27 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 11 q18 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q22 _ q26) (@Tropic.checked q8 q20 _ 23 rfl rfl) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q20 12 horizonH 23 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) (Classical.byContradiction q10) q14 q27 :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) _ _
       (Tropic.spot_intro q8 q20 12 horizonH 23 rfl rfl) q29 q15 _ q28 q30 :); (Tropic.Mag.finish _ _ q31 :) :); have q33 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q8 q20 11 q18 23 rfl rfl) _ _
       (Tropic.spot_intro q8 q20 6 q5 23 rfl rfl) (Tropic.Step.cost_ub _ _ q32) q25 (Tropic.Mag.twoMark q8 q3) :); have q64 := (fun (q57 : Tropic.Cmp q8 q17 q5 q9) => have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.plus q8 q20 q17 _
       (@Tropic.Mag.weak q8 q20 q17 q17 q18 _ (Tropic.spot_intro q8 q20 11 q18 23 rfl rfl) q5 _ (Tropic.spot_intro q8 q20 6 q5 23 rfl rfl) (Tropic.Step.cost_ub _ _ q32) q25 (@Tropic.Mag.rootMark q8 q17)) _
       (@Tropic.Mag.weak q8 q20 q17 q17 q5 _ (Tropic.spot_intro q8 q20 6 q5 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) q57 (@Tropic.Step.cmp_link q8 q17 q18 q5 (Tropic.Step.cost_ub _ _ q32) q25)
       (@Tropic.Mag.rootMark q8 q17))) :); have q60 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q20 11 q18 23 rfl rfl) _ q59 (@Tropic.checked q8 q20 _ 23 rfl rfl) :); have q61 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q8 q20 11 q18 23 rfl rfl) q60 :); have q62 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q21) _ q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) _ _
       (Tropic.spot_intro q8 q20 11 q18 23 rfl rfl) q32 q15 _ q62 (@Tropic.checked q8 q20 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) q64 :); have q66 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q65 2 :); have q79 := (fun (q55 : ¬Tropic.Cmp q8 q17 q5 q19) =>
       have q67 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q20 5 q19 23 rfl rfl) q55 :); have q68 := (Tropic.Lin.plus _ _ _ _ _ q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q67 :);
       (Tropic.Lin.finish q8 q20 true q5 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q8 q20 6 q5 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 23 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q68) 0
       (@Tropic.checked q8 q20 _ 23 rfl rfl) q77 :) :); have q80 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.cost_ub _ _ q32) q25 :); have q81 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q80 :); have q89 := (fun
       (q54 : Tropic.Promo q8 false q19 q3) => have q82 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q54) q81 :); have q83 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q8 q20 3 q3 23 rfl rfl) _ _
       (@Tropic.spot_intro q8 q20 13 _ 23 rfl rfl) (Tropic.Step.cost_lb q8 q3) q82 (Tropic.Mag.twoMark q8 q3) :); have q84 := (Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.plus q8 q20 q3 _ (@Tropic.Mag.weak q8 q20 q3 q17 q5 _
       (Tropic.spot_intro q8 q20 6 q5 23 rfl rfl) q19 _ (Tropic.spot_intro q8 q20 5 q19 23 rfl rfl) (Classical.byContradiction q79) q80 (Tropic.Mag.twoMark q8 q3)) _ (@Tropic.Mag.weak q8 q20 q3 q17 q19 _
       (Tropic.spot_intro q8 q20 5 q19 23 rfl rfl) q3 _ (Tropic.spot_intro q8 q20 3 q3 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q81 (Tropic.Mag.twoMark q8 q3))) :); have q85 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q33 _ q34) _ q84 :); have q86 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q20 11 q18 23 rfl rfl) _ q85 (@Tropic.checked q8 q20 _ 23 rfl rfl) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q20 12 horizonH 23 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) (Classical.byContradiction q10) q14 q86 :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) _ _
       (Tropic.spot_intro q8 q20 12 horizonH 23 rfl rfl) q29 q15 _ q87 q30 :); (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q20 3 q3 23 rfl rfl) q89 :);
       have q93 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q8 2 q4 q81) :); have q99 := (fun (q96 : Tropic.Good q8 true true q19) => have q97 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q8 2 q4) q96 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q80 q97 :) :); have q101 := (fun (q46 : ¬Tropic.Cmp q8 q17 q19 (Tropic.Op.sub q8 q4 (Tropic.Op.neg q8 q3))) => have q91 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (@Tropic.spot_intro q8 q20 10 _ 23 rfl rfl) q46 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
       (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q92 q93) :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q90 _ q94 :); (Tropic.Lin.finish q8 q20 true q19 true (Tropic.Pack.spot (Nat.pow 23 5))
       (Tropic.spot_intro q8 q20 5 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
       (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q95) 0
       (@Tropic.checked q8 q20 _ 23 rfl rfl) q99 :) :); have q103 := (fun (q45 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q4 q3)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q81 (@Tropic.Op.maxComp q8 q3 _ q45) :);
       have q104 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q103) :); have q105 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q8 q20 2 _ 23 rfl rfl) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q92 q93) :); have q109 := (fun (q35 : ¬Tropic.Promo q8 true q19 q3) =>
       have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q20 3 q3 23 rfl rfl) q35 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q44 _ q106 :);
       (Tropic.Lin.finish q8 q20 true q19 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q8 q20 5 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 23 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 23 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))
       (Tropic.Lin.plus _ _ _ _ _ q43 _ q107) 0 (@Tropic.checked q8 q20 _ 23 rfl rfl) q99 :) :); have q110 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q109) :); have q111 := (Tropic.Mag.weak _ _ _ q17 _ _
       (Tropic.spot_intro q8 q20 3 q3 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 13 _ 23 rfl rfl) (Tropic.Step.cost_lb q8 q3) (Tropic.Step.cmp_link _ q17 _ _ q110 q81) (Tropic.Mag.twoMark q8 q3) :);
       have q112 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.plus q8 q20 q3 _ (@Tropic.Mag.weak q8 q20 q3 q17 q5 _ (Tropic.spot_intro q8 q20 6 q5 23 rfl rfl) q19 _ (Tropic.spot_intro q8 q20 5 q19 23 rfl rfl)
       (Classical.byContradiction q79) q80 (Tropic.Mag.twoMark q8 q3)) _ (@Tropic.Mag.weak q8 q20 q3 q17 q19 _ (Tropic.spot_intro q8 q20 5 q19 23 rfl rfl) q3 _ (Tropic.spot_intro q8 q20 3 q3 23 rfl rfl) q110 q81
       (Tropic.Mag.twoMark q8 q3))) :); have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) _ q112 :); have q114 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 11 _ 23 rfl rfl) _ q113
       (@Tropic.checked q8 q20 _ 23 rfl rfl) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 12 horizonH 23 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) (Classical.byContradiction q10) q14 q114 :);
       have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 1 q9 23 rfl rfl) _ _ (Tropic.spot_intro q8 q20 12 horizonH 23 rfl rfl) q29 q15 _ q115 q30 :); (Tropic.Mag.finish _ _ q116 :)
     exact Classical.byContradiction q117)

set_option maxHeartbeats 4000000 in
@[simp] theorem of_v (G : Scale) : of G.v G.below = G := by
  apply Scale.ext
  change Quotient.mk _ G.v = G.cls
  unfold v
  split
  · rename_i h
    rw [h]; rfl
  · exact (show _ = Quotient.mk _ G.cls.out by
      apply Quotient.sound
      change (_ ≼ₐ[_] 1) ∧ (_ ≼ₐ[_] 1)
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := Quotient.out G.cls
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q4 := |q2|
       let q5 := max 2 q4
       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
       let q8 := Tropic.Step.one q7
       let q9 := Tropic.Op.sub q7 q5 2
       let q10 := Tropic.Op.sub q7 q4 q2
       let q11 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Op.neg q7 q2) (Tropic.fork q7 1 (fun h => q2) fun h => Tropic.Step.zero q7)) (Tropic.fork q7 3 (fun h =>
                                          Tropic.Op.sub q7 q4 (Tropic.Op.neg q7 q2)) (Tropic.fork q7 4 (fun h => q4) fun h => Tropic.Op.sub q7 q5 q4))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q5) (Tropic.fork q7 7 (fun h => q8)
         fun h => Tropic.Step.cost q7 q5)) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => 2) fun h => q9) (Tropic.fork q7 11 (fun h => q10) fun h => Tropic.Step.cost q7 q2))) }
       have q12 := Tropic.spot_intro q7 q11 3 (Tropic.Op.sub q7 q4 (Tropic.Op.neg q7 q2)) 23 rfl rfl
       have q13 := Tropic.spot_intro q7 q11 0 (Tropic.Op.neg q7 q2) 23 rfl rfl
       have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ (Tropic.spot_intro q7 q11 4 q4 23 rfl rfl) (Tropic.Op.subRow q7 q4 (Tropic.Op.neg q7 q2))
       have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 5 _ 23 rfl rfl) q4 _ (Tropic.spot_intro q7 q11 4 q4 23 rfl rfl) q5 _ (@Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) (@Tropic.Op.subRow q7 q5 q4))
       have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
       have q17 := Tropic.spot_intro q7 q11 2 (Tropic.Step.zero q7) 23 rfl rfl
       have q18 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) _ _ q17 (Tropic.Op.negRow q7 q2)
       have q19 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q16)
       have q20 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
       have q21 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q17 (Tropic.Step.of_zero _ _ false q20)
       have q22 := Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.spot (Nat.pow 23 2)) q21
       let q24 := Tropic.Step.two q7
       have q29 := fun (q27 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q27)
       have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 10 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q11 9 2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) (Tropic.Op.subRow q7 q5 2)
       have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.rscale q7 q11 _ _ (@Tropic.spot_intro q7 q11 9 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2))) _ q31
       have q37 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q11 _ (@Tropic.Lin.rscale q7 q11 _ _ (Tropic.spot_intro q7 q11 9 2 23 rfl rfl) q8 _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
         (@Tropic.Lin.rzNeg q7 q11 _ q31))
       have q39 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q7 q11 10 q9 23 rfl rfl) (Tropic.Op.maxX q7 2 q4)
       have q42 := fun (q36 : ¬Tropic.Promo q7 true q8 q5) => have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 23 6))) q38 (Tropic.Pack.spot (Nat.pow 23 10)) q39 :); (Tropic.Lin.finish q7 q11 true q8 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 10))))
                                                                            (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 1 (@Tropic.checked q7 q11 _ 23 rfl rfl) (Tropic.Step.pos_one q7) :)
       have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
       have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q11 _ (@Tropic.Lin.rscale q7 q11 _ _ (Tropic.spot_intro q7 q11 9 2 23 rfl rfl) q8 _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
         (@Tropic.Lin.radd q7 q11 q10 _ (@Tropic.spot_intro q7 q11 11 q10 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) q4 _ (Tropic.spot_intro q7 q11 4 q4 23 rfl rfl) (@Tropic.Op.subRow q7 q4 q2))) _
         (@Tropic.Lin.rzPlus q7 q11 _ (@Tropic.Lin.rzNeg q7 q11 _ q31) _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 5 _ 23 rfl rfl) q4 _ (Tropic.spot_intro q7 q11 4 q4 23 rfl rfl) q5 _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl)
         (@Tropic.Op.subRow q7 q5 q4)))
       have q50 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl)
       have q51 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q11 12 _ 23 rfl rfl) (Tropic.Mag.rootMark q7 q2)
       have q52 := Tropic.Mag.ofUnit _ _ q2 _ q50
       have q62 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q42)
       have q69 := fun (q67 : ¬Tropic.Good q7 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q67)
       have q70 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) (Classical.byContradiction q69)
       have q71 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q70 2
       have q72 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q11 _ q9 _ q46) _ q71
       have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q10 _ (Tropic.spot_intro q7 q11 11 q10 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) q4 _
         (Tropic.spot_intro q7 q11 4 q4 23 rfl rfl) (@Tropic.Op.subRow q7 q4 q2))) _ q14
       have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ q18) _ q75
       have q77 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q17 (Tropic.Step.of_zero _ _ true q20)
       have q78 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q76) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q77
       have q79 := Tropic.Lin.ofGood _ _ true q2 false _ _ (Tropic.spot_intro q7 q11 11 q10 23 rfl rfl) (@Tropic.Op.maxX q7 q2 _)
       have q86 := Tropic.spot_intro q7 q11 5 (Tropic.Op.sub q7 q5 q4) 23 rfl rfl
       have q104 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q11 8 _ 23 rfl rfl) (Tropic.Mag.rootMark q7 q5)
       have q105 := Tropic.Mag.ofUnit _ _ q5 _ q50
       have q107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q10 _ (Tropic.spot_intro q7 q11 11 q10 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) q4 _
         (Tropic.spot_intro q7 q11 4 q4 23 rfl rfl) (@Tropic.Op.subRow q7 q4 q2))) _ q15
       have q108 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q107) (Tropic.Pack.spot (Nat.pow 23 11)) q79
       have q110 := Tropic.Lin.ofGood _ _ true q2 false _ _ q86 (Tropic.Op.maxY q7 2 q4)
       have q127 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzPlus q7 q11 _ (@Tropic.Lin.rzNeg q7 q11 _ q31) _ (@Tropic.Lin.radd q7 q11 _ _ q86 q4 _ (Tropic.spot_intro q7 q11 4 q4 23 rfl rfl) q5 _
         (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) (@Tropic.Op.subRow q7 q5 q4)))
       have q128 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q11 _ (@Tropic.Lin.rscale q7 q11 _ _ (Tropic.spot_intro q7 q11 9 2 23 rfl rfl) q8 _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
         (@Tropic.Lin.rzNeg q7 q11 _ q18)) _ q127
       have q129 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q17 (Tropic.Step.of_zero _ _ true q20)
       have q130 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q129 _ q71
       have q131 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q128) _ q130
       have q138 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q17 (Tropic.Step.of_zero _ _ true q20)
       have q139 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q11 _ q10 _ q76) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q138
       have q182 := Tropic.Lin.ofGood _ _ true q2 false _ _ q12 (@Tropic.Op.maxY q7 q2 _)
       have q226 := Tropic.checked q7 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.spot (Nat.pow 23 2)))
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
         (Nat.pow 23 1)) 1))) 23 rfl rfl
       have q228 := fun (q1 : ¬(Grow q2 q5 1 ∧ Grow q5 q2 1)) => have q119 := (fun (q47 : Tropic.Promo q7 true q8 q2) => have q83 := (fun (q74 : ¬Tropic.Good q7 false false q10) => have q80 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q4
         (Tropic.Op.neg q7 q2)) true (@Tropic.Op.maxComp q7 q2 _ q74) :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))
         (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q12 q80) :); (Tropic.Lin.finish q7 q11 true q2 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
         (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 23 3))))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q81) 1 (@Tropic.checked q7 q11 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q47) :) :); have q84 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q83) :);
         have q85 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q11 11 q10 23 rfl rfl) q84 :); have q101 := (fun (q49 : ¬Tropic.Cmp q7 q2 q5 q8) => have q56 := (fun (q54 : Tropic.Cmp q7 q24 q5 q8) => Tropic.Mag.finish _ _
         (@Tropic.Mag.forceOut q7 q11 q2 q2 q8 _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) q5 _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) q49 q29 _ (@Tropic.Mag.weak q7 q11 q2 q24 q5 _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) q8 _
         (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) q54 (Tropic.Step.cmp_link _ q24 _ _ q43 q29) (@Tropic.Mag.twoMark q7 q2)) (@Tropic.checked q7 q11 _ 23 rfl rfl)) :); have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _
         (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) q56 :); have q58 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q57 2 :); have q64 := (fun (q53 : ¬Tropic.Cmp q7 q24 q5 q9) =>
         have q59 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q11 10 q9 23 rfl rfl) q53 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q59 :);
         have q61 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q32) _ q60 :); (Tropic.Lin.finish q7 q11 true q5 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) 2)
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) q61 0 (@Tropic.checked q7 q11 _ 23 rfl rfl) q62 :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) _ _
         (Tropic.spot_intro q7 q11 10 q9 23 rfl rfl) (Classical.byContradiction q64) (Tropic.Step.cmp_link _ q24 _ _ q43 q29) (Tropic.Mag.twoMark q7 q2) :); have q87 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64)
         (Tropic.Step.cmp_link _ q24 _ _ q43 q29) :); have q88 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q7 2 q4 q87) :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q85
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q86 q88) :); have q94 := (fun (q91 : Tropic.Good q7 true true q9) => have q92 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q7 2 q4) q91 :);
         (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) (Tropic.Step.cmp_link _ q24 _ _ q43 q29) q92 :) :); have q96 := (fun (q66 : ¬Tropic.Cmp q7 q24 q9 q2) => have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _
         (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) q66 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q73 _ q89 :); (Tropic.Lin.finish q7 q11 true q9 true (Tropic.Pack.spot (Nat.pow 23 10))
         (Tropic.spot_intro q7 q11 10 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
         (Tropic.Pack.spot (Nat.pow 23 7)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q90) 0
         (@Tropic.checked q7 q11 _ 23 rfl rfl) q94 :) :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 10 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) (Classical.byContradiction q96) q87
         (Tropic.Mag.twoMark q7 q2) :); have q98 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q11 q2 q24 q2 _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 12 _ 23 rfl rfl) (@Tropic.Step.cost_lb q7 q2)
         (@Tropic.Step.cmp_link q7 q24 q8 q2 (@Tropic.Step.promo_cmp q7 q8 q2 _ q47) q29) (@Tropic.Mag.twoMark q7 q2)) _ (Tropic.Mag.plus _ _ _ _ q65 _ q97) :); have q99 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.plus _ _ _ _ q52 _ q51) _ q98 :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) q49 q29 _ q99
         (@Tropic.checked q7 q11 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q100 :) :); have q103 := (fun (q48 : Tropic.Cmp q7 q5 q2 q8) => have q102 := (@And.intro (Grow q2 q5 1) (Grow q5 q2 1) (Classical.byContradiction q101) q48 :);
         (q1 q102 :) :); have q113 := (fun (q106 : ¬Tropic.Cmp q7 q24 q2 q5) => have q109 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) q106 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 23 6))) q109 (Tropic.Pack.spot (Nat.pow 23 5)) q110 :); (Tropic.Lin.finish q7 q11 true q2 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.spot (Nat.pow 23 11)))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q111) 0 (@Tropic.checked q7 q11 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q47) :) :);
         have q114 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) q29 :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl)
         (Classical.byContradiction q113) q114 (Tropic.Mag.twoMark q7 q5) :); have q116 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q11 q5 q24 q5 _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) _ _
         (@Tropic.spot_intro q7 q11 8 _ 23 rfl rfl) (@Tropic.Step.cost_lb q7 q5) (Tropic.Step.cmp_link _ q24 _ _ q43 q29) (@Tropic.Mag.twoMark q7 q5)) _ q115 :); have q117 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.plus _ _ _ _ q105 _ q104) _ q116 :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) q103 q29 _ q117
         (@Tropic.checked q7 q11 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :) :); have q120 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ _
         (Tropic.Lin.ofZero _ _ true q8 _ q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q120 :); have q192 := (fun (q123 : ¬Tropic.Good q7 false false q10) => have q136 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q4
         (Tropic.Op.neg q7 q2)) true (@Tropic.Op.maxComp q7 q2 _ q123) :); have q142 := (fun (q140 : Tropic.Good q7 true true q10) => have q141 := (Tropic.Step.sign_zero _ q10 (@Tropic.Op.maxX q7 q2 _) q140 :); (q123 q141 :) :);
         have q144 := (fun (q133 : ¬Tropic.Cmp q7 q24 q10 q2) => have q134 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) q133 :); have q135 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
         (Nat.pow 23 1)) q134 2 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q12 q136) :); (Tropic.Lin.finish q7 q11 true q10 true (Tropic.Pack.spot
         (Nat.pow 23 11)) (Tropic.spot_intro q7 q11 11 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
         (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Lin.plus _ _ _ _ _ q139 _ q137) 0
         (@Tropic.checked q7 q11 _ 23 rfl rfl) q142 :) :); have q145 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) q123 :); have q146 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) _ _
         (@Tropic.spot_intro q7 q11 12 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q2) q145 (Tropic.Mag.twoMark q7 q2) :); have q174 := (fun (q126 : ¬Tropic.Cmp q7 q2 q5 q8) => have q150 := (fun (q148 : Tropic.Cmp q7 q24 q5 q8) =>
         Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q11 q2 q2 q8 _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) q5 _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) q126 q29 _ (@Tropic.Mag.weak q7 q11 q2 q24 q5 _
         (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) q8 _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) q148 (Tropic.Step.cmp_link _ q24 _ _ q43 q29) (Tropic.Mag.twoMark q7 q2)) (@Tropic.checked q7 q11 _ 23 rfl rfl)) :);
         have q151 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) q150 :); have q152 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q151 2 :); have q157 := (fun
         (q147 : ¬Tropic.Cmp q7 q24 q5 q9) => have q153 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q11 10 q9 23 rfl rfl) q147 :); have q154 := (Tropic.Lin.plus _ _ _ _ _ q152 (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 23 10))) q153 :); have q155 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q32) _ q154 :); (Tropic.Lin.finish q7 q11 true q5 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl)
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2)))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 23 7))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) q155 0 (@Tropic.checked q7 q11 _ 23 rfl rfl) q62 :) :); have q158 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) _ _
         (Tropic.spot_intro q7 q11 10 q9 23 rfl rfl) (Classical.byContradiction q157) (Tropic.Step.cmp_link _ q24 _ _ q43 q29) (Tropic.Mag.twoMark q7 q2) :); have q159 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q157)
         (Tropic.Step.cmp_link _ q24 _ _ q43 q29) :); have q164 := (fun (q132 : Tropic.Cmp q7 q24 q9 q2) => have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 10 q9 23 rfl rfl) _ _
         (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) q132 q159 (Tropic.Mag.twoMark q7 q2) :); have q161 := (Tropic.Mag.plus _ _ _ _ q146 _ (Tropic.Mag.plus _ _ _ _ q158 _ q160) :); have q162 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.plus _ _ _ _ q52 _ q51) _ q161 :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) q126 q29 _ q162
         (@Tropic.checked q7 q11 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q163 :) :); have q165 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) q164 :); have q166 := (Tropic.Step.of_zero _ _ true
         (Tropic.Op.maxComp q7 2 q4 q159) :); have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q12 q136) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))
         (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q86 q166) :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q165 _ q167 :); have q172 := (fun (q169 : Tropic.Good q7 true true q9) =>
         have q170 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q7 2 q4) q169 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q157) (Tropic.Step.cmp_link _ q24 _ _ q43 q29) q170 :) :); (Tropic.Lin.finish q7 q11 true q9 true
         (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q11 10 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1)
         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))
         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 23 5)))))) (Tropic.Lin.plus _ _ _ _ _ q131 _ q168) 0 (@Tropic.checked q7 q11 _ 23 rfl rfl) q172 :) :); have q176 := (fun (q125 : Tropic.Cmp q7 q5 q2 q8) => have q175 := (@And.intro (Grow q2 q5 1) (Grow q5 q2 1)
         (Classical.byContradiction q174) q125 :); (q1 q175 :) :); have q179 := (fun (q124 : Tropic.Cmp q7 q24 q2 q5) => have q177 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q105 _ q104) _ (@Tropic.Mag.plus q7 q11 q5 _
         (@Tropic.Mag.weak q7 q11 q5 q24 q5 _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 8 _ 23 rfl rfl) (@Tropic.Step.cost_lb q7 q5) (Tropic.Step.cmp_link _ q24 _ _ q43 q29) (Tropic.Mag.twoMark q7 q5)) _
         (@Tropic.Mag.weak q7 q11 q5 q24 q2 _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) q5 _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) q124 q145 (Tropic.Mag.twoMark q7 q5))) :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) q176 q29 _ q177 (@Tropic.checked q7 q11 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q178 :) :);
         have q180 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) q179 :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q180 (Tropic.Pack.spot
         (Nat.pow 23 5)) q110 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q182 _ q181 :); have q187 := (fun (q185 : ¬Tropic.Good q7 true true q2) => Tropic.Lin.finish q7 q11 true q2 true (Tropic.Pack.spot
         (Nat.pow 23 1)) (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
         (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (@Tropic.Lin.plus q7 q11 _ q2 _ q78 _ (@Tropic.Lin.plus q7 q11 _ q2 _ q79 _
         (@Tropic.Lin.ofGood q7 q11 _ q2 _ _ _ q12 q136))) 1 (@Tropic.checked q7 q11 _ 23 rfl rfl) q185 :); have q190 := (fun (q184 : Tropic.Good q7 true false q2) => have q188 := (Tropic.Step.sign_zero _ _ q184
         (Classical.byContradiction q187) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) q123 q188 :) :); (Tropic.Lin.finish q7 q11 true q2 false (Tropic.Pack.spot (Nat.pow 23 1))
         (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.spot (Nat.pow 23 2)))
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q183) 0
         (@Tropic.checked q7 q11 _ 23 rfl rfl) q190 :) :); have q194 := (fun (q122 : Tropic.Cmp q7 q24 q8 q10) => Tropic.Step.cmp_link _ _ _ _ q122 q29 (Classical.byContradiction q192) :);
         have q195 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q11 11 q10 23 rfl rfl) q194 :); have q199 := (fun (q45 : ¬Tropic.Cmp q7 q24 q8 (Tropic.Op.sub q7 q5 q4)) => have q196 := (Tropic.Lin.plus _ _ _ _
         (Tropic.Pack.spot (Nat.pow 23 10)) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q86 q45) :); have q197 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 23 11))) q195 _ q196 :); (Tropic.Lin.finish q7 q11 true q8 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11))
         (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 23 5)))))) (Tropic.Lin.plus _ _ _ _ _ q121 _ q197) 1 (@Tropic.checked q7 q11 _ 23 rfl rfl) (Tropic.Step.pos_one q7) :) :); have q201 := (fun (q44 : ¬Tropic.Good q7 false false q9) => Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q199) q29 (Tropic.Op.maxComp q7 2 q4 q44) :); have q203 := (fun (q35 : Tropic.Cmp q7 q24 q5 q9) => Tropic.Step.cmp_link _ _ _ _ q35 (Tropic.Step.cmp_link _ q24 _ _ q43 q29)
         (Classical.byContradiction q201) :); have q204 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q11 10 q9 23 rfl rfl) q203 :); have q208 := (fun (q30 : ¬Tropic.Cmp q7 q24 q5 q8) =>
         have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) q30 :); have q34 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q33 2 :);
         have q205 := (Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q204 :); have q206 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q32) _ q205 :);
         (Tropic.Lin.finish q7 q11 true q5 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
         (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) q206 0
         (@Tropic.checked q7 q11 _ 23 rfl rfl) q62 :) :); have q209 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) _ _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) (Classical.byContradiction q208)
         (Tropic.Step.cmp_link _ q24 _ _ q43 q29) (Tropic.Mag.twoMark q7 q2) :); have q211 := (fun (q26 : ¬Tropic.Cmp q7 q2 q5 q8) => have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) _ _
         (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) q26 q29 _ q209 (@Tropic.checked q7 q11 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q210 :) :); have q213 := (fun (q25 : Tropic.Cmp q7 q5 q2 q8) => have q212 := (@And.intro (Grow q2 q5 1)
         (Grow q5 q2 1) (Classical.byContradiction q211) q25 :); (q1 q212 :) :); have q216 := (fun (q23 : Tropic.Cmp q7 q24 q2 q5) => have q214 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q105 _ q104) _
         (@Tropic.Mag.plus q7 q11 q5 _ (@Tropic.Mag.weak q7 q11 q5 q24 q5 _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 8 _ 23 rfl rfl) (@Tropic.Step.cost_lb q7 q5) (Tropic.Step.cmp_link _ q24 _ _ q43 q29)
         (Tropic.Mag.twoMark q7 q5)) _ (@Tropic.Mag.weak q7 q11 q5 q24 q2 _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) q5 _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) q23 (@Tropic.Step.cmp_z q7 q5 q2 q8 q213)
         (Tropic.Mag.twoMark q7 q5))) :); have q215 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q11 7 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) q213 q29 _ q214 (@Tropic.checked q7 q11 _ 23 rfl rfl) :);
         (Tropic.Mag.finish _ _ q215 :) :); have q217 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q11 6 q5 23 rfl rfl) q216 :); have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 23 6))) q217 (Tropic.Pack.spot (Nat.pow 23 5)) q110 :); have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q182 _ q218 :); have q223 := (fun (q221 : ¬Tropic.Good q7 true true q2) =>
         Tropic.Lin.finish q7 q11 true q2 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot
         (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 5))))
         (@Tropic.Lin.plus q7 q11 _ q2 _ q108 _ q218) 0 (@Tropic.checked q7 q11 _ 23 rfl rfl) q221 :); have q225 := (fun (q220 : Tropic.Good q7 true false q2) => have q224 := (Tropic.Step.sign_zero _ _ q220
         (Classical.byContradiction q223) :); (Tropic.Step.cmp_z _ _ _ _ q213 q224 :) :); (Tropic.Lin.finish q7 q11 true q2 false (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q7 q11 1 q2 23 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))))
                                                                                             (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q219) 0 q226 q225 :)
       exact Classical.byContradiction q228)).trans (Quotient.out_eq _)

theorem v_of (x : ℝˢ) (h : BelowHorizon x) :
    ((of x h).v ≼ₐ[x] 1) ∧ (x ≼ₐ[(of x h).v] 1) :=
  of_eq_of.mp (of_v _)

instance : LE Scale := ⟨fun G H => G.v ≼ₐ[H.v] 1⟩
instance : LT Scale := ⟨fun G H => 1 ≺ₐ[G.v] H.v⟩

theorem le_def : G ≤ H ↔ G.v ≼ₐ[H.v] 1 := Iff.rfl
theorem lt_def : G < H ↔ 1 ≺ₐ[G.v] H.v := Iff.rfl

theorem eq_def : G = H ↔ (G.v ≼ₐ[H.v] 1) ∧ (H.v ≼ₐ[G.v] 1) := by
  rw [← of_eq_of (h:=G.below) (k:=H.below), of_v, of_v]

instance : LinearOrder Scale where
  le_refl G := by rw [le_def]; (set_option backward.isDefEq.respectTransparency false in
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => v G) fun h => Tropic.Step.cost q4 (v G)) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                have q8 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.ofOne _ _ _ q7)
                                have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => v G) fun h => Tropic.Step.cost q4 (v G)) }) 2 (Tropic.Step.cost q4
                                  (v G)) 7 rfl rfl
                                have q10 := Tropic.Mag.marked _ _ _ _ _ q9 (Tropic.Mag.rootMark q4 (v G))
                                have q14 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => v G) fun h => Tropic.Step.cost q4 (v G)) }) 1 (v G) 7 rfl rfl
                                have q15 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => v G) fun h => Tropic.Step.cost q4 (v G)) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                have q17 := fun (q1 : ¬Grow (v G) (v G) 1) => have q11 := (Tropic.Step.cmp_z q4 (v G) (v G) (Tropic.Step.one q4) q1 :); have q12 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _
                                  (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ _ q9 (Tropic.Step.cost_lb q4 (v G)) q11 (Tropic.Mag.twoMark q4 (v G)) :); have q13 := (Tropic.Mag.plus _ _ _ _ q8 _ (Tropic.Mag.plus _ _ _ _ q10 _ q12) :);
                                  have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q14 q1 q6 _ q13 q15 :); (Tropic.Mag.finish _ _ q16 :)
                                exact Classical.byContradiction q17)
  le_trans G H K := by simp only [le_def]; (set_option backward.isDefEq.respectTransparency false in
                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                            let q5 := Tropic.Step.one q4
                                            let q11 := Tropic.Step.cost q4 (v H)
                                            have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q13 := Tropic.Op.sub q4 2 (v H)
                                            let q14 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q5) fun h => v H)) (Tropic.fork q4 3 (fun h => v G)
                                              (Tropic.fork q4 4 (fun h => 2) fun h => q13)) }
                                            have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl)
                                            have q16 := Tropic.Mag.ofUnit _ _ (v K) _ (Tropic.Mag.negUnit _ _ _ q15)
                                            let q18 := Tropic.Step.two q4
                                            have q21 := fun (q19 : Tropic.Good q4 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q19)
                                            have q32 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q14 _ (@Tropic.Lin.rscale q4 q14 _ _ (@Tropic.spot_intro q4 q14 4 _ 11 rfl rfl) q5 _
                                              (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q14 q13 _ (@Tropic.spot_intro q4 q14 5 q13 11 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2
                                              (v H) 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 4 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                            have q34 := @Iff.mp _ (Tropic.Good q4 true true q13) (Tropic.Op.leSub q4 2 (v H)) (two_le H)
                                            have q35 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q14 5 q13 11 rfl rfl) q34
                                            have q38 := fun (q31 : ¬Tropic.Promo q4 true q5 (v H)) => have q33 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 2 (v H) 11 rfl rfl) q31 :);
                                              have q36 := (Tropic.Lin.plus q4 q14 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q35 :);
                                              (Tropic.Lin.finish q4 q14 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                 (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                                 (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q36) 1 (@Tropic.checked q4 q14 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                            have q39 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q38)
                                            have q45 := fun (q1 : ¬(Grow (v H) (v G) 1 → Grow (v K) (v H) 1 → Grow (v K) (v G) 1)) => have q7 := (fun (q2 : Tropic.Cmp q4 (v K) (v G) q5) => q1 (@Tropic.Op.impRight _ _
                                              (@Tropic.Op.impRight _ _ q2)) :); have q9 := (fun (q8 : ¬Tropic.Cmp q4 (v H) (v G) q5) => q1 (@Tropic.Op.impLeft _ _ q8) :); have q10 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q9) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q26 := (fun (q17 : Tropic.Cmp q4 q18 q11 q5) => have q22 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro q4 q14 0 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) q17 q21 (Tropic.Mag.twoMark q4 (v K)) :); have q23 := (Tropic.Mag.forceMark _ _ _ _ _
                                              (Tropic.spot_intro q4 q14 0 q11 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q22) (@Tropic.checked q4 q14 _ 11 rfl rfl) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 3
                                              (v G) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) (Classical.byContradiction q9) (Tropic.Step.cmp_z _ _ _ _ q7) q23 :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                              (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 (v G) 11 rfl rfl) q7 q10 _ q24 (@Tropic.checked q4 q14 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q25 :) :);
                                              have q27 := (Tropic.Mag.weak q4 q14 (v K) q18 q11 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q4 q14 0 q11 11 rfl rfl) (v H) (Tropic.Pack.spot (Nat.pow 11 2))
                                              (Tropic.spot_intro q4 q14 2 (v H) 11 rfl rfl) (Tropic.Step.cost_ub _ _ q26) q21 (Tropic.Mag.twoMark q4 (v K)) :); have q30 := (fun (q28 : ¬Tropic.Cmp q4 (v K) (v H) q5) => q1
                                              (@Tropic.Op.impRight _ _ (@Tropic.Op.impLeft _ _ q28)) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 2 (v H) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl)
                                              (Classical.byContradiction q30) (Tropic.Step.cmp_link _ q18 _ _ q39 q10) (Tropic.Mag.rootMark q4 (v K)) :); have q41 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q27 _ q40) :);
                                              have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q41 (@Tropic.checked q4 q14 _ 11 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro q4 q14 3 (v G) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) (Classical.byContradiction q9) (Tropic.Step.cmp_z _ _ _ _ q7) q42 :);
                                              have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) q7 q10 _ q43 (@Tropic.checked q4 q14 _ 11 rfl rfl) :);
                                              (Tropic.Mag.finish _ _ q44 :)
                                            exact Classical.byContradiction q45)
  le_antisymm G H f g := eq_def.mpr ⟨f,g⟩
  le_total G H := by simp only [le_def]; (set_option backward.isDefEq.respectTransparency false in
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          let q5 := Tropic.Step.one q4
                                          have q10 := fun (q8 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                          have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => v H) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (v H)) (Tropic.fork q4 3
                                            (fun h => v G) fun h => Tropic.Step.cost q4 (v G))) }) 2 (Tropic.Step.cost q4 (v H)) 7 rfl rfl
                                          have q12 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (v G) (v H))
                                          have q13 := Tropic.Mag.marked _ _ _ _ _ q11 (Tropic.Mag.rightMark _ _ _ _ q12)
                                          have q14 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => v H) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (v H)) (Tropic.fork q4 3
                                            (fun h => v G) fun h => Tropic.Step.cost q4 (v G))) }) 1 (v H) 7 rfl rfl
                                          have q15 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (v G) (v H))
                                          have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => v H) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (v H)) (Tropic.fork q4 3
                                            (fun h => v G) fun h => Tropic.Step.cost q4 (v G))) }) 0 q5 7 rfl rfl
                                          have q19 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => v H) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (v H)) (Tropic.fork q4 3 (fun h =>
                                            v G) fun h => Tropic.Step.cost q4 (v G))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 7 1))))))) 7 rfl rfl
                                          have q27 := fun (q1 : ¬(Grow (v H) (v G) 1 ∨ Grow (v G) (v H) 1)) => have q7 := (fun (q2 : Tropic.Cmp q4 (v G) (v H) q5) => have q6 := (@Or.inr (Grow (v H) (v G) 1) (Grow (v G) (v H) 1) q2 :);
                                            (q1 q6 :) :); have q16 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q14 _ _ q11 (Tropic.Step.cost_lb q4 (v H)) (Tropic.Step.cmp_z _ _ _ _ q7) q15 :); have q17 := (Tropic.Mag.plus _ _ _ _
                                            (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q13 _ q16) :);
                                            have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q14 q7 q10 _ q17 q19 :); have q23 := (fun (q21 : Tropic.Cmp q4 (v H) (v G) q5) => have q22 := (@Or.inl (Grow (v H) (v G) 1) (Grow (v G)
                                            (v H) 1) q21 :); (q1 q22 :) :); have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q18)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _
                                            (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _ q12)) _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl)
                                            (@Tropic.Step.cost_lb q4 _) (@Tropic.Step.cmp_z q4 _ _ q5 q23) q15)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q23 q10 _ q24
                                            (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q25) :)
                                          exact Classical.byContradiction q27)
  lt := (· < ·)
  lt_iff_le_not_ge G H := by simp only [lt_def, le_def]; (set_option backward.isDefEq.respectTransparency false in
                                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                          let q6 := Tropic.Step.one q5
                                                          have q11 := fun (q9 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
                                                          have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q14 := Tropic.Op.sub q5 2 (v G)
                                                          let q15 := Tropic.Op.sub q5 2 (v H)
                                                          let q16 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => v G) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5
                                                                                             (v G)) fun h => v H)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (v H)) fun h => 2) (Tropic.fork q5 6 (fun h => q14)
                                                            fun h => q15)) }
                                                          have q17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q16 5 2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q6 11 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
                                                          have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 6 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 (v G) 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 2 11 rfl rfl)
                                                            (Tropic.Op.subRow q5 2 (v G))
                                                          have q19 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
                                                          have q21 := @Iff.mp _ (Tropic.Good q5 true true q14) (Tropic.Op.leSub q5 2 (v G)) (two_le G)
                                                          have q22 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q16 6 q14 11 rfl rfl) q21
                                                          have q25 := fun (q12 : ¬Tropic.Promo q5 true q6 (v G)) => have q20 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 (v G) 11 rfl rfl) q12 :);
                                                            have q23 := (Tropic.Lin.plus q5 q16 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q22 :);
                                                            (Tropic.Lin.finish q5 q16 true q6 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q23) 1 (@Tropic.checked q5 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                          have q26 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25)
                                                          let q27 := Tropic.Step.two q5
                                                          have q28 := Tropic.spot_intro q5 q16 2 (Tropic.Step.cost q5 (v G)) 11 rfl rfl
                                                          have q29 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (v H) (v G))
                                                          have q30 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q16 1 (v G) 11 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q5 (v G)) (Tropic.Step.cmp_link _ q27 _ _ q26 q11) q29
                                                          have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q30
                                                          have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl))) _ q31
                                                          have q33 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                          have q35 := Tropic.spot_intro q5 q16 4 (Tropic.Step.cost q5 (v H)) 11 rfl rfl
                                                          have q37 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q16 _ q17 _ (@Tropic.Lin.radd q5 q16 q15 _ (@Tropic.spot_intro q5 q16 7 q15 11 rfl rfl) _ _
                                                            (Tropic.spot_intro q5 q16 3 (v H) 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 5 2 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                          have q39 := @Iff.mp _ (Tropic.Good q5 true true q15) (Tropic.Op.leSub q5 2 (v H)) (two_le H)
                                                          have q40 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q16 7 q15 11 rfl rfl) q39
                                                          have q43 := fun (q36 : ¬Tropic.Promo q5 true q6 (v H)) => have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 (v H) 11 rfl rfl) q36 :);
                                                            have q41 := (Tropic.Lin.plus q5 q16 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q40 :);
                                                            (Tropic.Lin.finish q5 q16 true q6 true (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q5 q16 0 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q41) 1 (@Tropic.checked q5 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                          have q44 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43)
                                                          have q45 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q16 3 (v H) 11 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q5 (v H)) (Tropic.Step.cmp_link _ q27 _ _ q44 q11) q29
                                                          have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ _ _ (@Tropic.spot_intro q5 q16 4 _ 11 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q45
                                                          have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofOne q5 q16 _ (Tropic.spot_intro q5 q16 0 q6 11 rfl rfl))) _ q46
                                                          have q59 := fun (q1 : ¬(Much (v G) 1 (v H) ↔ Grow (v H) (v G) 1 ∧ ¬Grow (v G) (v H) 1)) => have q50 := (fun (q2 : ¬Grow (v G) (v H) 1) => have q8 := (fun (q3 : Tropic.Cmp q5 (v H)
                                                            (v G) q6) => q1 (@Tropic.Op.iffPos _ _ q2 (@And.intro _ _ q3 q2)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q6 11 rfl rfl) _ _
                                                            (Tropic.spot_intro q5 q16 1 (v G) 11 rfl rfl) q8 q11 _ q32 q33 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q6 11 rfl rfl) _ _
                                                            (Tropic.spot_intro q5 q16 3 (v H) 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q2) q11 _ q47 (@Tropic.checked q5 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q34 q48) :) :); have q57 := (fun (q51 : Grow (v H) (v G) 1 ∧ ¬Grow (v G) (v H) 1) => have q54 := (fun (q52 : Tropic.Cmp q5 (v H) (v G) q6) => q1
                                                            (@Tropic.Op.iffPos _ _ (@And.right _ _ q51) (@And.intro _ _ q52 (@And.right _ _ q51))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q5 q16 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 (v G) 11 rfl rfl) q54 q11 _ q32 q33 :); have q56 := (Tropic.Mag.joinOut _ _ _ _ q55
                                                            (@Tropic.Mag.forceOut q5 q16 _ _ q6 _ (Tropic.spot_intro q5 q16 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 (v H) 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                            (@And.right _ _ q51)) q11 _ q47 (@Tropic.checked q5 q16 _ 11 rfl rfl)) :); (Tropic.Mag.finish _ _ q56 :) :); (q1 (Tropic.Op.iffNeg (Much (v G) 1 (v H)) _ q50 q57) :)
                                                          exact Classical.byContradiction q59)
  toDecidableLE _ _ := Classical.propDecidable _

instance : OrderBot Scale where
  bot_le G := by rw [le_def]; (set_option backward.isDefEq.respectTransparency false in
                               let q2 := v ⊥
                               have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               have q5 := fun (q3 : ¬BelowHorizon 2) => q3 (And.right horizon_inf)
                               have q6 := And.right (v_of _ (Classical.byContradiction q5))
                               have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                               have q11 := fun (q7 : Tropic.Good q9 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q9 2) (Tropic.Step.of_zero _ _ true q7)
                               have q12 := Classical.byContradiction q5
                               let q13 := Tropic.Step.one q9
                               have q14 := Tropic.Step.cmp_link q9 (v (of 2 q12)) 2 q13 q6 q11
                               let q16 := Tropic.Op.sub q9 q2 2
                               let q17 : (Tropic.Basis q9) := { base := 11, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q13) fun h => q2) (Tropic.fork q9 2 (fun h => 2) fun h => q16) }
                               have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q17 2 2 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 0 q13 11 rfl rfl) _ _ (Tropic.Op.castRow q9 2)
                               have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 3 q16 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 2 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q2 11 rfl rfl) (Tropic.Op.subRow q9 q2 2)
                               have q20 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q19)
                               have q23 := @Iff.mp _ (Tropic.Good q9 false false q16) (Tropic.Op.eqSub q9 q2 2) v_bot
                               have q24 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q9 q17 3 q16 11 rfl rfl) q23
                               have q30 := Tropic.checked q9 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                               have q32 := fun (q1 : ¬Grow (v G) q2 1) => have q28 := (fun (q15 : ¬Tropic.Cmp q9 (Tropic.Step.two q9) q2 q13) => have q21 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                 (Tropic.spot_intro q9 q17 0 q13 11 rfl rfl) q15 :); have q22 := (Tropic.Lin.times q9 q17 false q2 (Tropic.Pack.spot (Nat.pow 11 0)) q21 2 :); have q25 := (Tropic.Lin.plus q9 q17 false q2 (Tropic.Pack.times
                                 (Tropic.Pack.spot (Nat.pow 11 0)) 2) q22 (Tropic.Pack.spot (Nat.pow 11 3)) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q20) _ q25 :);
                                 (Tropic.Lin.finish q9 q17 false q2 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q9 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 11 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                 (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2) (Tropic.Pack.spot (Nat.pow 11 3)))) q26 0
                                 (@Tropic.checked q9 q17 _ 11 rfl rfl) (Tropic.Step.cmp_z q9 (v G) q2 q13 q1) :) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q2 11 rfl rfl) _ _
                                 (Tropic.spot_intro q9 q17 0 q13 11 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z q9 (v G) q2 q13 q1) (Tropic.Mag.twoMark q9 (v G)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro q9 q17 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q2 11 rfl rfl) q1 q14 _ q29 q30 :); (Tropic.Mag.finish _ _ q31 :)
                               exact Classical.byContradiction q32)

instance : Inhabited Scale := ⟨⊥⟩

theorem v_strictMono : StrictMono v := by
  intro G H
  rw [lt_def]
  (set_option backward.isDefEq.respectTransparency false in
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q11 := fun (q9 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q13 := Tropic.Op.sub q6 2 (v H)
   let q14 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => v H) fun h => Tropic.Step.cost q6 (v G))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => v G) fun h => q13)
     (Tropic.fork q6 5 (fun h => Tropic.Op.sub q6 (v H) (v G)) fun h => 2)) }
   have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q14 0 q7 15 rfl rfl)
   have q16 := Tropic.spot_intro q6 q14 2 (Tropic.Step.cost q6 (v G)) 15 rfl rfl
   have q17 := Tropic.Mag.marked _ _ _ _ _ q16 (Tropic.Mag.rootMark q6 (v G))
   have q18 := Tropic.Mag.ofUnit q6 q14 (v G) (Tropic.Pack.spot (Nat.pow 15 0)) q15
   have q20 := Tropic.spot_intro q6 q14 5 (Tropic.Op.sub q6 (v H) (v G)) 15 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q6 q14 3 (v G) 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 (v H) 15 rfl rfl) (Tropic.Op.subRow q6 (v H) (v G))
   have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.rscale q6 q14 _ _ (@Tropic.spot_intro q6 q14 6 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q14 0 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
     (@Tropic.Lin.radd q6 q14 q13 _ (Tropic.spot_intro q6 q14 4 q13 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 (v H) 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 6 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q25 := fun (q23 : ¬Tropic.Good q6 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q23)
   have q26 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q6 q14 0 q7 15 rfl rfl) (Classical.byContradiction q25)
   have q27 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q26 2
   have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q22) _ q27
   let q37 := Tropic.Step.two q6
   have q38 := Tropic.Lin.ofZero _ _ false (v H) _ (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.rscale q6 q14 _ _ (@Tropic.spot_intro q6 q14 6 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q14 0 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
     (@Tropic.Lin.radd q6 q14 q13 _ (Tropic.spot_intro q6 q14 4 q13 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 (v H) 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 6 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q58 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
   have q60 := fun (q1 : ¬(Much (v G) 1 (v H) → v G < v H)) => have q4 := (fun (q2 : ¬¬Grow (v G) (v H) 1) => have q3 := (Tropic.Op.impLeft (Much (v G) 1 (v H)) (v G < v H) q2 :); (q1 q3 :) :); have q8 := (@Iff.mp _ (¬Tropic.Cmp q6 (v G)
     (v H) q7) (Iff.refl (¬Grow (v G) (v H) 1)) (Classical.byContradiction q4) :); have q32 := (fun (q30 : ¬Tropic.Op.le q6 (v H) (v G)) => have q31 := (Tropic.Op.impRight (Much (v G) 1 (v H)) _ (@Iff.mpr _ _
     (@Tropic.Op.ltNot q6 _ _) q30) :); (q1 q31 :) :); have q33 := (@Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (v H) (v G))) (Tropic.Op.leSub q6 (v H) (v G)) (Classical.byContradiction q32) :); have q41 := (fun
     (q39 : Tropic.Cmp q6 q37 (v H) q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q14 _ _ q7 _ (Tropic.spot_intro q6 q14 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 (v H) 15 rfl rfl) q8 q11 _ (@Tropic.Mag.weak q6 q14 _ q37 _ _
     (Tropic.spot_intro q6 q14 1 (v H) 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q14 0 q7 15 rfl rfl) q39 (@Tropic.Step.cmp_z q6 _ _ q7 q8) (@Tropic.Mag.twoMark q6 _)) (@Tropic.checked q6 q14 _ 15 rfl rfl)) :);
     have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q14 0 q7 15 rfl rfl) q41 :); have q43 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q42 2 :); have q47 := (fun (q36 : ¬Tropic.Cmp q6 q37
     (v H) q13) => have q44 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q14 4 q13 15 rfl rfl) q36 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q44 :);
     (Tropic.Lin.finish q6 q14 false (v H) false (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q14 1 (v H) 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 6)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q45) 0 (@Tropic.checked q6 q14 _ 15 rfl rfl)
     (Tropic.Step.cmp_z _ _ _ _ q8) :) :); have q50 := (fun (q35 : Tropic.Good q6 true false q13) => have q48 := (Tropic.Step.sign_zero _ _ q35 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ _) (@two_le H)) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q8) q48 :) :); have q52 := (fun (q19 : ¬Tropic.Promo q6 true q13 (v G)) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 3 (v G) 15 rfl rfl) q19 :);
     have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q20 q33) :); (Tropic.Lin.finish q6 q14 true q13 false
     (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q6 q14 4 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
     (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 15 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 15 0)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q34) 0 (@Tropic.checked q6 q14 _ 15 rfl rfl) q50 :) :);
     have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q8) :); have q55 := (Tropic.Mag.weak _ _ _ q37 _ _
     (Tropic.spot_intro q6 q14 3 (v G) 15 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q6 (v G)) (Tropic.Step.cmp_link _ q37 _ _ q53 q54) (Tropic.Mag.twoMark q6 (v G)) :); have q56 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.plus q6 q14 _ _
     (@Tropic.Mag.weak q6 q14 _ q37 _ _ (Tropic.spot_intro q6 q14 1 (v H) 15 rfl rfl) q13 _ (Tropic.spot_intro q6 q14 4 q13 15 rfl rfl) (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q6 (v G))) _
     (@Tropic.Mag.weak q6 q14 _ q37 q13 _ (Tropic.spot_intro q6 q14 4 q13 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 (v G) 15 rfl rfl) q53 q54 (Tropic.Mag.twoMark q6 (v G)))) :); have q57 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q18 _ q17) _ q56 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 (v H) 15 rfl rfl) q8 q11 _ q57 q58 :); (Tropic.Mag.finish _ _ q59 :)
   exact Classical.byContradiction q60)

def Mod (G : Scale) (x : ℝˢ) : Prop := x ≼ₐ[G.v] 1
def Tiny (G : Scale) (x : ℝˢ) : Prop := x ≺ₐ[G.v] 1

set_option maxHeartbeats 4000000 in
theorem of_le {x : ℝˢ} {h} : of x h ≤ G ↔ G.Mod x := by rw [le_def]; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 := v (of x h)
                                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                      let q6 := Tropic.Step.one q5
                                                                      have q11 := fun (q9 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
                                                                      let q13 := Tropic.Step.two q5
                                                                      let q14 := Tropic.Step.cost q5 x
                                                                      let q16 := Tropic.Step.cost q5 q2
                                                                      have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                      let q20 := Tropic.Op.sub q5 2 q2
                                                                      let q21 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q6) fun h => x)) (Tropic.fork q5 4
                                                                        (Tropic.fork q5 3 (fun h => q2) fun h => q16) (Tropic.fork q5 5 (fun h => 2) fun h => q20)) }
                                                                      have q22 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl)
                                                                      have q23 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.negUnit _ _ _ q22)
                                                                      have q26 := fun (q24 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q24)
                                                                      have q36 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.rscale q5 q21 _ _ (@Tropic.spot_intro q5 q21 5 _ 11 rfl rfl) q6 _
                                                                        (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q21 q20 _ (@Tropic.spot_intro q5 q21 6 q20 11 rfl rfl) q2 _
                                                                        (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 5 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                                                      have q38 := @Iff.mp _ (Tropic.Good q5 true true q20) (Tropic.Op.leSub q5 2 q2) (two_le (of x h))
                                                                      have q39 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q21 6 q20 11 rfl rfl) q38
                                                                      have q42 := fun (q35 : ¬Tropic.Promo q5 true q6 q2) => have q37 := (Tropic.Lin.ofNotPromo q5 q21 q6 true q2 (Tropic.Pack.spot (Nat.pow 11 3))
                                                                        (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q35 :); have q40 := (Tropic.Lin.plus q5 q21 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q37
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q39 :);
                                                                        (Tropic.Lin.finish q5 q21 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q40) 1
                                                                           (@Tropic.checked q5 q21 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                                      have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
                                                                      have q44 := Tropic.Mag.weak q5 q21 (v G) q13 q2 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 11 4))
                                                                        (Tropic.spot_intro q5 q21 4 q16 11 rfl rfl) (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_link _ q13 _ _ q43 q11) (Tropic.Mag.twoMark q5 (v G))
                                                                      have q45 := Tropic.Mag.ofUnit _ _ (v G) _ q22
                                                                      have q49 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q22)
                                                                      have q52 := fun (q50 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q50)
                                                                      have q76 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                                                      have q78 := fun (q1 : ¬(Grow (v G) q2 1 ↔ Mod G x)) => have q48 := (fun (q15 : Tropic.Cmp q5 q13 q16 q6) => have q27 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                        (Tropic.spot_intro q5 q21 4 q16 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) q15 q26 (Tropic.Mag.twoMark q5 (v G)) :);
                                                                        have q28 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 q16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q23 _ q27) (@Tropic.checked q5 q21 _ 11 rfl rfl) :);
                                                                        have q31 := (fun (q18 : ¬Tropic.Cmp q5 (v G) x q6) => have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 x 11 rfl rfl) _ _
                                                                        (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (And.right (v_of _ h)) (Tropic.Step.cmp_z _ _ _ _ q18) q28 :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                        (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 x 11 rfl rfl) q18 q11 _ q29 (@Tropic.checked q5 q21 _ 11 rfl rfl) :);
                                                                        (Tropic.Mag.finish _ _ q30 :) :); have q33 := (fun (q17 : Tropic.Cmp q5 (v G) q2 q6) => have q32 := (Tropic.Op.iffPos (Grow (v G) q2 1) (Mod G x) q17
                                                                        (Classical.byContradiction q31) :); (q1 q32 :) :); have q34 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q16 11 rfl rfl) q28 :);
                                                                        have q46 := (Tropic.Mag.plus _ _ _ _ q34 _ q44 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl) q33 q11 _ (Tropic.Mag.plus _ _ _ _ q45 _ q46) (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :) :);
                                                                        have q56 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q5 q21 4 q16 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q48) q26
                                                                        (Tropic.Mag.rootMark q5 q13) :); have q62 := (fun (q12 : Tropic.Cmp q5 q13 q14 q6) => have q53 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                        (Tropic.spot_intro q5 q21 0 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) q12 q52 (Tropic.Mag.rootMark q5 q13) :);
                                                                        have q54 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q49 _ q53) (@Tropic.checked q5 q21 _ 11 rfl rfl) :);
                                                                        have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (And.left (v_of _ h))
                                                                        (Tropic.Step.cmp_link _ q13 _ _ q43 q11) q54 :); have q57 := (Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) :);
                                                                        have q58 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q16 11 rfl rfl) _ q57 (@Tropic.checked q5 q21 _ 11 rfl rfl) :);
                                                                        have q59 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q16 11 rfl rfl) q58 :); have q60 := (Tropic.Mag.plus _ _ _ _
                                                                        (Tropic.Mag.ofUnit _ _ q13 _ q22) _ q59 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q48 q11 _ q60 (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :);
                                                                        have q63 := (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_ub _ _ q62) q52 :); have q68 := (fun (q3 : Tropic.Cmp q5 (v G) q2 q6) => have q8 := (fun
                                                                        (q7 : Tropic.Cmp q5 (v G) x q6) => q1 (@Tropic.Op.iffPos _ _ q3 q7) :); have q64 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.plus q5 q21 _ _
                                                                        (@Tropic.Mag.weak q5 q21 _ _ q2 _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) q3 (Tropic.Step.cmp_link _ q13 _ _ q43 q11)
                                                                        (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q21 _ q13 q16 _ (Tropic.spot_intro q5 q21 4 q16 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl)
                                                                        (Tropic.Step.cost_ub _ _ q48) q26 (Tropic.Mag.twoMark q5 (v G)))) :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q16 11 rfl rfl) _ q64
                                                                        (@Tropic.checked q5 q21 _ 11 rfl rfl) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 x 11 rfl rfl) _ _
                                                                        (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (And.right (v_of _ h)) q63 q65 :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q5 _ 2 x 11 rfl rfl) q8 q11 _ q66 (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :) :); have q70 := (fun (q69 : ¬Tropic.Cmp q5
                                                                        (v G) x q6) => q1 (@Tropic.Op.iffNeg _ _ q68 q69) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 x 11 rfl rfl) _ _
                                                                        (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (Classical.byContradiction q70) q63 (Tropic.Mag.rootMark q5 (v G)) :); have q72 := (Tropic.Mag.weak _ _ _ q13 _ _
                                                                        (Tropic.spot_intro q5 q21 0 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 x 11 rfl rfl) (Tropic.Step.cost_ub _ _ q62) q52 (Tropic.Mag.twoMark q5 (v G)) :);
                                                                        have q73 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q71 _ q72) :); have q74 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                        (Tropic.spot_intro q5 q21 0 q14 11 rfl rfl) _ q73 (@Tropic.checked q5 q21 _ 11 rfl rfl) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                        (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (And.left (v_of _ h)) (Tropic.Step.cmp_link _ q13 _ _ q43 q11) q74 :);
                                                                        have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q68 q11 _ q75 q76 :);
                                                                        (Tropic.Mag.finish _ _ q77 :)
                                                                      exact Classical.byContradiction q78)

theorem mod_iff {x : ℝˢ} : G.Mod x ↔ ∃ n : ℕ, |x| ≤ G.v ^ n := by
  unfold Mod Grow
  rw [abs_of_pos (by (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                      let q4 := Tropic.Step.one q3
                      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 0 2 11 rfl rfl
                      have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 1 q4 11 rfl rfl
                      have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                      have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 (v G))
                      have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                      have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 3 (v G) 11 rfl rfl
                      have q15 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 2 (Tropic.Op.sub q3 2
                        (v G)) 11 rfl rfl
                      have q16 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (v G))) (Tropic.Op.leSub q3 2 (v G)) (two_le G)
                      have q19 := fun (q1 : ¬0 < v G) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (v G)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q11) :); have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13
                        (Classical.byContradiction q12) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                        (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q16) :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h =>
                                                                          v G) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q17) 1
                                                                          (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                      exact Classical.byContradiction q19) : 0 < G.v), max_eq_right G.two_le]
  simp

theorem tiny_iff {x : ℝˢ} : G.Tiny x ↔ ∀ n : ℕ, |x| < (G.v ^ n)⁻¹ := by
  have p : 0 < G.v := by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                          let q4 := Tropic.Step.one q3
                          have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 0 2 11 rfl rfl
                          have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 1 q4 11 rfl rfl
                          have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                          have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 (v G))
                          have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                          have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 3 (v G) 11 rfl rfl
                          have q15 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G)) fun h => v G) }) 2 (Tropic.Op.sub q3 2
                            (v G)) 11 rfl rfl
                          have q16 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (v G))) (Tropic.Op.leSub q3 2 (v G)) (two_le G)
                          have q19 := fun (q1 : ¬0 < v G) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (v G)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q11) :); have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13
                            (Classical.byContradiction q12) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                            (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q16) :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (v G))
                                                                              fun h => v G) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q17) 1
                                                                              (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                          exact Classical.byContradiction q19)
  unfold Tiny Much Grow
  rw [abs_of_pos p, max_eq_right G.two_le, abs_one]
  simp [← one_div, lt_div_iff₀' (pow_pos p _)]

variable {x y : ℝˢ}

theorem Mod.mono (h : G.Mod x) (e : G ≤ H) : H.Mod x := by
  rw [le_def] at e; (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                     let q4 := Tropic.Step.one q3
                     let q6 := Tropic.Step.cost q3 (v G)
                     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q8 := Tropic.Op.sub q3 2 (v G)
                     let q9 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q4) fun h => v G)) (Tropic.fork q3 3 (fun h => x) (Tropic.fork q3 4 (fun h => 2) fun h =>
                       q8)) }
                     have q10 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl)
                     have q11 := Tropic.Mag.ofUnit _ _ (v H) _ (Tropic.Mag.negUnit _ _ _ q10)
                     let q13 := Tropic.Step.two q3
                     have q16 := fun (q14 : Tropic.Good q3 false false q6) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q14)
                     have q24 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 q9 _ (@Tropic.Lin.rscale q3 q9 _ _ (@Tropic.spot_intro q3 q9 4 _ 11 rfl rfl) q4 _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) 1 2
                       (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 q9 q8 _ (@Tropic.spot_intro q3 q9 5 q8 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 (v G) 11 rfl rfl) _ _ (@Tropic.spot_intro q3 q9 4 _ 11 rfl rfl)
                       (@Tropic.Op.subRow q3 _ _)))
                     have q26 := @Iff.mp _ (Tropic.Good q3 true true q8) (Tropic.Op.leSub q3 2 (v G)) (two_le G)
                     have q27 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q9 5 q8 11 rfl rfl) q26
                     have q30 := fun (q23 : ¬Tropic.Promo q3 true q4 (v G)) => have q25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q9 2 (v G) 11 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus q3 q9 true q4 (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 11 2))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q27 :);
                       (Tropic.Lin.finish q3 q9 true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                          (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                          (Tropic.Lin.plus _ _ _ _ _ q24 _ q28) 1 (@Tropic.checked q3 q9 _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                     have q31 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30)
                     have q36 := Tropic.checked q3 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                     have q38 := fun (q1 : ¬Mod H x) => have q5 := (Tropic.Step.cmp_link q3 (v G) x q4 h (Tropic.Step.cmp_z q3 (v H) x q4 q1) :); have q21 := (fun (q12 : Tropic.Cmp q3 q13 q6 q4) => have q17 := (Tropic.Mag.weak _ _ _ _ _ _
                       (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) q12 q16 (Tropic.Mag.twoMark q3 (v H)) :); have q18 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) _
                       (Tropic.Mag.plus _ _ _ _ q11 _ q17) (@Tropic.checked q3 q9 _ 11 rfl rfl) :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 3 x 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) h
                       (Tropic.Step.cmp_z q3 (v H) x q4 q1) q18 :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 3 x 11 rfl rfl) q1 q5 _ q19
                       (@Tropic.checked q3 q9 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q20 :) :); have q22 := (Tropic.Mag.weak q3 q9 (v H) q13 q6 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) (v G)
                       (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q9 2 (v G) 11 rfl rfl) (Tropic.Step.cost_ub _ _ q21) q16 (Tropic.Mag.twoMark q3 (v H)) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 2
                       (v G) 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) e (Tropic.Step.cmp_link _ q13 _ _ q31 q5) (Tropic.Mag.rootMark q3 (v H)) :); have q33 := (Tropic.Mag.plus _ _ _ _ q11 _
                       (Tropic.Mag.plus _ _ _ _ q22 _ q32) :); have q34 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) _ q33 (@Tropic.checked q3 q9 _ 11 rfl rfl) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _
                       (Tropic.spot_intro q3 q9 3 x 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) h (Tropic.Step.cmp_z q3 (v H) x q4 q1) q34 :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 3 x 11 rfl rfl) q1 q5 _ q35 q36 :); (Tropic.Mag.finish _ _ q37 :)
                     exact Classical.byContradiction q38)

theorem Tiny.mono (h : G.Tiny x) (e : H ≤ G) : H.Tiny x := by
  rw [le_def] at e; (set_option backward.isDefEq.respectTransparency false in
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Tropic.Step.one q4
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) q5 x) (Iff.refl (¬Grow (v G) 1 x)) h
                     let q9 := Tropic.Step.cost q4 (v H)
                     have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q11 := Tropic.Op.sub q4 2 (v H)
                     let q12 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => v H)) (Tropic.fork q4 3 (fun h => x) (Tropic.fork q4 4 (fun h => 2) fun h =>
                       q11)) }
                     have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl)
                     have q14 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.negUnit _ _ _ q13)
                     let q16 := Tropic.Step.two q4
                     have q19 := fun (q17 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q17)
                     have q27 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.rscale q4 q12 _ _ (@Tropic.spot_intro q4 q12 4 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) 1 2
                       (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 5 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 (v H) 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 4 _ 11 rfl rfl)
                       (@Tropic.Op.subRow q4 _ _)))
                     have q29 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 2 (v H)) (two_le H)
                     have q30 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q12 5 q11 11 rfl rfl) q29
                     have q33 := fun (q26 : ¬Tropic.Promo q4 true q5 (v H)) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 (v H) 11 rfl rfl) q26 :); have q31 := (Tropic.Lin.plus q4 q12 true q5
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q30 :);
                       (Tropic.Lin.finish q4 q12 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                          (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                          (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 1 (@Tropic.checked q4 q12 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                     have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33)
                     have q35 := Tropic.Step.cmp_link _ q16 _ _ q34 (Tropic.Step.cmp_z _ _ _ _ q7)
                     have q36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 (v H) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) e q35 (Tropic.Mag.rootMark q4 (v G))
                     have q40 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                     have q42 := fun (q1 : ¬Tiny H x) => have q6 := (fun (q2 : ¬Tropic.Cmp q4 (v H) q5 x) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q8 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q6)
                       (Tropic.Step.cmp_z _ _ _ _ q7) :); have q24 := (fun (q15 : Tropic.Cmp q4 q16 q9 q5) => have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q9 11 rfl rfl) _ _
                       (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) q15 q19 (Tropic.Mag.twoMark q4 (v G)) :); have q21 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q9 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q14 _ q20)
                       (@Tropic.checked q4 q12 _ 11 rfl rfl) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 x 11 rfl rfl) (Classical.byContradiction q6)
                       (Tropic.Step.cmp_z _ _ _ _ q7) q21 :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 3 x 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) q7 q8 _ q22
                       (@Tropic.checked q4 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :) :); have q25 := (Tropic.Mag.weak q4 q12 (v G) q16 q9 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q4 q12 0 q9 11 rfl rfl) (v H)
                       (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q12 2 (v H) 11 rfl rfl) (Tropic.Step.cost_ub _ _ q24) q19 (Tropic.Mag.twoMark q4 (v G)) :); have q37 := (Tropic.Mag.plus _ _ _ _ q14 _
                       (Tropic.Mag.plus _ _ _ _ q25 _ q36) :); have q38 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q37 (@Tropic.checked q4 q12 _ 11 rfl rfl) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _
                       (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 x 11 rfl rfl) (Classical.byContradiction q6) (Tropic.Step.cmp_z _ _ _ _ q7) q38 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q4 q12 3 x 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) q7 q8 _ q39 q40 :); (Tropic.Mag.finish _ _ q41 :)
                     exact Classical.byContradiction q42)

theorem mod_one (G : Scale) : G.Mod 1 := by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                             let q4 := Tropic.Step.one q3
                                             let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                             have q7 := fun (q1 : ¬Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3
                                               (v G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                             exact Classical.byContradiction q7)
theorem Tiny.mod (h : G.Tiny x) : G.Mod x := by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 have q3 := @Iff.mp _ (¬Tropic.Cmp { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (v G)
                                                   (Tropic.Step.one { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) x) (Iff.refl (¬Grow (v G) 1 x)) h
                                                 have q4 := Tropic.spot_intro ({ K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                   ({ base := 5, env := Tropic.fork { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                        Tropic.Step.one { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => x }) 0
                                                   (Tropic.Step.one { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) 5 rfl rfl
                                                 have q5 := Tropic.spot_intro ({ K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                   ({ base := 5, env := Tropic.fork { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                        Tropic.Step.one { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => x }) 1 x 5 rfl rfl
                                                 have q8 := Tropic.checked ({ K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                   ({ base := 5, env := Tropic.fork { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                        Tropic.Step.one { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => x }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                 have q10 := fun (q1 : ¬Mod G x) => have q6 := (Tropic.Step.cmp_z ({ K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (v G) x
                                                   (Tropic.Step.one { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) q1 :); have q7 := (Tropic.Mag.strong _ _ (v G) _ _ _ q5 _ _ q4 q3 q6 :);
                                                   have q9 := (Tropic.Mag.forceOut _ _ _ _ _ _ q4 _ _ q5 q1 (Tropic.Step.cmp_z _ _ _ _ q3) _ q7 q8 :); (Tropic.Mag.finish _ _ q9 :)
                                                 exact Classical.byContradiction q10)
theorem Mod.mul (h : G.Mod x) (j : G.Mod y) : G.Mod (x*y) := by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                 let q5 := Tropic.Step.one q4
                                                                 have q8 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x * y) (Tropic.fork q4 2 (fun h => x) fun h =>
                                                                   y) }) 0 q5 11 rfl rfl
                                                                 have q9 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q8)
                                                                 have q16 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x * y) (Tropic.fork q4 2 (fun h => x) fun h => y) }) 1
                                                                   (x * y) 11 rfl rfl
                                                                 have q17 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x * y) (Tropic.fork q4 2 (fun h => x) fun h => y) })
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                                                 have q19 := fun (q1 : ¬Mod G (x * y)) => have q7 := (fun (q2 : Tropic.Good q4 false false x) => Tropic.Step.cmp_z q4 (v G) (x * y) q5 q1 (Tropic.Step.prod_left q4 x y
                                                                   (x * y) rfl q2) :); have q10 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (v G) _ q9) _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofMul q4 _ x _
                                                                   (@Tropic.spot_intro q4 _ 2 x 11 rfl rfl) y _ (@Tropic.spot_intro q4 _ 3 y 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 1 _ 11 rfl rfl) rfl
                                                                   (@Tropic.Step.cmp_z q4 _ _ q5 q1))) :); have q13 := (fun (q11 : Tropic.Good q4 false false y) => Tropic.Step.cmp_z q4 (v G) (x * y) q5 q1 (Tropic.Step.prod_right q4 x y
                                                                   (x * y) rfl q11) :); have q14 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 y 11 rfl rfl) _ _ q8 j q13 (Tropic.Mag.rootMark q4 (v G)) :);
                                                                   have q15 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ x _ (@Tropic.spot_intro q4 _ 2 x 11 rfl rfl) q5 _ q8 h q7 (@Tropic.Mag.rootMark q4 _)) _ q14 :);
                                                                   have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q16 q1 (Tropic.Step.cmp_link q4 (v G) x q5 h q7) _ (Tropic.Mag.plus _ _ _ _ q10 _ q15) q17 :);
                                                                   (Tropic.Mag.finish _ _ q18 :)
                                                                 exact Classical.byContradiction q19)
theorem Tiny.mul_mod (h : G.Tiny x) (j : G.Mod y) : G.Tiny (x*y) := by (set_option backward.isDefEq.respectTransparency false in
                                                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                        have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) x) (Iff.refl (¬Grow (v G) 1 x)) h
                                                                        have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => y)
                                                                          fun h => x * y) }) 1 (Tropic.Step.one q4) 11 rfl rfl
                                                                        have q11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q10)
                                                                        have q18 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => y)
                                                                          fun h => x * y) }) 0 x 11 rfl rfl
                                                                        have q19 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => y) fun h =>
                                                                          x * y) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                                                          (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                                                                        have q21 := fun (q1 : ¬Tiny G (x * y)) => have q6 := (fun (q5 : ¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) (x * y)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q5) :);
                                                                          have q9 := (fun (q2 : Tropic.Good q4 false false x) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q6) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                          (Tropic.Step.prod_left q4 x y (x * y) rfl q2) :); have q12 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (v G) _ q11) _ (@Tropic.Mag.ofUnit q4 _ _ _
                                                                          (@Tropic.Mag.ofMul q4 _ x _ (@Tropic.spot_intro q4 _ 0 x 11 rfl rfl) y _ (@Tropic.spot_intro q4 _ 2 y 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) rfl
                                                                          (@Tropic.Step.cmp_link q4 _ _ _ (Classical.byContradiction q6) (Tropic.Step.cmp_z _ _ _ _ q7)))) :); have q15 := (fun (q13 : Tropic.Good q4 false false y) =>
                                                                          Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q6) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Step.prod_right q4 x y (x * y) rfl q13) :);
                                                                          have q16 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 y 11 rfl rfl) _ _ q10 j q15 (Tropic.Mag.rootMark q4 (v G)) :);
                                                                          have q17 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) (Classical.byContradiction q6)
                                                                          (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rootMark q4 _)) _ q16 :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q10 q7 q9 _
                                                                          (Tropic.Mag.plus _ _ _ _ q12 _ q17) q19 :); (Tropic.Mag.finish _ _ q20 :)
                                                                        exact Classical.byContradiction q21)


theorem mod_zero (G : Scale) : G.Mod 0 := by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                              have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                              have q6 := fun (q1 : ¬Mod G 0) => Tropic.Step.cmp_z q3 (v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                              exact Classical.byContradiction q6)
theorem Mod.neg (h : G.Mod x) : G.Mod (-x) := by (set_option backward.isDefEq.respectTransparency false in
                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                  let q5 := Tropic.Step.one q4
                                                  have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                  have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -x) (Tropic.fork q4 2 (fun h => x) fun h => Tropic.Step.zero q4) }) 1
                                                    (-x) 7 rfl rfl
                                                  have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -x) (Tropic.fork q4 2 (fun h => x) fun h =>
                                                    Tropic.Step.zero q4) }) 2 x 7 rfl rfl
                                                  have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -x) (Tropic.fork q4 2 (fun h => x) fun h => Tropic.Step.zero q4) }) 3
                                                    (Tropic.Step.zero q4) 7 rfl rfl
                                                  have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.negRow q4 x)
                                                  have q13 := Tropic.Lin.ofZero _ _ false (-x) _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                  have q14 := Tropic.Lin.ofGood _ _ false (-x) true _ _ q11 rfl
                                                  have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -x) (Tropic.fork q4 2 (fun h => x) fun h =>
                                                    Tropic.Step.zero q4) }) 0 q5 7 rfl rfl
                                                  have q22 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -x) (Tropic.fork q4 2 (fun h => x) fun h => Tropic.Step.zero q4) })
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                  have q24 := fun (q1 : ¬Mod G (-x)) => have q17 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (-x) x) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 7 3))) q14 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q8) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _
                                                    (Tropic.Lin.plus _ _ _ _ _ q13 _ q15) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (v G) (-x) q5 q1) :) :); have q18 := (Tropic.Step.cmp_link _ _ _ _
                                                    (Classical.byContradiction q17) (Tropic.Step.cmp_z q4 (v G) (-x) q5 q1) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q19 h q18 (Tropic.Mag.rootMark q4 (v G)) :);
                                                    have q21 := (Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.weak q4 _ _ _ _ _ q9 x _ q10 (Classical.byContradiction q17) (Tropic.Step.cmp_z q4 (v G) (-x) q5 q1) (@Tropic.Mag.twoMark q4 _)) :);
                                                    have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q9 q1 q7 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                                  exact Classical.byContradiction q24)
theorem Mod.abs (h : G.Mod x) : G.Mod |x| := by (set_option backward.isDefEq.respectTransparency false in
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 let q5 := Tropic.Step.two q4
                                                 let q7 := Tropic.Step.one q4
                                                 have q9 := fun (q6 : Tropic.Good q4 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
                                                 let q11 := Tropic.Op.neg q4 x
                                                 let q12 := Tropic.Op.sub q4 |x| q11
                                                 let q13 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => x) (Tropic.fork q4 1 (fun h => |x|) fun h => q12)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                                   (fun h => q7) fun h => q11) (Tropic.fork q4 5 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |x| x)) }
                                                 have q16 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                                                 have q20 := Tropic.spot_intro q4 q13 5 (Tropic.Step.zero q4) 15 rfl rfl
                                                 have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 4 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 x 15 rfl rfl) _ _ q20 (Tropic.Op.negRow q4 x)
                                                 have q22 := Tropic.spot_intro q4 q13 6 (Tropic.Op.sub q4 |x| x) 15 rfl rfl
                                                 have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q4 q13 0 x 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 (|x|) 15 rfl rfl) (Tropic.Op.subRow q4 (|x|) x)
                                                 have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q12 _ (Tropic.spot_intro q4 q13 2 q12 15 rfl rfl) q11 _
                                                   (Tropic.spot_intro q4 q13 4 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 (|x|) 15 rfl rfl) (@Tropic.Op.subRow q4 _ q11)))
                                                 have q25 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q24)
                                                 have q26 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                                 have q27 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q20 (Tropic.Step.of_zero _ _ false q26)
                                                 have q28 := Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.spot (Nat.pow 15 5)) q27
                                                 have q33 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q12 _ (Tropic.spot_intro q4 q13 2 q12 15 rfl rfl) q11 _
                                                   (Tropic.spot_intro q4 q13 4 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 (|x|) 15 rfl rfl) (@Tropic.Op.subRow q4 _ q11)))
                                                 have q34 := Tropic.Lin.ofZero q4 q13 false (|x|) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 15 1)))))) q33
                                                 have q35 := Tropic.Lin.ofGood q4 q13 false (|x|) false (Tropic.Step.zero q4) (Tropic.Pack.spot (Nat.pow 15 5)) q20 q26
                                                 have q36 := Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.spot (Nat.pow 15 5)) q35
                                                 have q56 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                 have q58 := fun (q1 : ¬Mod G |x|) => have q18 := (fun (q2 : Tropic.Cmp q4 q5 |x| x) => have q10 := (Tropic.Step.cmp_link _ _ _ _ q2 (Tropic.Step.cmp_z q4 (v G) (|x|) q7 q1) :);
                                                   have q14 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 x 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 3 q7 15 rfl rfl) h q10 (Tropic.Mag.rootMark q4 (v G)) :);
                                                   have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 (|x|) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 x 15 rfl rfl) q2 (Tropic.Step.cmp_z q4 (v G) (|x|) q7 q1)
                                                   (Tropic.Mag.twoMark q4 (v G)) :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 3 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 (|x|) 15 rfl rfl) q1 q9 _
                                                   (Tropic.Mag.plus _ _ _ _ q14 _ q15) q16 :); (Tropic.Mag.finish _ _ q17 :) :); have q37 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q13 0 x 15 rfl rfl) q18 :);
                                                   have q41 := (fun (q32 : ¬Tropic.Cmp q4 q5 |x| q12) => have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 2 q12 15 rfl rfl) q32 :);
                                                   have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q37 (Tropic.Pack.spot (Nat.pow 15 2)) q38 :); (Tropic.Lin.finish q4 q13 false (|x|) false
                                                   (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q13 1 (|x|) 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 0 (@Tropic.checked q4 q13 _ 15 rfl rfl) (Tropic.Step.cmp_z q4 (v G)
                                                   (|x|) q7 q1) :) :); have q43 := (fun (q31 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 |x| x)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.cmp_z q4 (v G)
                                                   (|x|) q7 q1) (Tropic.Op.maxComp q4 x q11 q31) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q49 := (fun (q46 : Tropic.Good q4 true true q12) =>
                                                   have q47 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q4 x q11) q46 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.cmp_z q4 (v G) (|x|) q7 q1) q47 :) :);
                                                   have q51 := (fun (q19 : ¬Tropic.Promo q4 true q12 x) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 x 15 rfl rfl) q19 :);
                                                   have q30 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q29 2 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q22 q44) :); (Tropic.Lin.finish q4 q13 true q12 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q4 q13 2 q12 15 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 15 1))))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q45) 0 (@Tropic.checked q4 q13 _ 15 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_cmp _ _ _ _
                                                   (Classical.byContradiction q51) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.cmp_z q4 (v G) (|x|) q7 q1) :);
                                                   have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 (|x|) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q12 15 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_z q4
                                                   (v G) (|x|) q7 q1) (Tropic.Mag.rootMark q4 q5) :); have q55 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q13 2 q12 15 rfl rfl) _ _
                                                   (Tropic.spot_intro q4 q13 0 x 15 rfl rfl) q52 q53 (Tropic.Mag.rootMark q4 q5) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 x 15 rfl rfl) _ _
                                                   (Tropic.spot_intro q4 q13 1 (|x|) 15 rfl rfl) q18 (Tropic.Step.cmp_link _ q5 _ _ q52 q53) _ (Tropic.Mag.plus _ _ _ _ q54 _ q55) q56 :); (Tropic.Mag.finish _ _ q57 :)
                                                 exact Classical.byContradiction q58)
theorem Mod.add (h : G.Mod x) (j : G.Mod y) : G.Mod (x+y) := by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                 let q5 := Tropic.Step.one q4
                                                                 have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                 let q9 := Tropic.Step.two q4
                                                                 have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x + y) (Tropic.fork q4 2 (fun h => y) fun h =>
                                                                   x) }) 3 x 7 rfl rfl
                                                                 have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x + y) (Tropic.fork q4 2 (fun h => y) fun h =>
                                                                   x) }) 2 y 7 rfl rfl
                                                                 have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x + y) (Tropic.fork q4 2 (fun h => y) fun h => x) }) 1
                                                                   (x + y) 7 rfl rfl
                                                                 have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (@Eq.refl (Obj.El (fixed ℝ)) (x + y))
                                                                 have q14 := Tropic.Lin.ofZero _ _ false (x + y) _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                                 have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x + y) (Tropic.fork q4 2 (fun h => y) fun h =>
                                                                   x) }) 0 q5 7 rfl rfl
                                                                 have q26 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x + y) (Tropic.fork q4 2 (fun h => y) fun h => x) })
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 7 1)))))) 7 rfl rfl
                                                                 have q28 := fun (q1 : ¬Mod G (x + y)) => have q18 := (fun (q15 : Tropic.Cmp q4 q9 (x + y) x) => have q16 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ x _ q10 q5 _
                                                                   (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) h (@Tropic.Step.cmp_link q4 q9 _ x q15 (@Tropic.Step.cmp_z q4 _ _ q5 q1)) (@Tropic.Mag.rootMark q4 _)) _
                                                                   (@Tropic.Mag.weak q4 _ _ q9 _ _ q12 x _ q10 q15 (@Tropic.Step.cmp_z q4 _ _ q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q12 q1 q7 _ q16 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q17 :) :); have q21 := (fun
                                                                   (q8 : ¬Tropic.Cmp q4 q9 (x + y) y) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q18)
                                                                   (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q8) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _
                                                                   (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (v G) (x + y) q5 q1) :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                                                                   (Classical.byContradiction q21) (Tropic.Step.cmp_z q4 (v G) (x + y) q5 q1) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q23 j q22 (Tropic.Mag.rootMark q4 (v G)) :);
                                                                   have q25 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.weak q4 _ _ q9 _ _ q12 y _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q4 (v G) (x + y) q5 q1)
                                                                   (@Tropic.Mag.twoMark q4 _)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q12 q1 q7 _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :)
                                                                 exact Classical.byContradiction q28)
theorem Mod.sub (h : G.Mod x) (j : G.Mod y) : G.Mod (x-y) := by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                 let q5 := Tropic.Step.one q4
                                                                 have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                 let q9 := Tropic.Step.two q4
                                                                 have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x - y) (Tropic.fork q4 2 (fun h => y) fun h => x) }) 1
                                                                   (x - y) 7 rfl rfl
                                                                 have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x - y) (Tropic.fork q4 2 (fun h => y) fun h =>
                                                                   x) }) 2 y 7 rfl rfl
                                                                 have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x - y) (Tropic.fork q4 2 (fun h => y) fun h =>
                                                                   x) }) 3 x 7 rfl rfl
                                                                 have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q4 x y)
                                                                 have q14 := Tropic.Lin.ofZero _ _ false (x - y) _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                                 have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x - y) (Tropic.fork q4 2 (fun h => y) fun h =>
                                                                   x) }) 0 q5 7 rfl rfl
                                                                 have q26 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x - y) (Tropic.fork q4 2 (fun h => y) fun h => x) })
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 7 1)))))) 7 rfl rfl
                                                                 have q28 := fun (q1 : ¬Mod G (x - y)) => have q18 := (fun (q15 : Tropic.Cmp q4 q9 (x - y) x) => have q16 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ x _ q12 q5 _
                                                                   (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) h (@Tropic.Step.cmp_link q4 q9 _ x q15 (@Tropic.Step.cmp_z q4 _ _ q5 q1)) (@Tropic.Mag.rootMark q4 _)) _
                                                                   (@Tropic.Mag.weak q4 _ _ q9 _ _ q10 x _ q12 q15 (@Tropic.Step.cmp_z q4 _ _ q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q10 q1 q7 _ q16 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q17 :) :); have q21 := (fun
                                                                   (q8 : ¬Tropic.Cmp q4 q9 (x - y) y) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
                                                                   (Tropic.Lin.ofSmall _ _ false _ true _ _ q12 q18) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q8) :); (Tropic.Lin.finish _ _ _ _ true _
                                                                   (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (v G) (x - y) q5 q1) :) :);
                                                                   have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z q4 (v G) (x - y) q5 q1) :);
                                                                   have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q23 j q22 (Tropic.Mag.rootMark q4 (v G)) :); have q25 := (Tropic.Mag.plus _ _ _ _ q24 _
                                                                   (@Tropic.Mag.weak q4 _ _ q9 _ _ q10 y _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q4 (v G) (x - y) q5 q1) (@Tropic.Mag.twoMark q4 _)) :);
                                                                   have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q10 q1 q7 _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :)
                                                                 exact Classical.byContradiction q28)
theorem Mod.max (h : G.Mod x) (j : G.Mod y) : G.Mod (max x y) := by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := Max.max x y
                                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                     let q6 := Tropic.Step.two q5
                                                                     let q8 := Tropic.Step.one q5
                                                                     have q10 := fun (q7 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                                                     let q12 := Tropic.Op.sub q5 q2 y
                                                                     let q13 := Tropic.Op.sub q5 q2 x
                                                                     let q14 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => y) (Tropic.fork q5 1 (fun h => q2) fun h => q12)) (Tropic.fork q5 3
                                                                       (fun h => q8) (Tropic.fork q5 4 (fun h => q13) fun h => x)) }
                                                                     have q17 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                                     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 x)
                                                                     have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) y _
                                                                       (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 y)))
                                                                     have q25 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) y _
                                                                       (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 y)))
                                                                     have q56 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                                     have q58 := fun (q1 : ¬Mod G q2) => have q19 := (fun (q3 : Tropic.Cmp q5 q6 q2 y) => have q11 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (v G) q2 q8 q1) :);
                                                                       have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) j q11 (Tropic.Mag.rootMark q5
                                                                       (v G)) :); have q16 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q3 (Tropic.Step.cmp_z q5
                                                                       (v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (v G)) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q15 _ q16) q17 :); (Tropic.Mag.finish _ _ q18 :) :);
                                                                       have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q19 :); have q31 := (fun (q24 : ¬Tropic.Cmp q5 q6 q2 q12) =>
                                                                       have q27 := (Tropic.Lin.ofSmall q5 q14 false q2 false q12 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q24 :);
                                                                       have q28 := (Tropic.Lin.plus q5 q14 false q2 (Tropic.Pack.spot (Nat.pow 11 0)) q26 (Tropic.Pack.spot (Nat.pow 11 2)) q27 :); have q29 := (Tropic.Lin.plus q5 q14 false q2
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 11 1))))) q25 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 2))) q28 :); (Tropic.Lin.finish _ _ _ _ false _
                                                                       (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ q29 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) (Tropic.Step.cmp_z q5 (v G) q2 q8 q1) :) :);
                                                                       have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (v G) q2 q8 q1) :); have q37 := (fun
                                                                       (q23 : Tropic.Promo q5 true q12 x) => have q33 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) q32 :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) h q33 (Tropic.Mag.rootMark q5 (v G)) :);
                                                                       have q35 := (Tropic.Mag.plus _ _ _ _ q34 _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q6 q2 _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q12 _
                                                                       (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (v G))) _
                                                                       (@Tropic.Mag.weak q5 q14 _ q6 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) x _ (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) q32
                                                                       (Tropic.Mag.twoMark q5 (v G)))) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q1 q10 _ q35 (@Tropic.checked q5 q14 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :);
                                                                       have q38 := (Tropic.Lin.ofNotPromo q5 q14 q12 true x (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) q37 :);
                                                                       have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q38 :); have q43 := (fun
                                                                       (q41 : ¬Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (v G) q2 q8 q1)
                                                                       (Tropic.Op.maxComp q5 x y q41) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood q5 q14 true q12 true q13
                                                                       (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) q44 :); have q50 := (fun (q47 : Tropic.Good q5 true true q12) =>
                                                                       have q48 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q5 x y) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z q5
                                                                       (v G) q2 q8 q1) q48 :) :); have q52 := (fun (q20 : ¬Tropic.Promo q5 false q12 y) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                       (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q20 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 0)) q40 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 11 4))) q45 :); (Tropic.Lin.finish q5 q14 true q12 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q46) 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) q50 :) :);
                                                                       have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (v G) q2 q8 q1) (Tropic.Mag.rootMark q5 q6) :);
                                                                       have q55 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q53 q32
                                                                       (Tropic.Mag.rootMark q5 q6) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q19
                                                                       (Tropic.Step.cmp_link _ q6 _ _ q53 q32) _ (Tropic.Mag.plus _ _ _ _ q54 _ q55) q56 :); (Tropic.Mag.finish _ _ q57 :)
                                                                     exact Classical.byContradiction q58)
theorem Mod.min (h : G.Mod x) (j : G.Mod y) : G.Mod (min x y) := by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := Min.min x y
                                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                     let q6 := Tropic.Step.two q5
                                                                     let q8 := Tropic.Step.one q5
                                                                     have q10 := fun (q7 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                                                     let q12 := Tropic.Op.sub q5 y q2
                                                                     let q13 := Tropic.Op.sub q5 x q2
                                                                     let q14 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => y) (Tropic.fork q5 1 (fun h => q2) fun h => q12)) (Tropic.fork q5 3
                                                                       (fun h => q8) (Tropic.fork q5 4 (fun h => q13) fun h => x)) }
                                                                     have q17 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                                     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) (Tropic.Op.subRow q5 x q2)
                                                                     have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q2 _
                                                                       (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) y _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) (@Tropic.Op.subRow q5 y q2)))
                                                                     have q25 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q2 _
                                                                       (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) y _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) (@Tropic.Op.subRow q5 y q2)))
                                                                     have q56 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                                     have q58 := fun (q1 : ¬Mod G q2) => have q19 := (fun (q3 : Tropic.Cmp q5 q6 q2 y) => have q11 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (v G) q2 q8 q1) :);
                                                                       have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) j q11 (Tropic.Mag.rootMark q5
                                                                       (v G)) :); have q16 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q3 (Tropic.Step.cmp_z q5
                                                                       (v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (v G)) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q15 _ q16) q17 :); (Tropic.Mag.finish _ _ q18 :) :);
                                                                       have q26 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q19 :); have q31 := (fun (q24 : ¬Tropic.Cmp q5 q6 q2 q12) =>
                                                                       have q27 := (Tropic.Lin.ofSmall q5 q14 false q2 false q12 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q24 :);
                                                                       have q28 := (Tropic.Lin.plus q5 q14 false q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q26 (Tropic.Pack.spot (Nat.pow 11 2)) q27 :);
                                                                       have q29 := (Tropic.Lin.plus q5 q14 false q2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q25 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot
                                                                       (Nat.pow 11 2))) q28 :); (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ q29 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) (Tropic.Step.cmp_z q5
                                                                       (v G) q2 q8 q1) :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (v G) q2 q8 q1) :); have q37 := (fun
                                                                       (q23 : Tropic.Promo q5 false q12 x) => have q33 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) q32 :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) h q33 (Tropic.Mag.rootMark q5 (v G)) :);
                                                                       have q35 := (Tropic.Mag.plus _ _ _ _ q34 _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q6 q2 _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q12 _
                                                                       (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (v G))) _
                                                                       (@Tropic.Mag.weak q5 q14 _ q6 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) x _ (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) q32
                                                                       (Tropic.Mag.twoMark q5 (v G)))) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q1 q10 _ q35 (@Tropic.checked q5 q14 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :);
                                                                       have q38 := (Tropic.Lin.ofNotPromo q5 q14 q12 false x (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) q37 :);
                                                                       have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q22) (Tropic.Pack.spot (Nat.pow 11 5)) q38 :); have q43 := (fun
                                                                       (q41 : ¬Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (v G) q2 q8 q1)
                                                                       (Tropic.Op.minComp q5 x y q41) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood q5 q14 true q12 true q13
                                                                       (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) q44 :); have q50 := (fun (q47 : Tropic.Good q5 true true q12) =>
                                                                       have q48 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q5 x y) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z q5
                                                                       (v G) q2 q8 q1) q48 :) :); have q52 := (fun (q20 : ¬Tropic.Promo q5 true q12 y) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                       (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q20 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q40 (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 11 4))) q45 :); (Tropic.Lin.finish q5 q14 true q12 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl)
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                                                       (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q46) 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) q50 :) :);
                                                                       have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (v G) q2 q8 q1) (Tropic.Mag.rootMark q5 q6) :);
                                                                       have q55 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q53 q32
                                                                       (Tropic.Mag.rootMark q5 q6) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q19
                                                                       (Tropic.Step.cmp_link _ q6 _ _ q53 q32) _ (Tropic.Mag.plus _ _ _ _ q54 _ q55) q56 :); (Tropic.Mag.finish _ _ q57 :)
                                                                     exact Classical.byContradiction q58)

theorem tiny_zero (G : Scale) : G.Tiny 0 := by (set_option backward.isDefEq.respectTransparency false in
                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                let q5 := Tropic.Step.one q4
                                                have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                                have q11 := fun (q1 : ¬Tiny G 0) => have q6 := (fun (q2 : ¬Tropic.Cmp q4 (v G) q5 (Tropic.Step.zero q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :);
                                                  (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q6) q9 rfl :)
                                                exact Classical.byContradiction q11)
theorem Tiny.neg (h : G.Tiny x) : G.Tiny (-x) := by (set_option backward.isDefEq.respectTransparency false in
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => -x) fun h =>
                                                       Tropic.Step.zero q4) }) 2 (-x) 7 rfl rfl
                                                     have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => -x) fun h =>
                                                       Tropic.Step.zero q4) }) 0 x 7 rfl rfl
                                                     have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => -x) fun h =>
                                                       Tropic.Step.zero q4) }) 3 (Tropic.Step.zero q4) 7 rfl rfl
                                                     have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.negRow q4 x)
                                                     have q9 := Tropic.Lin.ofZero _ _ false (-x) _ (Tropic.Lin.rzNeg _ _ _ q8)
                                                     have q13 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) x) (Iff.refl (¬Grow (v G) 1 x)) h
                                                     have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => -x) fun h =>
                                                       Tropic.Step.zero q4) }) 1 (Tropic.Step.one q4) 7 rfl rfl
                                                     have q20 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => -x) fun h =>
                                                       Tropic.Step.zero q4) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 7 2)))))) 7 rfl rfl
                                                     have q22 := fun (q1 : ¬Tiny G (-x)) => have q12 := (fun (q11 : ¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) (-x)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :);
                                                       have q14 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q13) :); have q16 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (-x) x) =>
                                                       have q10 := (Tropic.Lin.plus q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => -x) fun h =>
                                                       Tropic.Step.zero q4) }) false (-x) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ false (-x) true _ _ q7 rfl) (Tropic.Pack.spot (Nat.pow 7 0))
                                                       (Tropic.Lin.ofSmall _ _ false _ false _ _ q6 q2) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q9 _ q10) 0
                                                       (@Tropic.checked q4 _ _ 7 rfl rfl) q14 :) :); have q17 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q14 :); have q19 := (Tropic.Mag.plus _ _ _ _
                                                       (@Tropic.Mag.weak q4 _ _ _ _ _ q18 _ _ q5 (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ _ _ _ q5 x _ q6
                                                       (Classical.byContradiction q16) q14 (@Tropic.Mag.twoMark q4 _)) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q18 q13 q17 _ q19 q20 :); (Tropic.Mag.finish _ _ q21 :)
                                                     exact Classical.byContradiction q22)
theorem Tiny.abs (h : G.Tiny x) : G.Tiny |x| := by (set_option backward.isDefEq.respectTransparency false in
                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                    let q5 := Tropic.Step.two q4
                                                    have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) x) (Iff.refl (¬Grow (v G) 1 x)) h
                                                    let q10 := Tropic.Op.neg q4 x
                                                    let q11 := Tropic.Op.sub q4 |x| q10
                                                    let q12 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => x) (Tropic.fork q4 1 (fun h => |x|) fun h => q11)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                                      (fun h => Tropic.Step.one q4) fun h => q10) (Tropic.fork q4 5 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |x| x)) }
                                                    have q13 := Tropic.spot_intro q4 q12 3 (Tropic.Step.one q4) 15 rfl rfl
                                                    have q16 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                                                    have q20 := Tropic.spot_intro q4 q12 5 (Tropic.Step.zero q4) 15 rfl rfl
                                                    have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 4 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 x 15 rfl rfl) _ _ q20 (Tropic.Op.negRow q4 x)
                                                    have q22 := Tropic.spot_intro q4 q12 6 (Tropic.Op.sub q4 |x| x) 15 rfl rfl
                                                    have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q4 q12 0 x 15 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 (|x|) 15 rfl rfl) (Tropic.Op.subRow q4 (|x|) x)
                                                    have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q11 _ (Tropic.spot_intro q4 q12 2 q11 15 rfl rfl) q10 _
                                                      (Tropic.spot_intro q4 q12 4 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 (|x|) 15 rfl rfl) (@Tropic.Op.subRow q4 _ q10)))
                                                    have q25 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q24)
                                                    have q26 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                                    have q27 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q20 (Tropic.Step.of_zero _ _ false q26)
                                                    have q28 := Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.spot (Nat.pow 15 5)) q27
                                                    have q33 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q11 _ (Tropic.spot_intro q4 q12 2 q11 15 rfl rfl) q10 _
                                                      (Tropic.spot_intro q4 q12 4 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 (|x|) 15 rfl rfl) (@Tropic.Op.subRow q4 _ q10)))
                                                    have q34 := Tropic.Lin.ofZero q4 q12 false (|x|) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 4)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) q33
                                                    have q35 := Tropic.Lin.ofGood q4 q12 false (|x|) false (Tropic.Step.zero q4) (Tropic.Pack.spot (Nat.pow 15 5)) q20 q26
                                                    have q36 := Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.spot (Nat.pow 15 5)) q35
                                                    have q56 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                    have q58 := fun (q1 : ¬Tiny G |x|) => have q7 := (fun (q6 : ¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) |x|) => q1 (@Iff.mpr _ _ (@Iff.refl _) q6) :);
                                                      have q9 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q8) :); have q14 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q12 1
                                                      (|x|) 15 rfl rfl) (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rootMark q4 (v G)) :); have q18 := (fun (q2 : Tropic.Cmp q4 q5 |x| x) =>
                                                      have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 (|x|) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 x 15 rfl rfl) q2 q9 (Tropic.Mag.twoMark q4 (v G)) :);
                                                      have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 x 15 rfl rfl) _ _ q13 q8 (Tropic.Step.cmp_link _ _ _ _ q2 q9) _ (Tropic.Mag.plus _ _ _ _ q14 _ q15) q16 :);
                                                      (Tropic.Mag.finish _ _ q17 :) :); have q37 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q12 0 x 15 rfl rfl) q18 :); have q41 := (fun
                                                      (q32 : ¬Tropic.Cmp q4 q5 |x| q11) => have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q12 2 q11 15 rfl rfl) q32 :); have q39 := (Tropic.Lin.plus _ _ _ _
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q37 (Tropic.Pack.spot (Nat.pow 15 2)) q38 :); (Tropic.Lin.finish q4 q12 false (|x|) false (Tropic.Pack.spot (Nat.pow 15 1))
                                                      (Tropic.spot_intro q4 q12 1 (|x|) 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                                                      (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                                                      (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 15 0))) (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 0 (@Tropic.checked q4 q12 _ 15 rfl rfl) q9 :) :); have q43 := (fun
                                                      (q31 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 |x| x)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q9 (Tropic.Op.maxComp q4 x q10 q31) :);
                                                      have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q49 := (fun (q46 : Tropic.Good q4 true true q11) => have q47 := (Tropic.Step.sign_zero _ q11
                                                      (Tropic.Op.maxY q4 x q10) q46 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q9 q47 :) :); have q51 := (fun (q19 : ¬Tropic.Promo q4 true q11 x) =>
                                                      have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 x 15 rfl rfl) q19 :); have q30 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 15 0))) q29 2 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q22 q44) :);
                                                      (Tropic.Lin.finish q4 q12 true q11 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q4 q12 2 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) (Tropic.Pack.spot
                                                      (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))
                                                      (Tropic.Lin.plus _ _ _ _ _ q28 _ q45) 0 (@Tropic.checked q4 q12 _ 15 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51) :);
                                                      have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q9 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 (|x|) 15 rfl rfl) _ _
                                                      (Tropic.spot_intro q4 q12 2 q11 15 rfl rfl) (Classical.byContradiction q41) q9 (Tropic.Mag.rootMark q4 q5) :); have q55 := (Tropic.Mag.weak _ _ _ q5 _ _
                                                      (Tropic.spot_intro q4 q12 2 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 x 15 rfl rfl) q52 q53 (Tropic.Mag.rootMark q4 q5) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                      (Tropic.spot_intro q4 q12 0 x 15 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 (|x|) 15 rfl rfl) q18 (Tropic.Step.cmp_link _ q5 _ _ q52 q53) _ (Tropic.Mag.plus _ _ _ _ q54 _ q55) q56 :);
                                                      (Tropic.Mag.finish _ _ q57 :)
                                                    exact Classical.byContradiction q58)
theorem Tiny.add (h : G.Tiny x) (j : G.Tiny y) : G.Tiny (x+y) := by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                     let q5 := Tropic.Step.two q4
                                                                     have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => x + y)
                                                                       fun h => x) }) 3 x 7 rfl rfl
                                                                     have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => x + y)
                                                                       fun h => x) }) 0 y 7 rfl rfl
                                                                     have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => x + y)
                                                                       fun h => x) }) 2 (x + y) 7 rfl rfl
                                                                     have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (@Eq.refl (Obj.El (fixed ℝ)) (x + y))
                                                                     have q10 := Tropic.Lin.ofZero _ _ false (x + y) _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                                     have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) y) (Iff.refl (¬Grow (v G) 1 y)) j
                                                                     have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => x + y)
                                                                       fun h => x) }) 1 (Tropic.Step.one q4) 7 rfl rfl
                                                                     have q24 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => x + y) fun h =>
                                                                       x) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                                     have q26 := fun (q1 : ¬Tiny G (x + y)) => have q13 := (fun (q12 : ¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) (x + y)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :);
                                                                       have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) :); have q17 := (fun (q11 : Tropic.Cmp q4 q5 (x + y) x) =>
                                                                       have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ _ _ _ q11 q15) _
                                                                       (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ _ q8 (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                       (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 _ _ q8 x _ q6 q11 q15 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ q16 :) :); have q20 := (fun (q2 : ¬Tropic.Cmp q4 q5 (x + y) y) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
                                                                       (Tropic.Lin.ofSmall _ _ false _ false _ _ q6 q17) (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q7 q2) :);
                                                                       (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q10 _ q18) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q15 :) :);
                                                                       have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q15 :); have q23 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q22 _ _ q8
                                                                       (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 _ _ q8 y _ q7
                                                                       (Classical.byContradiction q20) q15 (@Tropic.Mag.twoMark q4 _)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q22 q14 q21 _ q23 q24 :);
                                                                       (Tropic.Mag.finish _ _ q25 :)
                                                                     exact Classical.byContradiction q26)
theorem Tiny.sub (h : G.Tiny x) (j : G.Tiny y) : G.Tiny (x-y) := by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                     let q5 := Tropic.Step.two q4
                                                                     have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => x - y)
                                                                       fun h => x) }) 2 (x - y) 7 rfl rfl
                                                                     have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => x - y)
                                                                       fun h => x) }) 0 y 7 rfl rfl
                                                                     have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => x - y)
                                                                       fun h => x) }) 3 x 7 rfl rfl
                                                                     have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q4 x y)
                                                                     have q10 := Tropic.Lin.ofZero _ _ false (x - y) _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                                     have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) y) (Iff.refl (¬Grow (v G) 1 y)) j
                                                                     have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => x - y)
                                                                       fun h => x) }) 1 (Tropic.Step.one q4) 7 rfl rfl
                                                                     have q24 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => x - y) fun h =>
                                                                       x) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                                     have q26 := fun (q1 : ¬Tiny G (x - y)) => have q13 := (fun (q12 : ¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) (x - y)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :);
                                                                       have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) :); have q17 := (fun (q11 : Tropic.Cmp q4 q5 (x - y) x) =>
                                                                       have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ _ _ _ q11 q15) _
                                                                       (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ _ q6 (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                       (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 _ _ q6 x _ q8 q11 q15 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ q16 :) :); have q20 := (fun (q2 : ¬Tropic.Cmp q4 q5 (x - y) y) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q8 q17) (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q7 q2) :);
                                                                       (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q10 _ q18) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q15 :) :);
                                                                       have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q15 :); have q23 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q22 _ _ q6
                                                                       (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 _ _ q6 y _ q7
                                                                       (Classical.byContradiction q20) q15 (@Tropic.Mag.twoMark q4 _)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q22 q14 q21 _ q23 q24 :);
                                                                       (Tropic.Mag.finish _ _ q25 :)
                                                                     exact Classical.byContradiction q26)
theorem Tiny.max (h : G.Tiny x) (j : G.Tiny y) : G.Tiny (max x y) := by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 := Max.max x y
                                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                         let q6 := Tropic.Step.two q5
                                                                         let q8 := Tropic.Step.one q5
                                                                         have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (v G) q8 y) (Iff.refl (¬Grow (v G) 1 y)) j
                                                                         let q12 := Tropic.Op.sub q5 q2 y
                                                                         let q13 := Tropic.Op.sub q5 q2 x
                                                                         let q14 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => y) (Tropic.fork q5 1 (fun h => q2) fun h => q12)) (Tropic.fork q5 3
                                                                           (fun h => q8) (Tropic.fork q5 4 (fun h => q13) fun h => x)) }
                                                                         have q17 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                                         have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) _ _
                                                                           (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 x)
                                                                         have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) y _
                                                                           (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 y)))
                                                                         have q25 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) y _
                                                                           (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 y)))
                                                                         have q54 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                                         have q56 := fun (q1 : ¬Tiny G q2) => have q9 := (fun (q7 : ¬Tropic.Cmp q5 (v G) q8 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q7) :);
                                                                           have q11 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q9) (Tropic.Step.cmp_z _ _ _ _ q10) :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) (Classical.byContradiction q9) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                           (Tropic.Mag.rootMark q5 (v G)) :); have q19 := (fun (q3 : Tropic.Cmp q5 q6 q2 y) => have q16 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q3 q11 (Tropic.Mag.twoMark q5 (v G)) :);
                                                                           have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) q10
                                                                           (Tropic.Step.cmp_link _ _ _ _ q3 q11) _ (Tropic.Mag.plus _ _ _ _ q15 _ q16) q17 :); (Tropic.Mag.finish _ _ q18 :) :);
                                                                           have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q19 :); have q31 := (fun (q24 : ¬Tropic.Cmp q5 q6 q2 q12) =>
                                                                           have q27 := (Tropic.Lin.ofSmall q5 q14 false q2 false q12 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q24 :);
                                                                           have q28 := (Tropic.Lin.plus q5 q14 false q2 (Tropic.Pack.spot (Nat.pow 11 0)) q26 (Tropic.Pack.spot (Nat.pow 11 2)) q27 :);
                                                                           have q29 := (Tropic.Lin.plus q5 q14 false q2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                                                           (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) q25 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                                                           (Nat.pow 11 2))) q28 :); (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ q29 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) q11 :) :);
                                                                           have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q11 :); have q35 := (fun (q23 : Tropic.Promo q5 true q12 x) =>
                                                                           have q33 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) q32 :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q33 _ (@Tropic.Mag.plus q5 q14 _ _ q15 _
                                                                           (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q6 q2 _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl)
                                                                           (Classical.byContradiction q31) q11 (Tropic.Mag.twoMark q5 (v G))) _ (@Tropic.Mag.weak q5 q14 _ q6 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) x _
                                                                           (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) q32 (Tropic.Mag.twoMark q5 (v G))))) (@Tropic.checked q5 q14 _ 11 rfl rfl) :);
                                                                           (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofNotPromo q5 q14 q12 true x (Tropic.Pack.spot (Nat.pow 11 5))
                                                                           (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 11 5))) q36 :); have q41 := (fun (q39 : ¬Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q11
                                                                           (Tropic.Op.maxComp q5 x y q39) :); have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :);
                                                                           have q43 := (Tropic.Lin.ofGood q5 q14 true q12 true q13 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) q42 :); have q48 := (fun
                                                                           (q45 : Tropic.Good q5 true true q12) => have q46 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q5 x y) q45 :); (Tropic.Step.cmp_link _ _ _ _
                                                                           (Classical.byContradiction q31) q11 q46 :) :); have q50 := (fun (q20 : ¬Tropic.Promo q5 false q12 y) => have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q20 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 0)) q38 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 11 4))) q43 :); (Tropic.Lin.finish q5 q14 true q12 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0)))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q44) 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) q48 :) :);
                                                                           have q51 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) (Classical.byContradiction q31) q11 (Tropic.Mag.rootMark q5 q6) :);
                                                                           have q53 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q51 q32
                                                                           (Tropic.Mag.rootMark q5 q6) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) _ _
                                                                           (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q19 (Tropic.Step.cmp_link _ q6 _ _ q51 q32) _ (Tropic.Mag.plus _ _ _ _ q52 _ q53) q54 :); (Tropic.Mag.finish _ _ q55 :)
                                                                         exact Classical.byContradiction q56)
theorem Tiny.min (h : G.Tiny x) (j : G.Tiny y) : G.Tiny (min x y) := by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 := Min.min x y
                                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                         let q6 := Tropic.Step.two q5
                                                                         let q8 := Tropic.Step.one q5
                                                                         have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (v G) q8 y) (Iff.refl (¬Grow (v G) 1 y)) j
                                                                         let q12 := Tropic.Op.sub q5 y q2
                                                                         let q13 := Tropic.Op.sub q5 x q2
                                                                         let q14 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => y) (Tropic.fork q5 1 (fun h => q2) fun h => q12)) (Tropic.fork q5 3
                                                                           (fun h => q8) (Tropic.fork q5 4 (fun h => q13) fun h => x)) }
                                                                         have q17 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                                         have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _
                                                                           (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) (Tropic.Op.subRow q5 x q2)
                                                                         have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q2 _
                                                                           (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) y _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) (@Tropic.Op.subRow q5 y q2)))
                                                                         have q25 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q2 _
                                                                           (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) y _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) (@Tropic.Op.subRow q5 y q2)))
                                                                         have q54 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                                         have q56 := fun (q1 : ¬Tiny G q2) => have q9 := (fun (q7 : ¬Tropic.Cmp q5 (v G) q8 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q7) :);
                                                                           have q11 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q9) (Tropic.Step.cmp_z _ _ _ _ q10) :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) (Classical.byContradiction q9) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                           (Tropic.Mag.rootMark q5 (v G)) :); have q19 := (fun (q3 : Tropic.Cmp q5 q6 q2 y) => have q16 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q3 q11 (Tropic.Mag.twoMark q5 (v G)) :);
                                                                           have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) q10
                                                                           (Tropic.Step.cmp_link _ _ _ _ q3 q11) _ (Tropic.Mag.plus _ _ _ _ q15 _ q16) q17 :); (Tropic.Mag.finish _ _ q18 :) :);
                                                                           have q26 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q19 :); have q31 := (fun (q24 : ¬Tropic.Cmp q5 q6 q2 q12) =>
                                                                           have q27 := (Tropic.Lin.ofSmall q5 q14 false q2 false q12 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q24 :);
                                                                           have q28 := (Tropic.Lin.plus q5 q14 false q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q26 (Tropic.Pack.spot (Nat.pow 11 2)) q27 :);
                                                                           have q29 := (Tropic.Lin.plus q5 q14 false q2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                                                           (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q25 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot
                                                                           (Nat.pow 11 2))) q28 :); (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ q29 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) q11 :) :);
                                                                           have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q11 :); have q35 := (fun (q23 : Tropic.Promo q5 false q12 x) =>
                                                                           have q33 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) q32 :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q8 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q33 _ (@Tropic.Mag.plus q5 q14 _ _ q15 _
                                                                           (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q6 q2 _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl)
                                                                           (Classical.byContradiction q31) q11 (Tropic.Mag.twoMark q5 (v G))) _ (@Tropic.Mag.weak q5 q14 _ q6 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) x _
                                                                           (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) q32 (Tropic.Mag.twoMark q5 (v G))))) (@Tropic.checked q5 q14 _ 11 rfl rfl) :);
                                                                           (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofNotPromo q5 q14 q12 false x (Tropic.Pack.spot (Nat.pow 11 5))
                                                                           (Tropic.spot_intro q5 q14 5 x 11 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q22) (Tropic.Pack.spot
                                                                           (Nat.pow 11 5)) q36 :); have q41 := (fun (q39 : ¬Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q11
                                                                           (Tropic.Op.minComp q5 x y q39) :); have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :);
                                                                           have q43 := (Tropic.Lin.ofGood q5 q14 true q12 true q13 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) q42 :); have q48 := (fun
                                                                           (q45 : Tropic.Good q5 true true q12) => have q46 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q5 x y) q45 :); (Tropic.Step.cmp_link _ _ _ _
                                                                           (Classical.byContradiction q31) q11 q46 :) :); have q50 := (fun (q20 : ¬Tropic.Promo q5 true q12 y) => have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q20 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q38 (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 11 4))) q43 :); (Tropic.Lin.finish q5 q14 true q12 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl)
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                                                           (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q44) 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) q48 :) :);
                                                                           have q51 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) (Classical.byContradiction q31) q11 (Tropic.Mag.rootMark q5 q6) :);
                                                                           have q53 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) q51 q32
                                                                           (Tropic.Mag.rootMark q5 q6) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 y 11 rfl rfl) _ _
                                                                           (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q19 (Tropic.Step.cmp_link _ q6 _ _ q51 q32) _ (Tropic.Mag.plus _ _ _ _ q52 _ q53) q54 :); (Tropic.Mag.finish _ _ q55 :)
                                                                         exact Classical.byContradiction q56)

theorem Mod.pow (h : G.Mod x) (n : ℕ) : G.Mod (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact mod_one G
  | succ n ih => rw [pow_succ]; exact ih.mul h

end Scale

theorem grow_std (x : ℝ) : std x ≼ 1 := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1:ℝ)<2)
  refine ⟨n, ?_⟩
  (suffices q0 : |x| ≤ max (Nat.cast 2) |Nat.cast 2| ^ n * |1| from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q2 := @internal_abs ℝ Real.linearOrder Real.instAddGroup (std x)
      let q6 := fixed ℝ
      have q11 := fun (q3 : ShelfModel.Stage) => have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q3 (std x) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (std x) _ q4 (@Transfer.Prog.models_empty q3) q5 :);
        have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q6 _ q7 (@Transfer.tr_std q3 Type ℝ) :); (Transfer.doneBase q3 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q3 Type ℝ) q9 :)
      have q12 := Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (std x) _ (fun i => x) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ x)
      have q13 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12
      have q14 := Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (|std x|) _ (fun i => |x|) q1 (Transfer.rep_rewrite _ _ _ q2 _ _ q13)
      have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q16 : (Hy ℝ) := max 2 |2|
      let q17 := q16 ^ n
      have q18 := @instMulHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul q17 (|1|)
      have q19 := @instNPowHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow n q16
      have q20 := @instMaxHy._proof_1 ℝ SemilatticeSup.toMax 2 (|2|)
      have q21 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 2)
      have q22 := Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 2 _ (fun i => Nat.cast 2) q1 q21
      have q23 := @internal_abs ℝ Real.linearOrder Real.instAddGroup 2
      have q31 := fun (q24 : ShelfModel.Stage) => have q29 := (fun (q25 : ShelfModel.Sample → ℝ) (q26 : @Rep q24 q6 (fun i => ℝ) 2 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 2 _ q25
        (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q6 _ q27 (@Transfer.tr_std q24 Type ℝ) :); (Transfer.doneBase q24 _ q28 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℝ) q29 :)
      have q32 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 2)
      have q33 := Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 2 _ (fun i => Nat.cast 2) q1 q32
      have q34 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q33
      have q35 := Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (|2|) _ (fun i => |Nat.cast 2|) q22 (Transfer.rep_rewrite _ _ _ q23 _ _ q34)
      have q36 := Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q16 _ (fun i => max (Nat.cast 2) |Nat.cast 2|) q1 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q35)
      have q37 := Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q17 _ (fun i => max (Nat.cast 2) |Nat.cast 2| ^ n) q1 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q36)
      have q38 := @internal_abs ℝ Real.linearOrder Real.instAddGroup 1
      have q46 := fun (q39 : ShelfModel.Stage) => have q44 := (fun (q40 : ShelfModel.Sample → ℝ) (q41 : @Rep q39 q6 (fun i => ℝ) 1 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 1 _ q40
        (@Transfer.Prog.models_empty q39) q41 :); have q43 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q6 _ q42 (@Transfer.tr_std q39 Type ℝ) :); (Transfer.doneBase q39 _ q43 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℝ) q44 :)
      have q47 := Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 1 _ (fun i => 1) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
      have q48 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q47
      have q49 := Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (|1|) _ (fun i => |1|) q37 (Transfer.rep_rewrite _ _ _ q38 _ _ q48)
      have q50 := Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q17 * |1|) _ (fun i => max (Nat.cast 2) |Nat.cast 2| ^ n * |1|) q14 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q49)
      have q51 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q50
      exact Transfer.finish _ _ q51 (fun (q52 : ShelfModel.Sample) => q0)))
  simpa using h.le

theorem trop_std (x : ℝ) :
    (std x ≼ 1) ∧ (std x = 0 ∨ (1 ≼ std x)) := by
  refine ⟨grow_std x, ?_⟩
  have t := grow_std x⁻¹
  rw [std_inv] at t
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.two q5
   have q10 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => std x) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => (std x)⁻¹) }) 1 (Tropic.Step.one q5) 9 rfl rfl
   have q11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q10)
   have q12 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q6 _ q11) 2
   have q17 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => std x) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => (std x)⁻¹) }) 0 (std x) 9 rfl rfl
   have q18 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => std x) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => (std x)⁻¹) }) 2 ((std x)⁻¹) 9 rfl rfl
   have q21 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => std x) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => (std x)⁻¹) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot
     (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
   have q23 := fun (q1 : ¬(std x = 0 ∨ Grow 2 1 (std x))) => have q7 := (fun (q3 : Tropic.Cmp q5 q6 (Tropic.Step.one q5) (std x)) => q1 (@Or.inr (std x = 0) (Grow 2 1 (std x)) q3) :); have q9 := (fun (q8 : Tropic.Good q5 false false
     (std x)) => q1 (@Or.inl (std x = 0) (Grow 2 1 (std x)) q8) :); have q15 := (fun (q13 : Tropic.Good q5 false false (std x)⁻¹) => have q14 := (@Or.inl (std x = 0) (Grow 2 1 (std x)) (@Iff.mp _ _
     (@Tropic.Step.inv_good q5 _ _ rfl _ _) q13) :); (q1 q14 :) :); have q16 := (Tropic.Mag.weak _ _ _ q6 _ _ (@Tropic.spot_intro q5 _ 2 _ 9 rfl rfl) _ _ q10 t q15 (Tropic.Mag.rootMark q5 q6) :);
     have q19 := (Tropic.Mag.ofInv _ _ _ _ q17 _ _ q18 (@Eq.refl (Hy ℝ) ((std x)⁻¹)) q9 :); have q20 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q6 _ q19) _ q16 :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q10 q7 q9 _
     (Tropic.Mag.plus _ _ _ _ q12 _ q20) q21 :); (Tropic.Mag.finish _ _ q22 :)
   exact Classical.byContradiction q23)

theorem Scale.mod_std (G : Scale) (x : ℝ) : G.Mod (std x) := by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                 let q4 := Tropic.Step.one q3
                                                                 have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q4) fun h => std x }) 0 q4 5 rfl rfl
                                                                 have q7 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q4) fun h => std x }) 1 (std x) 5 rfl rfl
                                                                 have q9 := Tropic.checked q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q4) fun h => std x }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                                 have q11 := fun (q1 : ¬Mod G (std x)) => have q5 := (Tropic.Step.cmp_link q3 (Tropic.Step.two q3) (std x) q4 (@And.left _ _ (@trop_std x)) (Tropic.Step.cmp_z q3 (v G)
                                                                   (std x) q4 q1) :); have q8 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q7 _ _ q6 (@And.left _ _ (@trop_std x)) (Tropic.Step.cmp_z q3 (v G) (std x) q4 q1)
                                                                   (Tropic.Mag.twoMark q3 (v G)) :); have q10 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q7 q1 q5 _ q8 q9 :); (Tropic.Mag.finish _ _ q10 :)
                                                                 exact Classical.byContradiction q11)

theorem trop_hsqrt (x : ℝˢ) :
    0 ≤ hsqrt x ∧ (hsqrt x)^2 = max x 0 := by
  (suffices q0 : ∀ (x : ℝ), 0 ≤ √x ∧ √x ^ 2 = max x 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (hsqrt x)
      have q18 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q16 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hsqrt._proof_1 x) _ q5 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsqrt x) _ (fun i => √(q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ (hsqrt x) _ (fun i => √(q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q5 (@Transfer.tr_std q1 ℝ 0) :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax x 0) _ q11 :); have q13 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q10) q12 :); have q15 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ q8 q13) (fun (q14 : ShelfModel.Sample) => q0 (q2 q14)) :); (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q16 :)
      exact Transfer.doneClose _ _ q18); clear x; intro x)
  exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt'⟩

theorem trop_hnatCast (n : ℕˢ) :
    0 ≤ (n:ℝˢ) := by (suffices q0 : ∀ (x2 : ℕ), @LE.le ℝ _ 0 (Nat.cast x2) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q11 := (fun
                           (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                           (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _
                           (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                         exact Transfer.doneClose _ _ q13); clear n; intro n); exact Nat.cast_nonneg _

theorem testable_iff_card (I : Obj) [HFinite I] :
    Testable I ↔ (hcard I : ℝˢ) ≼ₐ[horizonH] 1 := by
  have z : (hcard I : ℝˢ) ≼ₐ[horizonH] 1 ↔ ∃ n : ℕ, underN horizonN (hcard I) n := by
    unfold Grow
    rw [abs_of_pos horizon_inf.1, max_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                    have q4 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 horizonH)
                                                      fun h => horizonH) }) 0 2 11 rfl rfl
                                                    have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 horizonH)
                                                      fun h => horizonH) }) 1 (Tropic.Step.one q3) 11 rfl rfl
                                                    have q6 := Tropic.Lin.rscale _ _ _ _ q4 _ _ q5 _ _ (Tropic.Op.castRow q3 2)
                                                    have q7 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q4 (@Tropic.Op.subRow q3 _ _))
                                                    have q8 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q6) _ q7
                                                    have q9 := Tropic.Lin.ofSmall _ _ true _ true _ _ q5 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ horizon_inf))
                                                    have q10 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q9 2
                                                    have q14 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 horizonH)
                                                      fun h => horizonH) }) 2 (Tropic.Op.sub q3 2 horizonH) 11 rfl rfl
                                                    have q19 := fun (q1 : ¬2 ≤ horizonH) => have q13 := (fun (q11 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 2 horizonH)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _)
                                                      (@Tropic.Step.sign_cover q3 _ q11)) :); have q15 := (Tropic.Lin.ofGood _ _ _ horizonH _ _ _ q14 (Classical.byContradiction q13) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ q10
                                                      (Tropic.Pack.spot (Nat.pow 11 2)) q15 :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true horizonH _ q8) _ q16 :);
                                                      (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 horizonH) fun h =>
                                                         horizonH) }) true horizonH true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot (Nat.pow 11 2)))) q17 0 (@Tropic.checked q3 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ _)
                                                      (@And.left _ _ horizon_inf)) :)
                                                    exact Classical.byContradiction q19)), abs_of_nonneg (trop_hnatCast _),
      abs_one]
    unfold horizonH
    apply exists_congr
    intro n
    (suffices q0 : ∀ (I : Type u_1) (capture : ℕ), Nat.cast (Nat.card I) ≤ HPow.hPow (α := ℝ) (Nat.cast capture) n * OfNat.ofNat (nat_lit 1) ↔ Nat.card I ≤ capture ^ n from (by
        set_option backward.isDefEq.respectTransparency false in
        let q11 : (Obj.El (fixed ℝ)) := hnatCast horizonN ^ n
        have q12 := @instMulHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul q11 1
        have q13 := @instNPowHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow n (hnatCast horizonN)
        have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 i))
          (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
          (hcard I)) _ (fun i => Nat.cast (Nat.card (q2 i))) (@Transfer.Prog.models_empty q1) q9 :); have q25 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 horizonN q4) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ horizonN _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast horizonN) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (hnatCast horizonN) _ (fun i => Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q11 _ (fun i => Nat.cast (q4 i) ^ n)
          (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q17 (@Transfer.tr_std q1 ℝ 1) :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q11 * 1) _ (fun i => Nat.cast (q4 i) ^ n * 1) q10 (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q18) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q19 :); have q21 := (Transfer.tr_iff _ (underN horizonN (hcard I) n) _ _ q20 (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 q8 q5)) :); have q23 := (fun
          (q22 : ShelfModel.Sample) => q0 (q2 q22) (q4 q22) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q27 :)
        exact Transfer.doneClose _ _ q29); rename_i qc0; clear I qc0; intro I capture)
    rw [mul_one, ← Nat.cast_pow, Nat.cast_le]
  rw [z]
  exact ⟨@Testable.card I,fun h => ⟨inferInstance,h⟩⟩

theorem testable_card (I : Obj) [Testable I] : (hcard I : ℝˢ) ≼ₐ[horizonH] 1 :=
  have : HFinite I := Testable.finite
  (testable_iff_card _).mp inferInstance

end OAI.NumberTheory.RankCircuits.NSA
