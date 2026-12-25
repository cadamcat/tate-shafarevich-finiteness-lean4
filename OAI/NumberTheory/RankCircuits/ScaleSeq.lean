-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality; replay performance. -/
module
import all OAI.NumberTheory.RankCircuits.NSA.RootCount
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import OAI.NumberTheory.RankCircuits.NSA.Scale

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.ScaleSeq
open NSA Growth

-- Keep this formula behind an opacity boundary even in a full kernel replay.
-- Definitional equality checks can trigger comparisons with *different*
-- scale indices along the way to a match.
@[irreducible] private def qBitsSpec :
    {f : ℕ → ℕˢ // ∀ i : ℕ, f i = 2 ^ (idx ^ (i+1))} :=
  Classical.choice ⟨⟨_,fun _ => rfl⟩⟩

/-- Bit length. -/
def Qbits (i : ℕ) : ℕˢ := qBitsSpec.val i

private theorem Qbits_def (i : ℕ) : Qbits i = 2 ^ (idx ^ (i+1)) :=
  qBitsSpec.property i

@[expose] def QN (i : ℕ) : ℕˢ := 2 ^ Qbits i
@[expose] def Q (i : ℕ) : ℝˢ := QN i


private theorem much_of_pow {x y : ℝˢ} (hx : 2 ≤ x)
    (h : ∀ n : ℕ, x ^ n < y) : 1 ≺ₐ[x] y := by
  rintro ⟨n,hn⟩
  rw [abs_one, mul_one, abs_of_pos (show 0 < x by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                   let q4 := Tropic.Step.one q3
                                                   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 x) fun h =>
                                                     x) }) 0 2 11 rfl rfl
                                                   have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 x) fun h =>
                                                     x) }) 1 q4 11 rfl rfl
                                                   have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                                                   have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 x 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 x)
                                                   have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                   have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 x) fun h =>
                                                     x) }) 3 x 11 rfl rfl
                                                   have q15 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 x) fun h => x) }) 2
                                                     (Tropic.Op.sub q3 2 x) 11 rfl rfl
                                                   have q16 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 x)) (Tropic.Op.leSub q3 2 x) hx
                                                   have q19 := fun (q1 : ¬0 < x) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true x) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ x) q11) :);
                                                     have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 (Classical.byContradiction q12) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q14
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q16) :);
                                                     (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 x) fun h => x) }) true q4 true
                                                        (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1)
                                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q10 _ q17) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                   exact Classical.byContradiction q19)), max_eq_right hx] at hn
  exact (h n).not_ge ((le_abs_self y).trans hn)

private theorem nat_bdd (n : ℕ) : (n : ℝˢ) ≼ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero]; (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 have q6 := fun (q1 : @Not (@Grow (Obj.El (fixed ℝ)) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 rfl
                                 exact Classical.byContradiction q6)
  | succ n ih => rw [Nat.cast_succ]; (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q3 : (Obj.El (fixed ℝ)) := Nat.cast n + 1
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := Tropic.Step.one q6
                                      have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                      let q11 := Tropic.Step.two q6
                                      have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Nat.cast n) }) 2 (Nat.cast n) 7 rfl rfl
                                      have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Nat.cast n) }) 0 q7 7 rfl rfl
                                      have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Nat.cast n) }) 1 q3 7 rfl rfl
                                      have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (@Eq.refl (Obj.El (fixed ℝ)) q3)
                                      have q16 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                      have q23 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Nat.cast n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                      have q25 := fun (q1 : ¬Grow 2 q3 1) => have q19 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 (Nat.cast n)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0))
                                        (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q1) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q10) :); (Tropic.Lin.finish _ _ _ _ false _
                                        (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q17) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :) :);
                                        have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :); have q21 := (Tropic.Mag.weak _ _ _ q11 _ _ q12 _ _ q13 ih q20
                                        (Tropic.Mag.rootMark q6 q11) :); have q22 := (Tropic.Mag.plus _ _ _ _ q21 _ (@Tropic.Mag.weak q6 _ q11 q11 q3 _ q14 _ _ q12 (Classical.byContradiction q19) (Tropic.Step.cmp_z q6 q11 q3 q7 q1)
                                        (Tropic.Mag.rootMark q6 q11)) :); have q24 := (Tropic.Mag.forceOut _ _ _ q11 _ _ q13 _ _ q14 q1 q9 _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                      exact Classical.byContradiction q25)

theorem hexp_fast (x : ℝˢ) (hx : 0 < x) (hl : 1 ≺ x) : 1 ≺ₐ[x] hexp x := by
  apply much_of_pow (by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         have q5 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 x) fun h => x) }) 0 2 11 rfl rfl
                         have q6 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 x) fun h => x) }) 1
                           (Tropic.Step.one q4) 11 rfl rfl
                         have q7 := Tropic.Lin.rscale _ _ _ _ q5 _ _ q6 _ _ (Tropic.Op.castRow q4 2)
                         have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) x _ (@Tropic.spot_intro q4 _ 3 x 11 rfl rfl) _ _ q5 (@Tropic.Op.subRow q4 _ x))
                         have q9 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q8
                         have q10 := Tropic.Lin.ofSmall _ _ true _ true _ _ q6 (@Iff.mp _ _ (@Iff.refl _) hl)
                         have q11 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q10 2
                         have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 x) fun h => x) }) 2
                           (Tropic.Op.sub q4 2 x) 11 rfl rfl
                         have q19 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 x) fun h => x) }) 3 x 11 rfl rfl
                         have q20 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 x) fun h => x) }) (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))))
                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.plus
                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 11 3))) 1))) 11 rfl rfl
                         have q21 := @Iff.mp (0 < x) (¬Tropic.Good q4 true true x) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) x) hx
                         have q23 := fun (q1 : ¬2 ≤ x) => have q14 := (fun (q12 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 2 x)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ x) (@Tropic.Step.sign_cover q4 _ q12)) :);
                           have q16 := (Tropic.Lin.ofGood _ _ _ x _ _ _ q15 (Classical.byContradiction q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.spot (Nat.pow 11 2)) q16 :); have q18 := (Tropic.Lin.plus _ _ _ _ _
                           (Tropic.Lin.ofZero _ _ true x _ q9) _ q17 :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h =>
                                                                            Tropic.Op.sub q4 2 x) fun h => x) }) true x true (Tropic.Pack.spot (Nat.pow 11 3)) q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot (Nat.pow 11 2)))) q18 0 q20 q21 :)
                         exact Classical.byContradiction q23))
  intro n
  have h : x ^ n * x ≤ ((n+1).factorial : ℝˢ) * hexp x := by
    (suffices q0 : ∀ (x : ℝ), 0 < x → x ^ n * x ≤ Nat.cast (Nat.factorial (n + 1)) * Real.exp x from (by
        set_option backward.isDefEq.respectTransparency false in
        have q9 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow n x
        let q15 : (Obj.El (fixed ℝ)) := Nat.cast (Nat.factorial (n + 1))
        have q28 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q26 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q25 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ n) _ (fun i => q2 (q7.run i) ^ n) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q10) :);
          have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q7.run i)) q11 (Rep.reidx q3 q7) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (x ^ n) x) _ q12 :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ n * x) _ (fun i => q2 (q7.run i) ^ n * q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) q13 :); have q16 := (@Transfer.tr_std q7.stage ℝ (Nat.cast
          (Nat.factorial (n + 1))) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q15 _ (fun i => Nat.cast (Nat.factorial (n + 1))) (@Transfer.Prog.models_empty q7.stage) q16 :);
          have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 x) _ q10 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp x) _ (fun i => Real.exp (q2 (q7.run i))) q17 q18 :);
          have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q15 (hexp x)) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q15 * hexp x) _ (fun i => Nat.cast (Nat.factorial
          (n + 1)) * Real.exp (q2 (q7.run i))) q14 q20 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0 _ (q8 q23)) :);
          (Transfer.doneBase q7.stage _ q24 :) :); (Transfer.dischargeProof _ _ _ hx _ q6 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q26 :)
        exact Transfer.doneClose _ _ q28); clear x hx hl; intro x hx)
    rw [← pow_succ]
    exact (div_le_iff₀' (by positivity)).mp (Real.pow_div_factorial_le_exp x hx.le _)
  have pos : 0 < x ^ n := pow_pos hx _
  have pp : 0 < hexp x := by (suffices q0 : ∀ (x : ℝ), 0 < Real.exp x from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q11 := (fun
                                   (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                   have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp x) _ (fun i => Real.exp (q2 i)) q4 q6 :);
                                   have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                 exact Transfer.doneClose _ _ q13); clear x hx hl h pos; intro x); exact Real.exp_pos _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := x ^ n
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q8 := Nat.factorial (n + 1)
   let q11 := q2 * x
   let q12 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => x) (Tropic.fork q5 2 (fun h => Nat.cast q8) fun h => q2)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => q11) fun h => hexp x) (Tropic.fork q5 6 (fun h => Nat.cast q8 * hexp x) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q11 (Nat.cast q8 * hexp x)) fun h => Tropic.Op.sub q5 (hexp x) q2))) }
   have q13 := Tropic.spot_intro q5 q12 6 (Nat.cast q8 * hexp x) 15 rfl rfl
   have q14 := Tropic.spot_intro q5 q12 7 (Tropic.Op.sub q5 q11 (Nat.cast q8 * hexp x)) 15 rfl rfl
   have q15 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q11 (Nat.cast q8 * hexp x))) (@Tropic.Op.leSub q5 q11 _) h
   let q20 := Tropic.Step.zero q5
   have q22 := fun (q19 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q20 q2) pos (Tropic.Step.of_zero q5 q2 true q19)
   have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q24 := Tropic.Step.two q5
   have q25 := @Iff.mp _ (¬Tropic.Cmp q5 q24 x (Tropic.Step.one q5)) (Iff.refl (¬Grow 2 x 1)) hl
   have q28 := fun (q26 : ¬Tropic.Good q5 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q20 q2) pos (Tropic.Step.sign_cover _ _ q26)
   have q31 := fun (q29 : ¬Tropic.Good q5 true false x) => @Iff.mp (0 < x) (¬Tropic.Good q5 true true x) (Tropic.Op.ltNot q5 q20 x) hx (Tropic.Step.sign_cover _ _ q29)
   have q32 := Tropic.Step.prod_sign q5 q2 x q11 rfl false false (Classical.byContradiction q28) (Classical.byContradiction q31)
   have q34 := fun (q18 : Tropic.Good q5 true true q11) => Tropic.Step.prod_nz q5 q2 x q11 rfl q22 (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Step.sign_zero _ _ q32 q18)
   have q36 := fun (q10 : ¬Tropic.Promo q5 true q11 (Nat.cast q8 * hexp x)) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q10) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q14 q15) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q11 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 7 _ 15 rfl rfl) _ _
     (@Tropic.spot_intro q5 _ 6 _ 15 rfl rfl) q11 _ (@Tropic.spot_intro q5 _ 4 q11 15 rfl rfl) (@Tropic.Op.subRow q5 q11 _))) _ q16 :);
     (Tropic.Lin.finish q5 q12 true q11 true (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q5 _ 4 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot
        (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) q17 0
        (@Tropic.checked q5 q12 _ 15 rfl rfl) q34 :)
   have q37 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36)
   have q38 := Tropic.Step.prod_nz q5 q2 x q11 rfl q22 (Tropic.Step.cmp_z _ _ _ _ q25)
   have q40 := fun (q9 : Tropic.Good q5 false false (Nat.cast q8)) => Tropic.Step.cmp_link _ q24 _ _ q37 q38 (@Tropic.Step.prod_left q5 _ _ _ rfl q9)
   have q41 := Tropic.spot_intro q5 q12 2 (Nat.cast q8) 15 rfl rfl
   have q42 := Tropic.spot_intro q5 q12 0 (Tropic.Step.one q5) 15 rfl rfl
   have q43 := Tropic.Mag.weak _ _ _ q24 _ _ q41 _ _ q42 (nat_bdd q8) q40 (Tropic.Mag.rootMark q5 q24)
   have q44 := Tropic.Mag.ofUnit _ _ q24 _ (@Tropic.Mag.negUnit q5 q12 _ (@Tropic.Mag.ofMul q5 q12 q2 _ (@Tropic.spot_intro q5 q12 3 q2 15 rfl rfl) x _ (@Tropic.spot_intro q5 q12 1 x 15 rfl rfl) q11 _
     (@Tropic.spot_intro q5 q12 4 q11 15 rfl rfl) rfl q38))
   have q57 := fun (q55 : Tropic.Good q5 false false (hexp x)) => @Iff.mp (0 < hexp x) (¬Tropic.Good q5 true true (hexp x)) (Tropic.Op.ltNot q5 q20 (hexp x)) pp (Tropic.Step.of_zero q5 (hexp x) true q55)
   have q62 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
   have q64 := fun (q1 : ¬q2 < hexp x) => have q48 := (fun (q47 : ¬Tropic.Op.le q5 (hexp x) q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 q2 _) q47) :); have q49 := (@Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (hexp x) q2))
     (Tropic.Op.leSub q5 (hexp x) q2) (Classical.byContradiction q48) :); have q50 := (Tropic.Lin.ofGood _ _ _ (hexp x) _ _ _ (@Tropic.spot_intro q5 q12 8 _ 15 rfl rfl) q49 :); have q54 := (fun (q45 : ¬Tropic.Cmp q5 q24 (hexp x) q2) =>
     have q46 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 3 q2 15 rfl rfl) q45 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q46 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 8))) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ _ _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 8 _ 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 3 q2 15 rfl rfl) _ _
     (Tropic.spot_intro q5 q12 5 (hexp x) 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2))) _ q51 :); (Tropic.Lin.finish q5 q12 true (hexp x) true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q12 5 (hexp x) 15 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) q52 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q20 _) pp) :) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 5
     (hexp x) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q2 15 rfl rfl) (Classical.byContradiction q54) q57 (Tropic.Mag.rootMark q5 q24) :); have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.weak q5 q12 q24 q24 q11 _
     (@Tropic.spot_intro q5 q12 4 q11 15 rfl rfl) _ _ q13 q37 q38 (Tropic.Mag.rootMark q5 q24)) :); have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q12 q24 _ (@Tropic.Mag.ofMul q5 q12 _ _ q41 _ _
     (@Tropic.spot_intro q5 q12 5 _ 15 rfl rfl) _ _ q13 rfl (@Tropic.Step.cmp_link q5 q24 q11 _ q37 q38))) _ q59 :); have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) _ q60 :);
     have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q5 q12 1 x 15 rfl rfl) q25 q7 _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
   exact Classical.byContradiction q64)

theorem hexp_gap (x y : ℝˢ) (hx : 2 ≤ hexp x) (hy : 0 < y) (h : x ≺ y) :
    1 ≺ₐ[hexp x] hexp y := by
  apply much_of_pow hx
  intro n
  have h : (n : ℝˢ) * x < y := by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := Nat.cast n * x
                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                   let q9 := Tropic.Op.sub q5 y q2
                                   let q11 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => x) (Tropic.fork q5 1 (fun h => y) fun h => Tropic.Step.one q5)) (Tropic.fork q5 3 (fun h => Nat.cast n)
                                     (Tropic.fork q5 4 (fun h => q2) fun h => q9)) }
                                   have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q19 := Tropic.Step.two q5
                                   have q20 := @Iff.mp _ (¬Tropic.Cmp q5 q19 y x) (Iff.refl (¬Grow 2 y x)) h
                                   have q24 := Tropic.spot_intro q5 q11 2 (Tropic.Step.one q5) 11 rfl rfl
                                   have q25 := Tropic.Mag.ofOne q5 q11 (Tropic.Pack.spot (Nat.pow 11 2)) q24
                                   have q26 := Tropic.Mag.negUnit q5 q11 (Tropic.Pack.spot (Nat.pow 11 2)) q25
                                   have q27 := Tropic.Mag.ofUnit q5 q11 q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q26
                                   have q29 := Tropic.spot_intro q5 q11 3 (Nat.cast n) 11 rfl rfl
                                   have q37 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                   have q39 := fun (q1 : ¬q2 < y) => have q8 := (fun (q7 : ¬Tropic.Op.le q5 y q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 q2 y) q7) :); have q10 := (@Iff.mp _ (Tropic.Good q5 true true q9)
                                     (Tropic.Op.leSub q5 y q2) (Classical.byContradiction q8) :); have q12 := (Tropic.Lin.ofGood _ _ _ y _ _ _ (Tropic.spot_intro q5 q11 5 q9 11 rfl rfl) q10 :); have q16 := (fun
                                     (q6 : ¬Tropic.Promo q5 true y q2) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (@Tropic.Lin.ofNotPromo q5 _ y _ q2 _
                                     (@Tropic.spot_intro q5 _ 4 q2 11 rfl rfl) q6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q12 :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ y _ (@Tropic.Lin.radd q5 _ _ _
                                     (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 4 q2 11 rfl rfl) y _ (@Tropic.spot_intro q5 _ 1 y 11 rfl rfl) (@Tropic.Op.subRow q5 y q2))) _ q13 :);
                                     (Tropic.Lin.finish q5 q11 true y true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 y 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                     (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 11 5))))) q14 0 (@Tropic.checked q5 q11 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ y) hy) :) :); have q17 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q16) :);
                                     have q23 := (fun (q3 : Tropic.Good q5 false false x) => have q21 := (Tropic.Step.prod_right q5 (Nat.cast n) x q2 rfl q3 :); (Tropic.Step.cmp_link _ q19 _ _ q17 (Tropic.Step.cmp_z _ _ _ _ q20) q21 :) :);
                                     have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.ofUnit q5 q11 q19 _ (@Tropic.Mag.ofMul q5 q11 _ _ (@Tropic.spot_intro q5 q11 3 _ 11 rfl rfl) x _ (@Tropic.spot_intro q5 q11 0 x 11 rfl rfl) q2 _
                                     (@Tropic.spot_intro q5 q11 4 q2 11 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q19 y q2 q17 (Tropic.Step.cmp_z _ _ _ _ q20)))) :); have q33 := (fun (q30 : Tropic.Good q5 false false (Nat.cast n)) =>
                                     have q31 := (Tropic.Step.prod_left q5 (Nat.cast n) x q2 rfl q30 :); (Tropic.Step.cmp_link _ q19 _ _ q17 (Tropic.Step.cmp_z _ _ _ _ q20) q31 :) :); have q34 := (Tropic.Mag.weak _ _ _ q19 _ _ q29 _ _ q24
                                     (nat_bdd n) q33 (Tropic.Mag.rootMark q5 q19) :); have q35 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q5 q11 1 y 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q2 11 rfl rfl) q17
                                     (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.rootMark q5 q19) :); have q36 := (Tropic.Mag.plus _ _ _ _ q28 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (Tropic.spot_intro q5 q11 0 x 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 y 11 rfl rfl) q20 q23 _ q36 q37 :); (Tropic.Mag.finish _ _ q38 :)
                                   exact Classical.byContradiction q39)
  (suffices q0 : ∀ (x y : ℝ), Nat.cast n * x < y → Real.exp x ^ n < Real.exp y from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := @instMulHy._proof_1 ℝ Real.instMul (Nat.cast n) x
      have q13 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow n (hexp x)
      have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ (@Transfer.Prog.models_push q1 _ _ _ _ x _ q2
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _)) q3) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Nat.cast n * x) _ (fun i =>
        Nat.cast n * q2 i) (@Transfer.Prog.models_empty q1) q7 :); have q26 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 y q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4 q8 q5 :);
        have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q25 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), Nat.cast n * q2 (q11.run i) < q4 (q11.run i)) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 x) _ q14 :); have q16 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (hexp x) _ (fun i => Real.exp (q2 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp x ^ n) _ (fun i => Real.exp (q2
        (q11.run i)) ^ n) (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q4 (q11.run i))
        (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 y) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp y) _ (fun i => Real.exp
        (q4 (q11.run i))) q17 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 _ _ (q12 q22) :); (Transfer.doneBase q11.stage _
        (Transfer.finish _ _ q21 q23) :) :); (Transfer.dischargeProof _ _ _ h _ q10 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q28 :)
      exact Transfer.doneClose _ _ q30); rename_i qc0; clear x y hx hy qc0 h; intro x y h)
  rwa [← Real.exp_nat_mul, Real.exp_lt_exp]


theorem hlog_two : 1/2 ≤ hlog 2 ∧ hlog 2 ≤ 1 := by
  (suffices q0 : OfNat.ofNat (nat_lit 1) / Nat.cast (nat_lit 2) ≤ Real.log (Nat.cast (nat_lit 2)) ∧ Real.log (Nat.cast (nat_lit 2)) ≤ OfNat.ofNat (nat_lit 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q3 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 2
      have q4 := Transfer.Prog.rep_read _ _ _ _ _ q3 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q1 (@Transfer.tr_std _ ℝ _)) (@Transfer.tr_std _ ℝ _))
      have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (1 / 2) _ (fun i => 1 / Nat.cast 2) q1 q4
      have q6 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 2)
      have q7 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) q1 q6
      have q8 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q7
      have q9 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q5 q8
      have q10 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9
      have q11 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q1 q8
      have q12 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
      have q13 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12
      exact Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q10 q13) (fun (q14 : ShelfModel.Sample) => q0)))
  constructor
  · exact (by norm_num : (1 : ℝ)/2 ≤ 1-2⁻¹).trans (Real.one_sub_inv_le_log_of_pos (by norm_num))
  · exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

private theorem idx_big : 0 < (idx : ℝˢ) ∧ 1 ≺ (idx : ℝˢ) := by
  have aux (n : ℕ) : (2 : ℝˢ) ^ n < idx := by
    have h := std_lt_idx (2 ^ n)
    (suffices q0 : ∀ (capture : ℕ), OfNat.ofNat (nat_lit 2) ^ n < capture → HPow.hPow (α := ℝ) (Nat.cast (nat_lit 2)) n < Nat.cast capture from (by
        set_option backward.isDefEq.respectTransparency false in
        have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q10 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow n 2
        have q22 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (2 ^ n)) _ (fun i => 2 ^ n) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (2 ^ n)) :); have q20 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 idx q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q19 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 2 ^ n < q2 (q7.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q7.stage)
          (@Transfer.tr_std q7.stage ℝ (Nat.cast 2)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (2 ^ n) _ (fun i => Nat.cast 2 ^ n) (@Transfer.Prog.models_empty q7.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q11) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
          have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast idx) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast idx) _ (fun i => Nat.cast (q2 (q7.run i))) q12 q14 :);
          have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 _ (q8 q17)) :); (Transfer.doneBase q7.stage _ q18 :) :);
          (Transfer.dischargeProof _ _ _ h _ q6 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
        exact Transfer.doneClose _ _ q22); clear h; intro capture h)
    exact_mod_cast h
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             let q3 : (Obj.El (fixed ℝ)) := 2 ^ 0
             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
             have q6 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (hnatCast idx) q3) (Tropic.fork q5 1 (fun h => q3) fun h => hnatCast idx) }) 0 (Tropic.Op.sub q5 (hnatCast idx) q3) 7 rfl rfl
             have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (hnatCast idx) q3) (Tropic.fork q5 1 (fun h => q3) fun h => hnatCast idx) }) 1 q3 7 rfl rfl
             have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (hnatCast idx) q3) (Tropic.fork q5 1 (fun h => q3) fun h => hnatCast idx) }) 2 (hnatCast idx) 7 rfl rfl
             have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q5 (hnatCast idx) q3)
             have q10 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q9)
             have q16 := fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (hnatCast idx) q3)) => Iff.mp (Tropic.Op.ltNot q5 q3 (hnatCast idx)) (aux 0) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3) (@Tropic.Step.sign_cover q5 _ q14))
             have q17 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ q6 (Classical.byContradiction q16)
             have q19 := Tropic.Op.aliasEq _ _ (Tropic.Step.one q5) (Tropic.Op.powZero q5 2)
             have q21 := fun (q1 : @Not (@LT.lt (Hy ℝ) _ 0 (hnatCast idx))) => have q12 := (fun (q11 : ¬Tropic.Good q5 true true (hnatCast idx)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ _) q11) :);
               have q13 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q8 (Classical.byContradiction q12) :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q13 (Tropic.Pack.spot (Nat.pow 7 0)) q17 :);
               (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q10 _ q18) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q19) :)
             exact Classical.byContradiction q21), much_of_pow le_rfl aux⟩

private def X (i : ℕ) : ℝˢ := (idx : ℝˢ) ^ (i + 1)

private theorem X_est (i : ℕ) :
    (idx : ℝˢ) ≤ X i ∧ X i ≼ₐ[(idx : ℝˢ)] 1 := by
  unfold X
  have h := idx_big
  constructor
  · exact le_self_pow₀ (by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                            have q4 := Tropic.Op.subRow q3 (Tropic.Step.one q3) (hnatCast idx)
                            have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h => Tropic.Step.one q3) }) 0
                              (Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) 7 rfl rfl
                            have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h => Tropic.Step.one q3) }) 1
                              (hnatCast idx) 7 rfl rfl
                            have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h => Tropic.Step.one q3) }) 2
                              (Tropic.Step.one q3) 7 rfl rfl
                            have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q4)
                            have q13 := Tropic.Lin.ofSmall _ _ true _ true _ _ q7 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ h))
                            have q17 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 1 (hnatCast idx))) => have q11 := (fun (q9 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx))) => q1 (@Iff.mpr _ _
                              (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q9)) :); have q12 := (Tropic.Lin.ofGood _ _ _ (hnatCast idx) _ _ _ q5 (Classical.byContradiction q11) :); have q14 := (Tropic.Lin.plus _ _ _ _
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q13 (Tropic.Pack.spot (Nat.pow 7 0)) q12 :); have q15 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (hnatCast idx) _ q8) _ q14 :);
                              (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h => Tropic.Step.one q3) }) true
                                 (hnatCast idx) true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                 (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) q15 0
                                 (@Tropic.checked q3 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ _) (@And.left _ _ h)) :)
                            exact Classical.byContradiction q17)) (Nat.succ_ne_zero _)
  · refine ⟨i+1, ?_⟩
    rw [abs_one, mul_one, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _

private theorem X_gap {i j : ℕ} (h : i < j) : X i ≺ X j := by
  have hh : X i * (idx : ℝˢ) ≤ X j := by
    unfold X
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 have q4 := Tropic.Op.subRow q3 (Tropic.Step.one q3) (hnatCast idx)
                                 have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h =>
                                   Tropic.Step.one q3) }) 0 (Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) 7 rfl rfl
                                 have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h =>
                                   Tropic.Step.one q3) }) 1 (hnatCast idx) 7 rfl rfl
                                 have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h =>
                                   Tropic.Step.one q3) }) 2 (Tropic.Step.one q3) 7 rfl rfl
                                 have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q4)
                                 have q13 := Tropic.Lin.ofSmall _ _ true _ true _ _ q7 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ idx_big))
                                 have q17 := fun (q1 : @Not (@LE.le (Obj.El (fixed ℝ)) _ 1 (hnatCast idx))) => have q11 := (fun (q9 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx))) => q1 (@Iff.mpr _ _
                                   (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q9)) :); have q12 := (Tropic.Lin.ofGood _ _ _ (hnatCast idx) _ _ _ q5 (Classical.byContradiction q11) :); have q14 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q13 (Tropic.Pack.spot (Nat.pow 7 0)) q12 :); have q15 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (hnatCast idx) _ q8) _ q14 :);
                                   (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h => Tropic.Step.one q3) }) true
                                      (hnatCast idx) true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                      (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) q15 0
                                      (@Tropic.checked q3 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ _) (@And.left _ _ idx_big)) :)
                                 exact Classical.byContradiction q17)) (by omega)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := X i
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
   let q11 := Tropic.Step.two q6
   let q14 : (Hy ℝ) := hnatCast idx
   let q15 := q3 * q14
   let q16 := Tropic.Op.sub q6 q15 (X j)
   let q17 := Tropic.Op.sub q6 q14 q3
   let q18 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q14) fun h => X j)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q15) (Tropic.fork q6 5
     (fun h => q16) fun h => q17)) }
   have q20 := @Iff.mp _ (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 q15 (X j)) hh
   have q21 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q18 5 q16 11 rfl rfl) q20
   have q27 := @Iff.mp _ (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q14 q3) (@And.left _ _ (@X_est i))
   have q28 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q18 6 q17 11 rfl rfl) q27
   have q32 := fun (q25 : ¬Tropic.Promo q6 true q14 q3) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) q25 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 3))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q14 _ (@Tropic.Lin.radd q6 q18 q17 _
     (@Tropic.spot_intro q6 q18 6 q17 11 rfl rfl) q3 _ (@Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) q14 _ (Tropic.spot_intro q6 q18 1 q14 11 rfl rfl) (@Tropic.Op.subRow q6 q14 q3))) _ q29 :);
     (Tropic.Lin.finish q6 q18 true q14 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q18 1 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot
        (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) q30 0
        (@Tropic.checked q6 q18 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q14) (@And.left _ _ idx_big)) :)
   have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
   have q36 := fun (q34 : Tropic.Good q6 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q14) (And.left idx_big) (Tropic.Step.of_zero q6 q14 true q34)
   have q39 := fun (q37 : ¬Tropic.Good q6 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.sign_cover _ _ q37)
   have q40 := Tropic.Step.prod_sign q6 q3 q14 q15 rfl false false (Classical.byContradiction q39) (trop_hnatCast idx)
   have q42 := fun (q24 : Tropic.Good q6 true true q15) => Tropic.Step.prod_nz q6 q3 q14 q15 rfl (Tropic.Step.cmp_link _ q11 _ _ q33 q36) q36 (Tropic.Step.sign_zero _ _ q40 q24)
   have q44 := fun (q13 : ¬Tropic.Promo q6 true q15 (X j)) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 (X j) 11 rfl rfl) q13 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q15 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) _ _
     (@Tropic.spot_intro q6 _ 2 _ 11 rfl rfl) q15 _ (@Tropic.spot_intro q6 _ 4 q15 11 rfl rfl) (@Tropic.Op.subRow q6 q15 _))) _ q22 :);
     (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q6 _ 4 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
        (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q23 0
        (@Tropic.checked q6 q18 _ 11 rfl rfl) q42 :)
   have q45 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q44)
   have q46 := Tropic.Step.prod_nz q6 q3 q14 q15 rfl (Tropic.Step.cmp_link _ q11 _ _ q33 q36) q36
   have q49 := Tropic.Mag.ofUnit _ _ q11 _ (@Tropic.Mag.negUnit q6 q18 _ (@Tropic.Mag.ofMul q6 q18 q3 _ (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) q14 _ (Tropic.spot_intro q6 q18 1 q14 11 rfl rfl) q15 _
     (@Tropic.spot_intro q6 q18 4 q15 11 rfl rfl) rfl q46))
   have q50 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q18 4 q15 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 2 (X j) 11 rfl rfl) q45 q46 (Tropic.Mag.rootMark q6 q11)
   have q52 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q14 q7) (@Iff.refl _) (And.right idx_big)
   have q53 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
     (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
   have q55 := fun (q1 : ¬Much 2 q3 (X j)) => have q12 := (fun (q10 : ¬Tropic.Cmp q6 q11 (X j) q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 (X j) 11 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 3 q3 11 rfl rfl) (Classical.byContradiction q12) (Tropic.Step.cmp_link _ q11 _ _ q45 q46) (Tropic.Mag.rootMark q6 q11) :); have q48 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _
     (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 11 rfl rfl))) _ q47 :); have q51 := (Tropic.Mag.plus _ _ _ _ q48 _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q18 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q14 11 rfl rfl) q52 q9 _ q51 q53 :); (Tropic.Mag.finish _ _ q54 :)
   exact Classical.byContradiction q55)

private theorem X_exp (i : ℕ) :
    hexp (X i * hlog 2) = Qbits i := by
  rw [X, Qbits_def]
  (suffices q0 : ∀ (capture : ℕ), Real.exp (Nat.cast capture ^ (i + OfNat.ofNat (nat_lit 1)) * Real.log (Nat.cast (nat_lit 2))) = Nat.cast (Nat.cast (nat_lit 2) ^ capture ^ (i + OfNat.ofNat (nat_lit 1))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := i + 1
      let q5 : (Hy ℝ) := hnatCast idx ^ q4
      have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q7 := q5 * hlog 2
      have q8 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow q4 (hnatCast idx)
      let q19 := idx ^ q4
      let q20 : (Obj.El (fixed ℕ)) := 2 ^ q19
      have q22 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow q4 idx
      have q32 := fun (q1 : ShelfModel.Stage) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q13 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
        (Nat.cast 2)) :); have q30 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 idx q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast idx) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast idx) _ (fun i => Nat.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ (fun i => Nat.cast (q2 i) ^ q4) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q11) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q12 q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q5 (hlog 2)) _ q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Nat.cast (q2 i) ^ q4 * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (hexp._proof_1 q7) _ q17 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i => q2 i ^ q4) q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q9) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q19) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => Nat.cast 2 ^ q2 i ^ q4) (@Transfer.Prog.models_empty q1) q24 :);
        have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q20) _ q25 :); have q27 := (Transfer.tr_eq _ _ (hexp q7) (hnatCast q20) _ _ q18 q26 :); have q29 := (Transfer.finish _ _ q27 (fun
        (q28 : ShelfModel.Sample) => q0 (q2 q28)) :); (Transfer.doneBase q1 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :)
      exact Transfer.doneClose _ _ q32); intro capture)
  rw [← Nat.cast_pow, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_cast

private theorem lift_fast (x y : ℝˢ) (hx : 0 < x) (hx' : 1 ≺ x)
    (h : hexp (x * hlog 2) = y) : 0 < y ∧ 1 ≺ₐ[x] y := by
  (set_option backward.isDefEq.respectTransparency false in
   let q4 := fixed ℝ
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q7 := hlog 2
   let q8 := x * q7
   let q16 := hexp q8
   have q24 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
     ℝ) q4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q10 :); have q22 := (fun (q2 : ShelfModel.Sample → ℝ)
     (q3 : Rep q1 x q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q7 _ (fun i => Real.log (Nat.cast 2)) q9 q11 :);
     have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul x q7) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q8 _ (fun i => q2 i * Real.log (Nat.cast 2))
     (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q8) _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q16 _ (fun i => Real.exp (q2 i * Real.log
     (Nat.cast 2))) q5 q15 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q17 :); have q20 := (fun (q19 : ShelfModel.Sample) => Real.exp_pos (q2 q19 * Real.log (Nat.cast 2)) :); (Transfer.doneBase q1 _
     (Transfer.finish _ _ q18 q20) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q22 :)
   have q26 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q27 : Tropic.Kit := { K := Obj.El q4, field := instFieldHy, order := instLinearOrderHy, strict := q26 }
   let q28 := Tropic.Step.one q27
   let q29 : (Obj.El q4) := 1 / 2
   have q30 := Tropic.Op.scaleMul _ _ _ q29 _ _ (Tropic.Op.divRow q27 q28 2) (Tropic.Op.oneRow q27)
   let q31 := Tropic.Op.inv q27 2
   let q32 := Tropic.fork q27 0 (fun h => q29) fun h => q31
   let q33 := Tropic.Op.sub q27 q29 q7
   let q34 := Tropic.Step.cost q27 x
   let q35 : (Tropic.Basis q27) := { base := 15, env := Tropic.fork q27 4 (Tropic.fork q27 1 q32 (Tropic.fork q27 2 (fun h => q33) (Tropic.fork q27 3 (fun h => q7) fun h => q34))) (Tropic.fork q27 6 (Tropic.fork q27 5 (fun h => q28)
     fun h => x) (Tropic.fork q27 7 (fun h => q8) (Tropic.fork q27 8 (fun h => Tropic.Step.cost q27 q8) fun h => q16))) }
   have q36 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q27 q35 0 q29 15 rfl rfl) _ _ (Tropic.spot_intro q27 q35 1 q31 15 rfl rfl) _ _ q30
   have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q27 q35 2 q33 15 rfl rfl) _ _ (Tropic.spot_intro q27 q35 3 q7 15 rfl rfl) _ _ (Tropic.spot_intro q27 q35 0 q29 15 rfl rfl) (Tropic.Op.subRow q27 q29 q7)
   have q38 := Tropic.Lin.ofZero _ _ true q31 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q37)
   let q41 : (Tropic.Basis q27) := { base := 9, env := Tropic.fork q27 1 q32 (Tropic.fork q27 2 (fun h => q33) fun h => q7) }
   have q42 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q27 q41 0 q29 9 rfl rfl) _ _ (Tropic.spot_intro q27 q41 1 q31 9 rfl rfl) _ _ q30
   have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q27 q41 2 q33 9 rfl rfl) _ _ (Tropic.spot_intro q27 q41 3 q7 9 rfl rfl) _ _ (Tropic.spot_intro q27 q41 0 q29 9 rfl rfl) (Tropic.Op.subRow q27 q29 q7)
   have q44 := Tropic.Lin.ofZero _ _ true q31 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q43)
   let q47 := Tropic.Step.two q27
   have q48 := @Iff.mp _ (¬Tropic.Cmp q27 q47 x q28) (Iff.refl (¬Grow 2 x 1)) hx'
   have q50 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q27 2)
   have q52 := fun (q49 : Tropic.Good q27 false false q31) => Tropic.Op.scalePos _ _ _ _ q50 (Tropic.Step.of_zero _ _ true q49)
   have q56 := fun (q54 : ¬Tropic.Good q27 true false x) => @Iff.mp (0 < x) (¬Tropic.Good q27 true true x) (Tropic.Op.ltNot q27 (Tropic.Step.zero q27) x) hx (Tropic.Step.sign_cover _ _ q54)
   have q67 := @Iff.mp _ (Tropic.Good q27 true true q33) (Tropic.Op.leSub q27 q29 q7) (@And.left _ _ hlog_two)
   have q68 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q27 q41 2 q33 9 rfl rfl) q67
   have q71 := fun (q40 : ¬0 < q8) => have q60 := (fun (q58 : ¬Tropic.Good q27 true true q8) => q40 (@Iff.mpr _ _ (@Tropic.Op.ltNot q27 _ q8) q58) :); have q65 := (fun (q45 : Tropic.Promo q27 true q31 q7) =>
     have q53 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45) q52 :); have q63 := (fun (q46 : Tropic.Good q27 true false q7) => have q57 := (Tropic.Step.prod_sign q27 x q7 q8 rfl false false
     (Classical.byContradiction q56) q46 :); have q61 := (Tropic.Step.sign_zero _ _ q57 (Classical.byContradiction q60) :); (Tropic.Step.prod_nz q27 x q7 q8 rfl (Tropic.Step.cmp_z _ _ _ _ q48) q53 q61 :) :);
     (Tropic.Step.promo_sign _ _ _ _ q45 (Tropic.Step.sign_cover _ _ q63) :) :); have q66 := (Tropic.Lin.ofNotPromo q27 q41 q31 true q7 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q27 q41 3 q7 9 rfl rfl) q65 :);
     have q69 := (Tropic.Lin.plus q27 q41 true q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) q68 :);
     (Tropic.Lin.finish q27 q41 true q31 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q27 _ 1 q31 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q69) 0 (@Tropic.checked q27 q41 _ 9 rfl rfl)
        (Tropic.Op.scalePos _ _ _ _ q50) :)
   let q73 : (Tropic.Basis q27) := { base := 13, env := Tropic.fork q27 2 (Tropic.fork q27 0 (fun h => q29) (Tropic.fork q27 1 (fun h => q31) fun h => q33)) (Tropic.fork q27 4 (Tropic.fork q27 3 (fun h => q7) fun h => q28)
     (Tropic.fork q27 5 (fun h => x) fun h => q8)) }
   have q74 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q27 q73 0 q29 13 rfl rfl) _ _ (Tropic.spot_intro q27 q73 1 q31 13 rfl rfl) _ _ q30
   have q75 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q27 q73 2 q33 13 rfl rfl) _ _ (Tropic.spot_intro q27 q73 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro q27 q73 0 q29 13 rfl rfl) (Tropic.Op.subRow q27 q29 q7)
   have q76 := Tropic.Lin.ofZero _ _ true q31 _ (Tropic.Lin.rzPlus _ _ _ q74 _ q75)
   have q80 := fun (q78 : Tropic.Good q27 false false q28) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q78)
   have q81 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q27 q73 4 q28 13 rfl rfl)
   have q95 := Tropic.checked q27 q73 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 4)) 1)))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) 1))) 13 rfl rfl
   have q97 := fun (q91 : ¬Tropic.Cmp q27 q47 q28 q31) => have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q27 q73 1 q31 13 rfl rfl) q91 :); have q93 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 1))) q92 2 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q27 q73 _ q28 _ (@Tropic.Lin.rscale q27 q73 q31 _ (Tropic.spot_intro q27 q73 1 q31 13 rfl rfl) q28 _
     (Tropic.spot_intro q27 q73 4 q28 13 rfl rfl) 2 1 q50)) _ q93 :); (Tropic.Lin.finish q27 q73 true q28 true (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q27 q73 4 q28 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 4)) 1))) (Tropic.Pack.times
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) 2)) q94 0 q95 (Tropic.Step.pos_one q27) :)
   have q98 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q27 q73 4 q28 13 rfl rfl) _ _ (Tropic.spot_intro q27 q73 1 q31 13 rfl rfl) (Classical.byContradiction q97) q80 (Tropic.Mag.rootMark q27 q47)
   have q103 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q27 q73 2 q33 13 rfl rfl) q67
   have q106 := fun (q72 : ¬Much 2 1 q8) => have q88 := (fun (q87 : ¬Tropic.Cmp q27 q47 q8 q28) => q72 (@Iff.mpr _ _ (@Iff.refl _) q87) :); have q101 := (fun (q77 : Tropic.Promo q27 true q31 q7) =>
     have q82 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q77) q52 :); have q83 := (Tropic.Step.prod_nz q27 x q7 q8 rfl (Tropic.Step.cmp_z _ _ _ _ q48) q82 :); have q84 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q27 q73 5 x 13 rfl rfl) _ _ (Tropic.spot_intro q27 q73 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro q27 q73 6 q8 13 rfl rfl) rfl q83 :); have q85 := (Tropic.Mag.ofUnit _ _ q47 _ (Tropic.Mag.negUnit _ _ _ q84) :);
     have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q47 _ q81) _ q85 :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q27 q73 6 q8 13 rfl rfl) _ _ (Tropic.spot_intro q27 q73 4 q28 13 rfl rfl)
     (Classical.byContradiction q88) q83 (Tropic.Mag.rootMark q27 q47) :); have q90 := (Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q27 q73 1 q31 13 rfl rfl) _ _ (Tropic.spot_intro q27 q73 3 q7 13 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q77) q52 (Tropic.Mag.rootMark q27 q47) :); have q99 := (Tropic.Mag.plus _ _ _ _ q89 _ (Tropic.Mag.plus _ _ _ _ q90 _ q98) :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q27 q73 4 q28 13 rfl rfl) _ _ (Tropic.spot_intro q27 q73 5 x 13 rfl rfl) q48 q80 _ (Tropic.Mag.plus _ _ _ _ q86 _ q99) (@Tropic.checked q27 q73 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q100 :) :);
     have q102 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q27 q73 3 q7 13 rfl rfl) q101 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q102 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 2))) q103 :); (Tropic.Lin.finish q27 q73 true q31 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q27 _ 1 q31 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                  (Nat.pow 13 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))
                                  (Tropic.Lin.plus _ _ _ _ _ q76 _ q104) 0 (@Tropic.checked q27 q73 _ 13 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q50) :)
   have q107 := hexp_fast _ (Classical.byContradiction q71) (Classical.byContradiction q106)
   have q108 := @Iff.mp _ (¬Tropic.Cmp q27 q8 q16 q28) (@Iff.refl _) q107
   have q112 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q27 q35 5 q28 15 rfl rfl)
   have q114 := Tropic.Mag.ofUnit _ _ q47 _ (Tropic.Mag.negUnit _ _ _ q112)
   have q115 := Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.cost_lb q27 x) (Tropic.Step.cmp_z _ _ _ _ q48)
   have q119 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q27 q35 6 x 15 rfl rfl) _ _ (Tropic.spot_intro q27 q35 4 q34 15 rfl rfl) (Tropic.Step.cost_lb q27 x) (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.rootMark q27 q47)
   have q128 := Tropic.Mag.ofUnit _ _ q8 _ q112
   have q135 := Tropic.checked q27 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 1)))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) 1))) 15 rfl rfl
   have q137 := fun (q131 : ¬Tropic.Cmp q27 q47 q28 q31) => have q132 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q27 q35 1 q31 15 rfl rfl) q131 :); have q133 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 1))) q132 2 :); have q134 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q27 q35 _ q28 _ (@Tropic.Lin.rscale q27 q35 q31 _ (Tropic.spot_intro q27 q35 1 q31 15 rfl rfl) q28 _
     (Tropic.spot_intro q27 q35 5 q28 15 rfl rfl) 2 1 q50)) _ q133 :); (Tropic.Lin.finish q27 q35 true q28 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q27 q35 5 q28 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 1))) (Tropic.Pack.times
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2)) q134 0 q135 (Tropic.Step.pos_one q27) :)
   have q146 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q27 q35 2 q33 15 rfl rfl) q67
   have q149 := fun (q25 : ¬Much x 1 q16) => have q110 := (fun (q109 : ¬Tropic.Cmp q27 x q16 q28) => q25 (@Iff.mpr _ _ (@Iff.refl _) q109) :); have q111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110)
     (Tropic.Step.cmp_z _ _ _ _ q108) :); have q122 := (fun (q113 : Tropic.Cmp q27 q47 q34 q28) => have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q27 q35 4 q34 15 rfl rfl) _ _
     (Tropic.spot_intro q27 q35 5 q28 15 rfl rfl) q113 q115 (Tropic.Mag.rootMark q27 q47) :); have q117 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q27 q35 4 q34 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q114 _ q116)
     (@Tropic.checked q27 q35 _ 15 rfl rfl) :); have q118 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q27 q35 4 q34 15 rfl rfl) q117 :); have q120 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q47 _ q112) _
     (Tropic.Mag.plus _ _ _ _ q118 _ q119) :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q27 q35 5 q28 15 rfl rfl) _ _ (Tropic.spot_intro q27 q35 6 x 15 rfl rfl) q48 q111 _ q120
     (@Tropic.checked q27 q35 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q121 :) :); have q123 := (Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q27 q35 4 q34 15 rfl rfl) _ _ (Tropic.spot_intro q27 q35 6 x 15 rfl rfl)
     (Tropic.Step.cost_ub _ _ q122) q115 (Tropic.Mag.twoMark q27 q8) :); have q138 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q27 q35 5 q28 15 rfl rfl) _ _ (Tropic.spot_intro q27 q35 1 q31 15 rfl rfl)
     (Classical.byContradiction q137) q111 (Tropic.Mag.twoMark q27 q8) :); have q144 := (fun (q39 : Tropic.Promo q27 true q31 q7) => have q124 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q39) q52 :);
     have q125 := (Tropic.Step.prod_nz q27 x q7 q8 rfl (Tropic.Step.cmp_z _ _ _ _ q48) q124 :); have q126 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q27 q35 6 x 15 rfl rfl) _ _ (Tropic.spot_intro q27 q35 3 q7 15 rfl rfl) _ _
     (Tropic.spot_intro q27 q35 7 q8 15 rfl rfl) rfl q125 :); have q127 := (Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q126) :); have q129 := (Tropic.Mag.plus _ _ _ _ q123 _ q127 :); have q130 := (Tropic.Mag.weak _ _ _ q47 _ _
     (Tropic.spot_intro q27 q35 1 q31 15 rfl rfl) _ _ (Tropic.spot_intro q27 q35 3 q7 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q39) q52 (Tropic.Mag.twoMark q27 q8) :); have q139 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q27 q35 q8 _
     (@Tropic.Mag.marked q27 q35 q8 q8 _ (@Tropic.spot_intro q27 q35 8 _ 15 rfl rfl) (@Tropic.Mag.rootMark q27 q8)) _ (@Tropic.Mag.weak q27 q35 q8 q47 q8 _ (Tropic.spot_intro q27 q35 7 q8 15 rfl rfl) _ _
     (@Tropic.spot_intro q27 q35 8 _ 15 rfl rfl) (@Tropic.Step.cost_lb q27 q8) q125 (Tropic.Mag.twoMark q27 q8))) _ (Tropic.Mag.plus _ _ _ _ q130 _ q138) :); have q140 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q128 _ q129) _ q139 :); have q141 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q27 q35 4 q34 15 rfl rfl) _ q140 (@Tropic.checked q27 q35 _ 15 rfl rfl) :); have q142 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q27 q35 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q27 q35 5 q28 15 rfl rfl) (Classical.byContradiction q110) (Tropic.Step.cmp_z _ _ _ _ q108) q141 :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q27 q35 5 q28 15 rfl rfl) _ _ (Tropic.spot_intro q27 q35 9 q16 15 rfl rfl) q108 q111 _ q142 (@Tropic.checked q27 q35 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q143 :) :);
     have q145 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q27 q35 3 q7 15 rfl rfl) q144 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q145 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 2))) q146 :); (Tropic.Lin.finish q27 q35 true q31 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                  (Nat.pow 15 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))
                                  (Tropic.Lin.plus _ _ _ _ _ q38 _ q147) 0 (@Tropic.checked q27 q35 _ 15 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q50) :)
   have q150 := And.intro (Transfer.doneClose _ _ q24) (Classical.byContradiction q149)
   exact @Eq.ndrec (Obj.El q4) q16 (fun y => 0 < y ∧ Much x 1 y) q150 y h)

set_option maxHeartbeats 4000000 in
private theorem bits_est (i : ℕ) :
    0 < (Qbits i : ℝˢ) ∧ 1 ≺ₐ[(idx : ℝˢ)] (Qbits i : ℝˢ) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (Qbits i)
   let q3 : (Hy ℝ) := hnatCast idx
   let q5 := X i
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q10 := Tropic.Op.sub q8 q3 q5
   let q11 : (Tropic.Basis q8) := { base := 7, env := Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q5) fun h => q3) }
   have q13 := @Iff.mp _ (Tropic.Good q8 true true q10) (Tropic.Op.leSub q8 q3 q5) (@And.left _ _ (@X_est i))
   have q14 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q8 q11 0 q10 7 rfl rfl) q13
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q11 0 q10 7 rfl rfl) _ _ (Tropic.spot_intro q8 q11 1 q5 7 rfl rfl) _ _ (Tropic.spot_intro q8 q11 2 q3 7 rfl rfl) (Tropic.Op.subRow q8 q3 q5)
   have q18 := Tropic.checked q8 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) 1))) 7 rfl rfl
   have q19 := @Iff.mp (0 < q3) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q3) (And.left idx_big)
   have q21 := fun (q4 : ¬0 < q5) => have q9 := (fun (q6 : ¬Tropic.Good q8 true true q5) => q4 (@Iff.mpr _ _ (@Tropic.Op.ltNot q8 _ q5) q6) :); have q12 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q8 q11 1 q5 7 rfl rfl)
     (Classical.byContradiction q9) :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q14 :); have q17 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q3 _ q16) _ q15 :); (Tropic.Lin.finish q8 q11 true q3 true (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q8 q11 2 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q17 0 q18 q19 :)
   have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q25 := Tropic.Step.one q8
   have q27 := fun (q24 : Tropic.Good q8 false false q25) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q24)
   let q29 := Tropic.Step.two q8
   let q32 : (Tropic.Basis q8) := { base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q25) fun h => q3) (Tropic.fork q8 2 (fun h => q5) fun h => q10) }
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q32 3 q10 7 rfl rfl) _ _ (Tropic.spot_intro q8 q32 2 q5 7 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q3 7 rfl rfl) (Tropic.Op.subRow q8 q3 q5)
   have q35 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q8 q32 3 q10 7 rfl rfl) q13
   have q39 := fun (q31 : ¬Tropic.Promo q8 true q3 q5) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q32 2 q5 7 rfl rfl) q31 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 2))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q33) _ q36 :);
     (Tropic.Lin.finish q8 q32 true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q8 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q37 0 (@Tropic.checked q8 q32 _ 7 rfl rfl) q19 :)
   have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
   have q43 := fun (q41 : Tropic.Good q8 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q3) (And.left idx_big) (Tropic.Step.of_zero q8 q3 true q41)
   have q45 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q8 q32 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q8 q32 2 q5 7 rfl rfl) q40 q43 (Tropic.Mag.rootMark q8 q29)
   have q46 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q3 q25) (@Iff.refl _) (And.right idx_big)
   have q47 := Tropic.checked q8 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q49 := fun (q22 : ¬Much 2 1 q5) => have q30 := (fun (q28 : ¬Tropic.Cmp q8 q29 q5 q25) => q22 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 2 q5 7 rfl rfl) _ _
     (Tropic.spot_intro q8 q32 0 q25 7 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_link _ q29 _ _ q40 q43) (Tropic.Mag.rootMark q8 q29) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q32 0 q25 7 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q3 7 rfl rfl) q46 q27 _ (Tropic.Mag.plus _ _ _ _ q44 _ q45) q47 :); (Tropic.Mag.finish _ _ q48 :)
   have q50 := lift_fast _ _ (Classical.byContradiction q21) (Classical.byContradiction q49) (X_exp i)
   let q51 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q52 := Tropic.Step.one q51
   have q53 := @Iff.mp _ (¬Tropic.Cmp q51 q5 q2 q52) (@Iff.refl _) (And.right q50)
   let q58 := Tropic.Step.zero q51
   have q60 := fun (q57 : Tropic.Good q51 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q51 true true q2) (Tropic.Op.ltNot q51 q58 q2) (@And.left _ _ q50) (Tropic.Step.of_zero q51 q2 true q57)
   let q63 := Tropic.Step.two q51
   let q64 := Tropic.Step.cost q51 q3
   let q65 := Tropic.Op.sub q51 q3 q5
   let q66 : (Tropic.Basis q51) := { base := 9, env := Tropic.fork q51 2 (Tropic.fork q51 0 (fun h => q64) (Tropic.fork q51 1 (fun h => q3) fun h => Tropic.Step.cost q51 q5)) (Tropic.fork q51 4 (Tropic.fork q51 3 (fun h => q5) fun h => q52)
     (Tropic.fork q51 5 (fun h => q2) fun h => q65)) }
   have q67 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q51 q66 4 q52 9 rfl rfl)
   have q68 := Tropic.Mag.ofUnit _ _ q63 _ (Tropic.Mag.negUnit _ _ _ q67)
   have q71 := fun (q69 : Tropic.Good q51 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q51 true true q3) (Tropic.Op.ltNot q51 q58 q3) (And.left idx_big) (Tropic.Step.of_zero q51 q3 true q69)
   have q72 := Tropic.Step.cmp_link _ q63 _ _ (Tropic.Step.cost_lb q51 q3) q71
   have q76 := Tropic.Mag.weak _ _ _ q63 _ _ (Tropic.spot_intro q51 q66 1 q3 9 rfl rfl) _ _ (Tropic.spot_intro q51 q66 0 q64 9 rfl rfl) (Tropic.Step.cost_lb q51 q3) q71 (Tropic.Mag.rootMark q51 q63)
   have q78 := @Iff.mp _ (¬Tropic.Cmp q51 q63 q3 q52) (@Iff.refl _) (And.right idx_big)
   have q79 := Tropic.checked q51 q66 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
   have q83 := Tropic.spot_intro q51 q66 2 (Tropic.Step.cost q51 q5) 9 rfl rfl
   have q84 := Tropic.Mag.marked _ _ _ _ _ q83 (Tropic.Mag.rootMark q51 q5)
   have q87 := @Iff.mp _ (Tropic.Good q51 true true q65) (Tropic.Op.leSub q51 q3 q5) (@And.left _ _ (@X_est i))
   have q88 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q51 q66 6 q65 9 rfl rfl) q87
   have q92 := fun (q85 : ¬Tropic.Promo q51 true q3 q5) => have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q51 q66 3 q5 9 rfl rfl) q85 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 3))) q86 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q51 q66 _ q3 _ (@Tropic.Lin.radd q51 q66 q65 _ (@Tropic.spot_intro q51 q66 6 q65 9 rfl rfl) q5 _
     (Tropic.spot_intro q51 q66 3 q5 9 rfl rfl) q3 _ (Tropic.spot_intro q51 q66 1 q3 9 rfl rfl) (@Tropic.Op.subRow q51 q3 q5))) _ q89 :);
     (Tropic.Lin.finish q51 q66 true q3 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q51 q66 1 q3 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.spot
        (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) q90 0
        (@Tropic.checked q51 q66 _ 9 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q51 q58 q3) (And.left idx_big)) :)
   have q93 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92)
   have q94 := Tropic.Mag.weak q51 q66 q5 q63 q5 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q51 q66 3 q5 9 rfl rfl) (Tropic.Step.cost q51 q5) (Tropic.Pack.spot (Nat.pow 9 2)) q83 (Tropic.Step.cost_lb q51 q5)
     (Tropic.Step.cmp_link _ q63 _ _ q93 q71) (Tropic.Mag.twoMark q51 q5)
   have q95 := Tropic.Mag.weak _ _ _ q63 _ _ (Tropic.spot_intro q51 q66 1 q3 9 rfl rfl) _ _ (Tropic.spot_intro q51 q66 3 q5 9 rfl rfl) q93 q71 (Tropic.Mag.twoMark q51 q5)
   have q100 := fun (q1 : ¬(0 < q2 ∧ Much q3 1 q2)) => have q56 := (fun (q54 : ¬Tropic.Cmp q51 q3 q2 q52) => have q55 := (@And.intro _ (Much q3 1 q2) (@Iff.mpr _ _ (@Tropic.Op.ltNot q51 _ q2) (@Iff.mp _ _ (@Tropic.Op.ltNot q51 _ q2)
     (@And.left _ _ q50))) (@Iff.mpr _ _ (@Iff.refl _) q54) :); (q1 q55 :) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q60 :); have q81 := (fun (q62 : Tropic.Cmp q51 q63 q64 q52) =>
     have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q51 q66 0 q64 9 rfl rfl) _ _ (Tropic.spot_intro q51 q66 4 q52 9 rfl rfl) q62 q72 (Tropic.Mag.rootMark q51 q63) :); have q74 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q51 _ 0 q64 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q68 _ q73) (@Tropic.checked q51 q66 _ 9 rfl rfl) :); have q75 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q51 q66 0 q64 9 rfl rfl) q74 :);
     have q77 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q51 _ q63 _ (@Tropic.Mag.ofOne q51 _ _ (@Tropic.spot_intro q51 _ 4 q52 9 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q75 _ q76) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q51 q66 4 q52 9 rfl rfl) _ _ (Tropic.spot_intro q51 q66 1 q3 9 rfl rfl) q78 q61 _ q77 q79 :); (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Mag.weak _ _ _ q63 _ _
     (Tropic.spot_intro q51 q66 0 q64 9 rfl rfl) _ _ (Tropic.spot_intro q51 q66 1 q3 9 rfl rfl) (Tropic.Step.cost_ub _ _ q81) q72 (Tropic.Mag.twoMark q51 q5) :); have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q82 _ q84) _
     (Tropic.Mag.plus _ _ _ _ q94 _ q95) :); have q97 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q51 _ 0 _ 9 rfl rfl) _ q96 (@Tropic.checked q51 q66 _ 9 rfl rfl) :); have q98 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q51 q66 5 q2 9 rfl rfl) _ _ (Tropic.spot_intro q51 q66 4 q52 9 rfl rfl) (Classical.byContradiction q56) q60 q97 :); have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 4 _ 9 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 5 q2 9 rfl rfl) q53 q61 _ q98 (@Tropic.checked q51 q66 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q99 :)
   exact Classical.byContradiction q100)

private theorem bits_gap {i j : ℕ} (h : i < j) :
    1 ≺ₐ[(Qbits i : ℝˢ)] (Qbits j : ℝˢ) := by
  rw [← X_exp, ← X_exp]
  apply hexp_gap
  · rw [X_exp]; (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 let q3 : (Hy ℝ) := hnatCast (Qbits i)
                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                 let q7 := Tropic.Step.one q6
                 have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                 let q11 := Tropic.Op.sub q6 2 q3
                 let q12 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h => q11) }
                 have q13 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q12 2 2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q7 11 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 2 11 rfl rfl) (Tropic.Op.subRow q6 2 q3)
                 have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                 have q28 := fun (q26 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@bits_est i)) (Tropic.Step.of_zero q6 q3 true q26)
                 have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (hnatCast idx) q3 q7) (@Iff.refl _) (@And.right _ _ (@bits_est i))
                 have q31 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                 have q33 := fun (q1 : ¬2 ≤ q3) => have q20 := (fun (q18 : ¬Tropic.Good q6 true false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3) (@Tropic.Step.sign_cover q6 q11 q18)) :);
                   have q21 := (Tropic.Lin.ofGood q6 q12 true q3 false q11 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q6 q12 3 q11 11 rfl rfl) (Classical.byContradiction q20) :); have q25 := (fun (q10 : ¬Tropic.Cmp q6
                   (Tropic.Step.two q6) q3 q7) => have q16 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q12 0 q7 11 rfl rfl) q10 :); have q17 := (Tropic.Lin.times q6 q12 true q3 (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 11 0))) q16 2 :); have q22 := (Tropic.Lin.plus q6 q12 true q3 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) q17 (Tropic.Pack.spot (Nat.pow 11 3)) q21 :);
                   have q23 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q15) _ q22 :); (Tropic.Lin.finish q6 q12 true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2)))) (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 11 0))) 2) (Tropic.Pack.spot (Nat.pow 11 3)))) q23 0 (@Tropic.checked q6 q12 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q3) (@And.left _ _ (@bits_est i))) :) :);
                   have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q7 11 rfl rfl) (Classical.byContradiction q25) q28 (Tropic.Mag.twoMark q6 (hnatCast idx)) :);
                   have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 11 rfl rfl) q30 q9 _ q29 q31 :); (Tropic.Mag.finish _ _ q32 :)
                 exact Classical.byContradiction q33)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := X j
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := hlog 2
     let q5 := q2 * q4
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 : (Obj.El (fixed ℝ)) := 1 / 2
     have q9 := Tropic.Op.scaleMul _ _ _ q8 _ _ (Tropic.Op.divRow q7 (Tropic.Step.one q7) 2) (Tropic.Op.oneRow q7)
     let q10 := Tropic.Op.inv q7 2
     let q11 := Tropic.Op.sub q7 q8 q4
     let q12 : (Hy ℝ) := hnatCast idx
     let q13 := Tropic.Op.sub q7 q12 q2
     let q14 : (Tropic.Basis q7) := { base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q10) fun h => q11)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q4) fun h => q13) (Tropic.fork q7 5
       (fun h => q2) fun h => q12)) }
     have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q14 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q10 9 rfl rfl) _ _ q9
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 2 q11 9 rfl rfl) _ _ (Tropic.spot_intro q7 q14 3 q4 9 rfl rfl) _ _ (Tropic.spot_intro q7 q14 0 q8 9 rfl rfl) (Tropic.Op.subRow q7 q8 q4)
     have q17 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
     have q22 := @Iff.mp _ (Tropic.Good q7 true true q13) (Tropic.Op.leSub q7 q12 q2) (@And.left _ _ (@X_est j))
     have q23 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q14 4 q13 9 rfl rfl) q22
     have q27 := fun (q20 : ¬Tropic.Promo q7 true q12 q2) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q14 5 q2 9 rfl rfl) q20 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 9 5))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q14 _ q12 _ (@Tropic.Lin.radd q7 q14 q13 _ (@Tropic.spot_intro q7 q14 4 q13 9 rfl rfl) q2 _
       (@Tropic.spot_intro q7 q14 5 q2 9 rfl rfl) q12 _ (Tropic.spot_intro q7 q14 6 q12 9 rfl rfl) (@Tropic.Op.subRow q7 q12 q2))) _ q24 :);
       (Tropic.Lin.finish q7 q14 true q12 true (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.spot_intro q7 q14 6 q12 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot
          (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) q25 0
          (@Tropic.checked q7 q14 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q12) (@And.left _ _ idx_big)) :)
     have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
     have q31 := fun (q29 : Tropic.Good q7 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (And.left idx_big) (Tropic.Step.of_zero q7 q12 true q29)
     let q32 := Tropic.Step.two q7
     have q34 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
     have q36 := fun (q33 : Tropic.Good q7 false false q10) => Tropic.Op.scalePos _ _ _ _ q34 (Tropic.Step.of_zero _ _ true q33)
     have q40 := fun (q38 : ¬Tropic.Good q7 true false q2) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.sign_cover _ _ q38)
     have q50 := @Iff.mp _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q8 q4) (@And.left _ _ hlog_two)
     have q51 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q14 2 q11 9 rfl rfl) q50
     have q54 := fun (q1 : ¬0 < q5) => have q43 := (fun (q42 : ¬Tropic.Good q7 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q7 _ q5) q42) :); have q48 := (fun (q18 : Tropic.Promo q7 true q10 q4) =>
       have q37 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q18) q36 :); have q46 := (fun (q19 : Tropic.Good q7 true false q4) => have q41 := (Tropic.Step.prod_sign q7 q2 q4 q5 rfl false false
       (Classical.byContradiction q40) q19 :); have q44 := (Tropic.Step.sign_zero _ _ q41 (Classical.byContradiction q43) :); (Tropic.Step.prod_nz q7 q2 q4 q5 rfl (Tropic.Step.cmp_link _ q32 _ _ q28 q31) q37 q44 :) :);
       (Tropic.Step.promo_sign _ _ _ _ q18 (Tropic.Step.sign_cover _ _ q46) :) :); have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q14 3 q4 9 rfl rfl) q48 :); have q52 := (Tropic.Lin.plus q7 q14 true q10
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) q51 :);
       (Tropic.Lin.finish q7 q14 true q10 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 9 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q52) 0 (@Tropic.checked q7 q14 _ 9 rfl rfl)
          (Tropic.Op.scalePos _ _ _ _ q34) :)
     exact Classical.byContradiction q54)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := hlog 2
     let q4 := X i * q3
     let q5 := X j * q3
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 : (Obj.El (fixed ℝ)) := 1 / 2
     have q9 := Tropic.Op.scaleMul _ _ _ q8 _ _ (Tropic.Op.divRow q7 (Tropic.Step.one q7) 2) (Tropic.Op.oneRow q7)
     let q10 := Tropic.Op.inv q7 2
     let q11 := Tropic.Op.sub q7 q8 q3
     let q12 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q10) (Tropic.fork q7 2 (fun h => q11) fun h => q3)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => X i)
       fun h => X j) (Tropic.fork q7 6 (fun h => q5) fun h => q4)) }
     have q13 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q12 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q10 11 rfl rfl) _ _ q9
     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 2 q11 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 0 q8 11 rfl rfl) (Tropic.Op.subRow q7 q8 q3)
     have q15 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
     let q17 := Tropic.Step.two q7
     have q18 := @Iff.mp _ (¬Tropic.Cmp q7 q17 (X j) (X i)) (Iff.refl (¬Grow 2 (X j) (X i))) (X_gap h)
     have q30 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
       (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))))) 11 rfl rfl
     have q37 := @Iff.mp _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q8 q3) (@And.left _ _ hlog_two)
     have q38 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q12 2 q11 11 rfl rfl) q37
     have q40 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
     have q42 := fun (q1 : ¬Much 2 q4 q5) => have q22 := (fun (q21 : ¬Tropic.Cmp q7 q17 q5 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q32 := (fun (q19 : ¬Tropic.Good q7 false false q5) => have q24 := (fun
       (q20 : Tropic.Good q7 false false (X i)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q19 (Tropic.Step.prod_left q7 (X i) q3 q4 rfl q20) :); have q25 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q12 5
       (X j) 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 6 q5 11 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q5) q19 :); have q26 := (Tropic.Mag.negUnit q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) q25 :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 6 q5 11 rfl rfl) _ _
       (Tropic.spot_intro q7 q12 7 q4 11 rfl rfl) (Classical.byContradiction q22) q19 (Tropic.Mag.rootMark q7 q17) :); have q28 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q12 q17 _ (@Tropic.Mag.ofMul q7 q12 _ _
       (Tropic.spot_intro q7 q12 4 (X i) 11 rfl rfl) q3 _ (Tropic.spot_intro q7 q12 3 q3 11 rfl rfl) q4 _ (@Tropic.spot_intro q7 q12 7 q4 11 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q17 q5 q4 (Classical.byContradiction q22) q19))) _ q27 :);
       have q29 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q26) _ q28 :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q12 4 (X i) 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 5
       (X j) 11 rfl rfl) q18 q24 _ q29 q30 :); (Tropic.Mag.finish _ _ q31 :) :); have q34 := (fun (q16 : ¬Tropic.Good q7 false false q3) => Tropic.Step.prod_nz q7 (X j) q3 q5 rfl (Tropic.Step.cmp_z _ _ _ _ q18) q16
       (Classical.byContradiction q32) :); have q35 := (Tropic.Step.of_zero q7 q3 true (Classical.byContradiction q34) :); have q36 := (Tropic.Lin.ofGood q7 q12 true q10 true q3 (Tropic.Pack.spot (Nat.pow 11 3))
       (Tropic.spot_intro q7 q12 3 q3 11 rfl rfl) q35 :); have q39 := (Tropic.Lin.plus q7 q12 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q38 :);
       (Tropic.Lin.finish q7 q12 true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q39) 0 (@Tropic.checked q7 q12 _ 11 rfl rfl)
          (Tropic.Op.scalePos _ _ _ _ q40) :)
     exact Classical.byContradiction q42)

theorem Q_exp (i : ℕ) :
    hexp ((Qbits i : ℝˢ) * hlog 2) = Q i := by
  unfold Q QN
  (suffices q0 : ∀ (capture : ℕ), Real.exp (Nat.cast capture * Real.log (Nat.cast (nat_lit 2))) = Nat.cast (Nat.cast (nat_lit 2) ^ capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := Qbits i
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q6 := hnatCast q4 * hlog 2
      have q7 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast q4) (hlog 2)
      let q16 : (Obj.El (fixed ℕ)) := 2 ^ q4
      have q25 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q11 :); have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q4) _ (fun i =>
        Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q10 q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q6 _ (fun i => Nat.cast (q2 i) * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q13) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q6) _ q14 :);
        have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push q1 _ _ _ _ q4 _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
        (@Transfer.tr_std q1 ℕ _)) q3) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => Nat.cast 2 ^ q2 i) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q16) _ q18 :); have q20 := (Transfer.tr_eq _ _ (hexp q6) (hnatCast q16) _ _ q15 q19 :); have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0 (q2 q21)) :);
        (Transfer.doneBase q1 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
      exact Transfer.doneClose _ _ q25); intro capture)
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_cast

private theorem bits_Q (i j : ℕ) : 0 < Q j ∧ 1 ≺ₐ[(Qbits i : ℝˢ)] Q j := by
  have g := bits_est j
  refine ⟨(lift_fast _ _ g.1 (by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q3 : (Hy ℝ) := hnatCast (Qbits j)
                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                  have q10 := fun (q8 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ g) (Tropic.Step.of_zero q6 q3 true q8)
                                  have q12 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3 }) 0 (Tropic.Step.one q6) 5 rfl rfl
                                  have q13 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3 }) 1 q3 5 rfl rfl
                                  have q14 := @Iff.mp _ (¬Tropic.Cmp q6 (hnatCast idx) q3 (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ g)
                                  have q16 := Tropic.checked q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q3 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                  have q18 := fun (q1 : ¬Much 2 1 q3) => have q7 := (fun (q4 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 (Tropic.Step.one q6)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q4) :); have q11 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q7) q10 :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q12 (Classical.byContradiction q7) q10 (Tropic.Mag.twoMark q6 (hnatCast idx)) :);
                                    have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q14 q11 _ q15 q16 :); (Tropic.Mag.finish _ _ q17 :)
                                  exact Classical.byContradiction q18)) (Q_exp j)).1, ?_⟩
  rw [← X_exp, ← Q_exp]
  apply hexp_gap
  · rw [X_exp]; (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 let q3 : (Hy ℝ) := hnatCast (Qbits i)
                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                 let q7 := Tropic.Step.one q6
                 have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                 let q11 := Tropic.Op.sub q6 2 q3
                 let q12 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h => q11) }
                 have q13 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q12 2 2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q7 11 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 2 11 rfl rfl) (Tropic.Op.subRow q6 2 q3)
                 have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                 have q28 := fun (q26 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@bits_est i)) (Tropic.Step.of_zero q6 q3 true q26)
                 have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (hnatCast idx) q3 q7) (@Iff.refl _) (@And.right _ _ (@bits_est i))
                 have q31 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                 have q33 := fun (q1 : ¬2 ≤ q3) => have q20 := (fun (q18 : ¬Tropic.Good q6 true false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3) (@Tropic.Step.sign_cover q6 q11 q18)) :);
                   have q21 := (Tropic.Lin.ofGood q6 q12 true q3 false q11 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q6 q12 3 q11 11 rfl rfl) (Classical.byContradiction q20) :); have q25 := (fun (q10 : ¬Tropic.Cmp q6
                   (Tropic.Step.two q6) q3 q7) => have q16 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q12 0 q7 11 rfl rfl) q10 :); have q17 := (Tropic.Lin.times q6 q12 true q3 (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 11 0))) q16 2 :); have q22 := (Tropic.Lin.plus q6 q12 true q3 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) q17 (Tropic.Pack.spot (Nat.pow 11 3)) q21 :);
                   have q23 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q15) _ q22 :); (Tropic.Lin.finish q6 q12 true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2)))) (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 11 0))) 2) (Tropic.Pack.spot (Nat.pow 11 3)))) q23 0 (@Tropic.checked q6 q12 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q3) (@And.left _ _ (@bits_est i))) :) :);
                   have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q7 11 rfl rfl) (Classical.byContradiction q25) q28 (Tropic.Mag.twoMark q6 (hnatCast idx)) :);
                   have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 11 rfl rfl) q30 q9 _ q29 q31 :); (Tropic.Mag.finish _ _ q32 :)
                 exact Classical.byContradiction q33)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (Qbits j)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := hlog 2
     let q5 := q2 * q4
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 : (Obj.El (fixed ℝ)) := 1 / 2
     have q9 := Tropic.Op.scaleMul _ _ _ q8 _ _ (Tropic.Op.divRow q7 (Tropic.Step.one q7) 2) (Tropic.Op.oneRow q7)
     let q10 := Tropic.Op.inv q7 2
     let q11 := Tropic.Op.sub q7 q8 q4
     let q12 : (Tropic.Basis q7) := { base := 9, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q10) (Tropic.fork q7 2 (fun h => q11) fun h => q4) }
     have q13 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q12 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q10 9 rfl rfl) _ _ q9
     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 2 q11 9 rfl rfl) _ _ (Tropic.spot_intro q7 q12 3 q4 9 rfl rfl) _ _ (Tropic.spot_intro q7 q12 0 q8 9 rfl rfl) (Tropic.Op.subRow q7 q8 q4)
     have q15 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
     have q20 := fun (q18 : Tropic.Good q7 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q2) (@And.left _ _ g) (Tropic.Step.of_zero q7 q2 true q18)
     have q22 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
     have q24 := fun (q21 : Tropic.Good q7 false false q10) => Tropic.Op.scalePos _ _ _ _ q22 (Tropic.Step.of_zero _ _ true q21)
     have q34 := @Iff.mp _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q8 q4) (@And.left _ _ hlog_two)
     have q35 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q12 2 q11 9 rfl rfl) q34
     have q38 := fun (q1 : ¬0 < q5) => have q28 := (fun (q27 : ¬Tropic.Good q7 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q7 _ q5) q27) :); have q32 := (fun (q16 : Tropic.Promo q7 true q10 q4) => have q25 := (Tropic.Step.cmp_link _
       (Tropic.Step.two q7) _ _ (Tropic.Step.promo_cmp _ _ _ _ q16) q24 :); have q30 := (fun (q17 : Tropic.Good q7 true false q4) => have q26 := (Tropic.Step.prod_sign q7 q2 q4 q5 rfl false false (trop_hnatCast (Qbits j)) q17 :);
       have q29 := (Tropic.Step.sign_zero _ _ q26 (Classical.byContradiction q28) :); (Tropic.Step.prod_nz q7 q2 q4 q5 rfl q20 q25 q29 :) :); (Tropic.Step.promo_sign _ _ _ _ q16 (Tropic.Step.sign_cover _ _ q30) :) :);
       have q33 := (Tropic.Lin.ofNotPromo q7 q12 q10 true q4 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q7 q12 3 q4 9 rfl rfl) q32 :); have q36 := (Tropic.Lin.plus q7 q12 true q10 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 9 3))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) q35 :); (Tropic.Lin.finish q7 q12 true q10 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 1)) 1)))
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 9 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))
                                                                                          (Tropic.Lin.plus _ _ _ _ _ q15 _ q36) 0 (@Tropic.checked q7 q12 _ 9 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q22) :)
     exact Classical.byContradiction q38)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := hlog 2
     let q4 := X i * q3
     let q5 : (Hy ℝ) := hnatCast (Qbits j)
     let q6 := q5 * q3
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     let q10 : (Obj.El (fixed ℝ)) := 1 / 2
     have q11 := Tropic.Op.scaleMul _ _ _ q10 _ _ (Tropic.Op.divRow q8 q9 2) (Tropic.Op.oneRow q8)
     let q12 := Tropic.Op.inv q8 2
     let q13 := Tropic.Op.sub q8 q10 q3
     let q14 : (Tropic.Basis q8) := { base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q12) (Tropic.fork q8 2 (fun h => q13) fun h => q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q9)
       fun h => q5) (Tropic.fork q8 6 (fun h => q6) (Tropic.fork q8 7 (fun h => X i) fun h => q4))) }
     have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q14 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q8 q14 1 q12 13 rfl rfl) _ _ q11
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 2 q13 13 rfl rfl) _ _ (Tropic.spot_intro q8 q14 3 q3 13 rfl rfl) _ _ (Tropic.spot_intro q8 q14 0 q10 13 rfl rfl) (Tropic.Op.subRow q8 q10 q3)
     have q17 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
     have q21 := fun (q19 : Tropic.Good q8 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q5) (@And.left _ _ g) (Tropic.Step.of_zero q8 q5 true q19)
     have q25 := fun (q23 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q23)
     have q40 := @Iff.mp _ (¬Tropic.Cmp q8 (hnatCast idx) q5 q9) (@Iff.refl _) (@And.right _ _ g)
     have q41 := Tropic.checked q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot
       (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))) 13 rfl rfl
     have q48 := @Iff.mp _ (Tropic.Good q8 true true q13) (Tropic.Op.leSub q8 q10 q3) (@And.left _ _ hlog_two)
     have q49 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q14 2 q13 13 rfl rfl) q48
     have q51 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
     have q53 := fun (q1 : ¬Much 2 q4 q6) => have q29 := (fun (q28 : ¬Tropic.Cmp q8 (Tropic.Step.two q8) q6 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q43 := (fun (q22 : ¬Tropic.Good q8 false false q6) =>
       have q26 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q14 5 q5 13 rfl rfl) _ _ (Tropic.spot_intro q8 q14 3 q3 13 rfl rfl) _ _ (Tropic.spot_intro q8 q14 6 q6 13 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q6) q22 :);
       have q27 := (Tropic.Mag.negUnit q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) q26 :);
       have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q22 :); have q31 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q14 7 (X i) 13 rfl rfl) _ _ (Tropic.spot_intro q8 q14 3 q3 13 rfl rfl) _ _
       (Tropic.spot_intro q8 q14 8 q4 13 rfl rfl) rfl q30 :); have q32 := (Tropic.Mag.ofUnit q8 q14 (hnatCast idx) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q27 :); have q33 := (Tropic.Mag.ofUnit _ _ (hnatCast idx) _ q31 :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q14 6 q6 13 rfl rfl) _ _
       (Tropic.spot_intro q8 q14 8 q4 13 rfl rfl) (Classical.byContradiction q29) q22 (Tropic.Mag.twoMark q8 (hnatCast idx)) :); have q37 := (fun (q35 : Tropic.Good q8 false false (X i)) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q29) q22 (Tropic.Step.prod_left q8 (X i) q3 q4 rfl q35) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q14 7 (X i) 13 rfl rfl) _ _ (Tropic.spot_intro q8 q14 4 q9 13 rfl rfl) (And.right
       (X_est i)) q37 (Tropic.Mag.rootMark q8 (hnatCast idx)) :); have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q32 _ q33) _ (Tropic.Mag.plus _ _ _ _ q34 _ q38) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q14 4 q9 13 rfl rfl) _ _ (Tropic.spot_intro q8 q14 5 q5 13 rfl rfl) q40 q25 _ q39 q41 :); (Tropic.Mag.finish _ _ q42 :) :); have q45 := (fun (q18 : ¬Tropic.Good q8 false false q3) =>
       Tropic.Step.prod_nz q8 q5 q3 q6 rfl q21 q18 (Classical.byContradiction q43) :); have q46 := (Tropic.Step.of_zero q8 q3 true (Classical.byContradiction q45) :); have q47 := (Tropic.Lin.ofGood q8 q14 true q12 true q3 (Tropic.Pack.spot
       (Nat.pow 13 3)) (Tropic.spot_intro q8 q14 3 q3 13 rfl rfl) q46 :); have q50 := (Tropic.Lin.plus q8 q14 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q49 :);
       (Tropic.Lin.finish q8 q14 true q12 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 0)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q50) 0 (@Tropic.checked q8 q14 _ 13 rfl rfl)
          (Tropic.Op.scalePos _ _ _ _ q51) :)
     exact Classical.byContradiction q53)

theorem Q_large (i : ℕ) : 0 < Q i ∧ 1 ≺ Q i := by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := Q i
                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                   have q11 := fun (q9 : Tropic.Good q6 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) (@And.left _ _ (@bits_Q i i))
                                                     (Tropic.Step.of_zero q6 q2 true q9)
                                                   have q13 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q2 }) 0 (Tropic.Step.one q6) 5 rfl rfl
                                                   have q14 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q2 }) 1 q2 5 rfl rfl
                                                   have q15 := @Iff.mp _ (¬Tropic.Cmp q6 (hnatCast (Qbits i)) q2 (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@bits_Q i i))
                                                   have q17 := Tropic.checked q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                   have q19 := fun (q1 : ¬(0 < q2 ∧ Much 2 1 q2)) => have q8 := (fun (q4 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q2 (Tropic.Step.one q6)) => have q7 := (@And.intro _ (Much 2 1 q2) (@And.left _ _
                                                     (@bits_Q i i)) (@Iff.mpr _ _ (@Iff.refl _) q4) :); (q1 q7 :) :); have q12 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q8) q11 :);
                                                     have q16 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q13 (Classical.byContradiction q8) q11 (Tropic.Mag.twoMark q6 (hnatCast (Qbits i))) :);
                                                     have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q14 q15 q12 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                                                   exact Classical.byContradiction q19)

theorem Q_pos (i : ℕ) : 0 < Q i := (Q_large i).1

theorem Q_gap {i j : ℕ} (h : i < j) : 1 ≺ₐ[Q i] Q j := by
  rw [← Q_exp, ← Q_exp]
  apply hexp_gap
  · rw [Q_exp]; (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                 have q5 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (Q i)) fun h => Q i) }) 0 2 11 rfl rfl
                 have q6 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (Q i)) fun h => Q i) }) 1
                   (Tropic.Step.one q4) 11 rfl rfl
                 have q7 := Tropic.Lin.rscale _ _ _ _ q5 _ _ q6 _ _ (Tropic.Op.castRow q4 2)
                 have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q5 (@Tropic.Op.subRow q4 _ _))
                 have q9 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q8
                 have q10 := Tropic.Lin.ofSmall _ _ true _ true _ _ q6 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large i)))
                 have q11 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q10 2
                 have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (Q i)) fun h => Q i) }) 2
                   (Tropic.Op.sub q4 2 (Q i)) 11 rfl rfl
                 have q20 := fun (q1 : ¬2 ≤ Q i) => have q14 := (fun (q12 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 2 (Q i))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q12)) :);
                   have q16 := (Tropic.Lin.ofGood _ _ _ (Q i) _ _ _ q15 (Classical.byContradiction q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.spot (Nat.pow 11 2)) q16 :); have q18 := (Tropic.Lin.plus _ _ _ _ _
                   (Tropic.Lin.ofZero _ _ true (Q i) _ q9) _ q17 :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2
                                                                        (Q i)) fun h => Q i) }) true (Q i) true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot (Nat.pow 11 2)))) q18 0
                                                                        (@Tropic.checked q4 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@And.left _ _ (@Q_large i))) :)
                 exact Classical.byContradiction q20)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (Qbits j)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := hlog 2
     let q5 := q2 * q4
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 : (Obj.El (fixed ℝ)) := 1 / 2
     have q9 := Tropic.Op.scaleMul _ _ _ q8 _ _ (Tropic.Op.divRow q7 (Tropic.Step.one q7) 2) (Tropic.Op.oneRow q7)
     let q10 := Tropic.Op.inv q7 2
     let q11 := Tropic.Op.sub q7 q8 q4
     let q12 : (Tropic.Basis q7) := { base := 9, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q10) (Tropic.fork q7 2 (fun h => q11) fun h => q4) }
     have q13 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q12 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q10 9 rfl rfl) _ _ q9
     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 2 q11 9 rfl rfl) _ _ (Tropic.spot_intro q7 q12 3 q4 9 rfl rfl) _ _ (Tropic.spot_intro q7 q12 0 q8 9 rfl rfl) (Tropic.Op.subRow q7 q8 q4)
     have q15 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
     have q20 := fun (q18 : Tropic.Good q7 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q2) (@And.left _ _ (@bits_est j)) (Tropic.Step.of_zero q7 q2 true q18)
     have q22 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
     have q24 := fun (q21 : Tropic.Good q7 false false q10) => Tropic.Op.scalePos _ _ _ _ q22 (Tropic.Step.of_zero _ _ true q21)
     have q34 := @Iff.mp _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q8 q4) (@And.left _ _ hlog_two)
     have q35 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q12 2 q11 9 rfl rfl) q34
     have q38 := fun (q1 : ¬0 < q5) => have q28 := (fun (q27 : ¬Tropic.Good q7 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q7 _ q5) q27) :); have q32 := (fun (q16 : Tropic.Promo q7 true q10 q4) => have q25 := (Tropic.Step.cmp_link _
       (Tropic.Step.two q7) _ _ (Tropic.Step.promo_cmp _ _ _ _ q16) q24 :); have q30 := (fun (q17 : Tropic.Good q7 true false q4) => have q26 := (Tropic.Step.prod_sign q7 q2 q4 q5 rfl false false (trop_hnatCast (Qbits j)) q17 :);
       have q29 := (Tropic.Step.sign_zero _ _ q26 (Classical.byContradiction q28) :); (Tropic.Step.prod_nz q7 q2 q4 q5 rfl q20 q25 q29 :) :); (Tropic.Step.promo_sign _ _ _ _ q16 (Tropic.Step.sign_cover _ _ q30) :) :);
       have q33 := (Tropic.Lin.ofNotPromo q7 q12 q10 true q4 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q7 q12 3 q4 9 rfl rfl) q32 :); have q36 := (Tropic.Lin.plus q7 q12 true q10 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 9 3))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) q35 :); (Tropic.Lin.finish q7 q12 true q10 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 1)) 1)))
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 9 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))
                                                                                          (Tropic.Lin.plus _ _ _ _ _ q15 _ q36) 0 (@Tropic.checked q7 q12 _ 9 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q22) :)
     exact Classical.byContradiction q38)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Hy ℝ) := hnatCast (Qbits i)
     let q4 := hlog 2
     let q5 : (Hy ℝ) := hnatCast (Qbits j)
     let q6 := q5 * q4
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     let q10 : (Obj.El (fixed ℝ)) := 1 / 2
     have q11 := Tropic.Op.scaleMul _ _ _ q10 _ _ (Tropic.Op.divRow q8 q9 2) (Tropic.Op.oneRow q8)
     let q12 := Tropic.Op.inv q8 2
     let q13 := Tropic.Op.sub q8 q10 q4
     let q14 : (Tropic.Basis q8) := { base := 15, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q12) (Tropic.fork q8 2 (fun h => q13) (Tropic.fork q8 3 (fun h => q4) fun h => q9))) (Tropic.fork q8 6
       (Tropic.fork q8 5 (fun h => q5) fun h => q6) (Tropic.fork q8 7 (fun h => q3) (Tropic.fork q8 8 (fun h => q3 * q4) fun h => Tropic.Step.cost q8 q3))) }
     have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q14 0 q10 15 rfl rfl) _ _ (Tropic.spot_intro q8 q14 1 q12 15 rfl rfl) _ _ q11
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q8 q14 3 q4 15 rfl rfl) _ _ (Tropic.spot_intro q8 q14 0 q10 15 rfl rfl) (Tropic.Op.subRow q8 q10 q4)
     have q17 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
     have q19 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q5 q9) (@Iff.refl _) (bits_gap h)
     have q23 := fun (q21 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q21)
     have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q14 4 q9 15 rfl rfl)
     let q28 := Tropic.Step.two q8
     have q34 := Tropic.Mag.ofUnit _ _ q3 _ q24
     have q36 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q14 9 _ 15 rfl rfl) (Tropic.Mag.rootMark q8 q3)
     have q40 := Tropic.spot_intro q8 q14 9 (Tropic.Step.cost q8 q3) 15 rfl rfl
     have q44 := Tropic.checked q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))))) 15 rfl rfl
     have q51 := @Iff.mp _ (Tropic.Good q8 true true q13) (Tropic.Op.leSub q8 q10 q4) (@And.left _ _ hlog_two)
     have q52 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q14 2 q13 15 rfl rfl) q51
     have q54 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
     have q56 := fun (q1 : ¬Much 2 (q3 * q4) q6) => have q29 := (fun (q27 : ¬Tropic.Cmp q8 q28 q6 (q3 * q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q46 := (fun (q20 : ¬Tropic.Good q8 false false q6) =>
       have q25 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q14 5 q5 15 rfl rfl) _ _ (Tropic.spot_intro q8 q14 3 q4 15 rfl rfl) _ _ (Tropic.spot_intro q8 q14 6 q6 15 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q6) q20 :);
       have q26 := (Tropic.Mag.negUnit q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q25 :);
       have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q20 :); have q31 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q14 7 q3 15 rfl rfl) _ _ (Tropic.spot_intro q8 q14 3 q4 15 rfl rfl) _ _
       (@Tropic.spot_intro q8 q14 8 _ 15 rfl rfl) rfl q30 :); have q32 := (Tropic.Mag.ofUnit q8 q14 q3 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 3)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) q26 :); have q33 := (Tropic.Mag.ofUnit _ _ q3 _ q31 :); have q35 := (Tropic.Mag.plus _ _ _ _ q32 _ q33 :); have q39 := (fun (q37 : Tropic.Good q8 false false q3) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q20 (@Tropic.Step.prod_left q8 q3 q4 _ rfl q37) :); have q41 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q8 q14 7 q3 15 rfl rfl) _ _ q40
       (Tropic.Step.cost_lb q8 q3) q39 (Tropic.Mag.twoMark q8 q3) :); have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q14 q3 q28 q6 _ (Tropic.spot_intro q8 q14 6 q6 15 rfl rfl) _ _ (@Tropic.spot_intro q8 q14 8 _ 15 rfl rfl)
       (Classical.byContradiction q29) q20 (@Tropic.Mag.twoMark q8 q3)) _ (Tropic.Mag.plus _ _ _ _ q36 _ q41) :); have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) _ q42 :);
       have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q14 4 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q14 5 q5 15 rfl rfl) q19 q23 _ q43 q44 :); (Tropic.Mag.finish _ _ q45 :) :); have q48 := (fun
       (q18 : ¬Tropic.Good q8 false false q4) => Tropic.Step.prod_nz q8 q5 q4 q6 rfl (Tropic.Step.cmp_z _ _ _ _ q19) q18 (Classical.byContradiction q46) :); have q49 := (Tropic.Step.of_zero q8 q4 true (Classical.byContradiction q48) :);
       have q50 := (Tropic.Lin.ofGood q8 q14 true q12 true q4 (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q8 q14 3 q4 15 rfl rfl) q49 :); have q53 := (Tropic.Lin.plus q8 q14 true q12 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 3))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q52 :); (Tropic.Lin.finish q8 q14 true q12 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 15 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 15 2))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q53) 0 (@Tropic.checked q8 q14 _ 15 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q54) :)
     exact Classical.byContradiction q56)

theorem hlog_Q (i : ℕ) : hlog (Q i) = (Qbits i : ℝˢ) * hlog 2 := by
  rw [← Q_exp]; (suffices q0 : ∀ (capture : ℕ), Real.log (Real.exp (Nat.cast capture * Real.log (Nat.cast (nat_lit 2)))) = Nat.cast capture * Real.log (Nat.cast (nat_lit 2)) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q4 := Qbits i
                    have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q6 := hnatCast q4 * hlog 2
                    let q7 := hexp q6
                    have q8 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast q4) (hlog 2)
                    have q24 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
                      have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q12 :); have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                      (hnatCast q4) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q11 q13 :);
                      have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _ (fun i => Nat.cast (q2 i) * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q14) :);
                      have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q6) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Real.exp (Nat.cast (q2 i) * Real.log (Nat.cast 2)))
                      (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q7) _ q17 :); have q19 := (Transfer.tr_eq _ _ (hlog q7) _ _ _ q18 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q14) :);
                      have q21 := (Transfer.finish _ _ q19 (fun (q20 : ShelfModel.Sample) => q0 (q2 q20)) :); (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                    exact Transfer.doneClose _ _ q24); intro capture); exact Real.log_exp _

theorem logQ_large (i : ℕ) :
    0 < hlog (Q i) ∧ 1 ≺ hlog (Q i) ∧ 1 ≺ₐ[hlog (Q i)] Q 0 := by
  rw [hlog_Q]; (set_option backward.isDefEq.respectTransparency false in
                let q2 : (Hy ℝ) := hnatCast (Qbits i)
                have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                let q4 := hlog 2
                let q5 := q2 * q4
                let q6 := Q 0
                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                let q9 := Tropic.Step.one q8
                let q10 : (Obj.El (fixed ℝ)) := 1 / 2
                have q11 := Tropic.Op.scaleMul _ _ _ q10 _ _ (Tropic.Op.divRow q8 q9 2) (Tropic.Op.oneRow q8)
                let q12 := Tropic.Op.inv q8 2
                let q13 := Tropic.Op.sub q8 q10 q4
                let q14 := Tropic.Step.cost q8 q5
                let q15 := Tropic.Op.sub q8 q4 q9
                let q16 : (Tropic.Basis q8) := { base := 15, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q12) (Tropic.fork q8 2 (fun h => q13) (Tropic.fork q8 3 (fun h => q4) fun h => q9)))
                                                   (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q14) (Tropic.fork q8 6 (fun h => q2) fun h => q5)) (Tropic.fork q8 8 (fun h => q15) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 q2)
                  fun h => q6))) }
                have q17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q16 0 q10 15 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 q12 15 rfl rfl) _ _ q11
                have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q8 q16 3 q4 15 rfl rfl) _ _ (Tropic.spot_intro q8 q16 0 q10 15 rfl rfl) (Tropic.Op.subRow q8 q10 q4)
                have q19 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
                have q23 := fun (q21 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q21)
                let q25 := Tropic.Step.zero q8
                have q29 := fun (q27 : Tropic.Good q8 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q8 true true q2) (Tropic.Op.ltNot q8 q25 q2) (@And.left _ _ (@bits_est i)) (Tropic.Step.of_zero q8 q2 true q27)
                have q31 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                have q33 := fun (q30 : Tropic.Good q8 false false q12) => Tropic.Op.scalePos _ _ _ _ q31 (Tropic.Step.of_zero _ _ true q30)
                let q34 := Tropic.Step.two q8
                have q45 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q16 4 q9 15 rfl rfl)
                have q46 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (hnatCast idx) _ q45) 2
                have q48 := Tropic.Mag.ofUnit _ _ (hnatCast idx) _ (Tropic.Mag.negUnit _ _ _ q45)
                have q51 := fun (q49 : Tropic.Good q8 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q49)
                have q62 := Tropic.checked q8 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 1)))
                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) 1))) 15 rfl rfl
                have q64 := fun (q58 : ¬Tropic.Cmp q8 q34 q9 q12) => have q59 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q16 1 q12 15 rfl rfl) q58 :); have q60 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 15 1))) q59 2 :); have q61 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q16 _ q9 _ (@Tropic.Lin.rscale q8 q16 q12 _ (Tropic.spot_intro q8 q16 1 q12 15 rfl rfl) q9 _
                  (Tropic.spot_intro q8 q16 4 q9 15 rfl rfl) 2 1 q31)) _ q60 :); (Tropic.Lin.finish q8 q16 true q9 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q8 q16 4 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 1))) (Tropic.Pack.times
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2)) q61 0 q62 (Tropic.Step.pos_one q8) :)
                have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 4 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 q12 15 rfl rfl) (Classical.byContradiction q64) q23 (Tropic.Mag.twoMark q8 (hnatCast idx))
                have q69 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q45)
                have q81 := fun (q79 : Tropic.Good q8 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q8 true true q6) (Tropic.Op.ltNot q8 q25 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q6 true q79)
                have q82 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q45)
                have q84 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q16 9 _ 15 rfl rfl) (Tropic.Mag.rootMark q8 q2)
                have q87 := @Iff.mp (q4 ≤ 1) (Tropic.Good q8 true true q15) (Tropic.Op.leSub q8 q4 q9) (@And.right _ _ hlog_two)
                have q88 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q8 q16 8 q15 15 rfl rfl) q87
                have q101 := @Iff.mp _ (Tropic.Good q8 true true q13) (Tropic.Op.leSub q8 q10 q4) (@And.left _ _ hlog_two)
                have q102 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q16 2 q13 15 rfl rfl) q101
                have q105 := fun (q1 : ¬(0 < q5 ∧ Much 2 1 q5 ∧ Much q5 1 q6)) => have q99 := (fun (q20 : Tropic.Promo q8 true q12 q4) => have q35 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q20) q33 :);
                  have q38 := (fun (q36 : ¬Tropic.Good q8 true false q4) => Tropic.Step.promo_sign _ _ _ _ q20 (Tropic.Step.sign_cover _ _ q36) :); have q39 := (Tropic.Step.prod_sign q8 q2 q4 q5 rfl false false (trop_hnatCast (Qbits i))
                  (Classical.byContradiction q38) :); have q41 := (fun (q26 : Tropic.Good q8 true true q5) => Tropic.Step.prod_nz q8 q2 q4 q5 rfl q29 q35 (Tropic.Step.sign_zero _ _ q39 q26) :); have q42 := (@Iff.mpr (0 < q5)
                  (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 q25 q5) q41 :); have q47 := (Tropic.Mag.ofUnit _ _ (hnatCast idx) _ (@Tropic.Mag.negUnit q8 q16 _ (@Tropic.Mag.ofMul q8 q16 q2 _
                  (Tropic.spot_intro q8 q16 6 q2 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q16 3 q4 15 rfl rfl) q5 _ (@Tropic.spot_intro q8 q16 7 q5 15 rfl rfl) rfl (@Tropic.Step.prod_nz q8 q2 q4 q5 rfl q29 q35))) :);
                  have q56 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q16 7 q5 15 rfl rfl) _ _ (Tropic.spot_intro q8 q16 5 q14 15 rfl rfl) (Tropic.Step.cost_lb q8 q5) (Tropic.Step.prod_nz q8 q2 q4 q5 rfl q29 q35)
                  (Tropic.Mag.twoMark q8 (hnatCast idx)) :); have q57 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q16 1 q12 15 rfl rfl) _ _ (Tropic.spot_intro q8 q16 3 q4 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q20) q33
                  (Tropic.Mag.twoMark q8 (hnatCast idx)) :); have q66 := (Tropic.Mag.plus _ _ _ _ q56 _ (Tropic.Mag.plus _ _ _ _ q57 _ q65) :); have q68 := (fun (q44 : Tropic.Cmp q8 q34 q14 q9) => have q52 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q8 q16 5 q14 15 rfl rfl) _ _ (Tropic.spot_intro q8 q16 4 q9 15 rfl rfl) q44 q51 (Tropic.Mag.twoMark q8 (hnatCast idx)) :); have q53 := (Tropic.Mag.forceMark _ _ _ _ _
                  (Tropic.spot_intro q8 q16 5 q14 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q48 _ q52) (@Tropic.checked q8 q16 _ 15 rfl rfl) :); have q54 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q16 5 q14 15 rfl rfl) q53 :);
                  have q55 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q47 _ q54) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 4 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q16 6 q2 15 rfl rfl)
                  (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@bits_est i))) q23 _ (Tropic.Mag.plus _ _ _ _ q55 _ q66) (@Tropic.checked q8 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :) :); have q75 := (fun
                  (q43 : Tropic.Cmp q8 q34 q5 q9) => have q70 := (Tropic.Mag.plus _ _ _ _ q69 _ (@Tropic.Mag.plus q8 q16 q34 _ (@Tropic.Mag.weak q8 q16 q34 q34 q5 _ (Tropic.spot_intro q8 q16 7 q5 15 rfl rfl) q9 _
                  (Tropic.spot_intro q8 q16 4 q9 15 rfl rfl) q43 (Tropic.Step.prod_nz q8 q2 q4 q5 rfl q29 q35) (@Tropic.Mag.rootMark q8 q34)) _ (@Tropic.Mag.weak q8 q16 q34 q34 q14 _ (Tropic.spot_intro q8 q16 5 q14 15 rfl rfl) q5 _
                  (Tropic.spot_intro q8 q16 7 q5 15 rfl rfl) (@Tropic.Step.cost_ub q8 q5 q68) q51 (@Tropic.Mag.rootMark q8 q34))) :); have q71 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q16 5 q14 15 rfl rfl) _ q70
                  (@Tropic.checked q8 q16 _ 15 rfl rfl) :); have q72 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q16 5 q14 15 rfl rfl) q71 :); have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q45) _ q72 :);
                  have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 4 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q16 5 q14 15 rfl rfl) q68 q23 _ q73 (@Tropic.checked q8 q16 _ 15 rfl rfl) :);
                  (Tropic.Mag.finish _ _ q74 :) :); have q76 := (@Iff.mpr _ (¬Tropic.Cmp q8 q34 q5 q9) (Iff.refl (¬Grow 2 q5 1)) q75 :); have q78 := (fun (q24 : ¬Tropic.Cmp q8 q5 q6 q9) => have q77 := (@And.intro (Much 2 1 q5)
                  (Much q5 1 q6) q76 (@Iff.mpr _ _ (@Iff.refl _) q24) :); (q1 (And.intro q42 q77) :) :); have q83 := (Tropic.Mag.plus _ _ _ _ q82 _ (@Tropic.Mag.plus q8 q16 q2 _ (@Tropic.Mag.ofUnit q8 q16 q2 _ (@Tropic.Mag.ofMul q8 q16 q2 _
                  (Tropic.spot_intro q8 q16 6 q2 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q16 3 q4 15 rfl rfl) q5 _ (Tropic.spot_intro q8 q16 7 q5 15 rfl rfl) rfl (Tropic.Step.prod_nz q8 q2 q4 q5 rfl q29 q35))) _
                  (@Tropic.Mag.weak q8 q16 q2 q34 q14 _ (Tropic.spot_intro q8 q16 5 q14 15 rfl rfl) q5 _ (Tropic.spot_intro q8 q16 7 q5 15 rfl rfl) (@Tropic.Step.cost_ub q8 q5 q68) q51 (@Tropic.Mag.twoMark q8 q2))) :); have q92 := (fun
                  (q85 : ¬Tropic.Cmp q8 q34 q4 q9) => have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q16 4 q9 15 rfl rfl) q85 :); have q89 := (Tropic.Lin.plus q8 q16 true q4 (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 15 4))) q86 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q16 _ q4 _ (@Tropic.Lin.radd q8 q16 q15 _
                  (@Tropic.spot_intro q8 q16 8 q15 15 rfl rfl) q9 _ (Tropic.spot_intro q8 q16 4 q9 15 rfl rfl) q4 _ (Tropic.spot_intro q8 q16 3 q4 15 rfl rfl) (@Tropic.Op.subRow q8 q4 q9))) _ q89 :); (Tropic.Lin.finish q8 q16 true q4 true
                  (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q8 q16 3 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) q90 0 (@Tropic.checked q8 q16 _ 15 rfl rfl)
                  (Tropic.Step.promo_sign _ _ _ _ q20) :) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 3 q4 15 rfl rfl) _ _ (Tropic.spot_intro q8 q16 4 q9 15 rfl rfl) (Classical.byContradiction q92) q35
                  (Tropic.Mag.twoMark q8 q2) :); have q94 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q16 q2 q34 q2 _ (Tropic.spot_intro q8 q16 6 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 9 _ 15 rfl rfl)
                  (@Tropic.Step.cost_lb q8 q2) q29 (@Tropic.Mag.twoMark q8 q2)) _ q93 :); have q95 := (Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q84 _ q94) :); have q96 := (Tropic.Mag.forceMark _ _ _ _ _
                  (Tropic.spot_intro q8 q16 5 q14 15 rfl rfl) _ q95 (@Tropic.checked q8 q16 _ 15 rfl rfl) :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 10 q6 15 rfl rfl) _ _
                  (Tropic.spot_intro q8 q16 4 q9 15 rfl rfl) (Classical.byContradiction q78) q81 q96 :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 4 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q16 10 q6 15 rfl rfl)
                  (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@bits_Q i _))) q23 _ q97 (@Tropic.checked q8 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :) :); have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                  (Tropic.spot_intro q8 q16 3 q4 15 rfl rfl) q99 :); have q103 := (Tropic.Lin.plus q8 q16 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q102 :);
                  (Tropic.Lin.finish q8 q16 true q12 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 15 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q103) 0
                     (@Tropic.checked q8 q16 _ 15 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q31) :)
                exact Classical.byContradiction q105)

theorem logQ_gap {i j : ℕ} (h : i < j) :
    1 ≺ₐ[hlog (Q i)] hlog (Q j) := by
  rw [hlog_Q, hlog_Q]; (set_option backward.isDefEq.respectTransparency false in
                        let q2 : (Hy ℝ) := hnatCast (Qbits i)
                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q4 := hlog 2
                        let q5 := q2 * q4
                        let q6 := hnatCast (Qbits j) * q4
                        have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                        let q9 := Tropic.Step.one q8
                        have q10 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q8 q9 2) (Tropic.Op.oneRow q8)
                        let q11 := Tropic.Op.inv q8 2
                        let q12 := Tropic.Step.cost q8 q5
                        let q13 : (Tropic.Basis q8) := { base := 17, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => 1 / 2) (Tropic.fork q8 1 (fun h => q11) fun h => Tropic.Op.sub q8 (1 / 2) q4)) (Tropic.fork q8 3
                                                           (fun h => q4) (Tropic.fork q8 4 (fun h => q9) fun h => q12))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => hnatCast (Qbits j)) (Tropic.fork q8 7 (fun h => q6) fun h =>
                          Tropic.Op.sub q8 q4 q9)) (Tropic.fork q8 9 (fun h => q2) (Tropic.fork q8 10 (fun h => q5) fun h => Tropic.Step.cost q8 q2))) }
                        have q14 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q13 0 (1 / 2) 17 rfl rfl) _ _ (Tropic.spot_intro q8 q13 1 q11 17 rfl rfl) _ _ q10
                        have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q13 2 _ 17 rfl rfl) _ _ (Tropic.spot_intro q8 q13 3 q4 17 rfl rfl) _ _ (Tropic.spot_intro q8 q13 0 (1 / 2) 17 rfl rfl) (Tropic.Op.subRow q8 (1 / 2) q4)
                        have q16 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                        have q18 := Tropic.spot_intro q8 q13 6 (hnatCast (Qbits j)) 17 rfl rfl
                        have q21 := fun (q19 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q19)
                        let q23 := Tropic.Step.two q8
                        have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q13 4 q9 17 rfl rfl)
                        have q25 := @Iff.mp _ (¬Tropic.Cmp q8 q2 (hnatCast (Qbits j)) q9) (@Iff.refl _) (bits_gap h)
                        have q27 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                        have q29 := fun (q26 : Tropic.Good q8 false false q11) => Tropic.Op.scalePos _ _ _ _ q27 (Tropic.Step.of_zero _ _ true q26)
                        have q34 := Tropic.Mag.ofUnit _ _ q2 _ q24
                        have q37 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q24)
                        have q40 := fun (q38 : Tropic.Good q8 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
                        have q49 := Tropic.checked q8 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                          (Nat.pow 17 4)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) 1))) 17 rfl rfl
                        have q51 := fun (q45 : ¬Tropic.Cmp q8 q23 q9 q11) => have q46 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q13 1 q11 17 rfl rfl) q45 :); have q47 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 17 1))) q46 2 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q13 _ q9 _ (@Tropic.Lin.rscale q8 q13 q11 _ (Tropic.spot_intro q8 q13 1 q11 17 rfl rfl) q9 _
                          (Tropic.spot_intro q8 q13 4 q9 17 rfl rfl) 2 1 q27)) _ q47 :); (Tropic.Lin.finish q8 q13 true q9 true (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q8 q13 4 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 4)) 1)))
                                                                                            (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) 2)) q48 0 q49 (Tropic.Step.pos_one q8) :)
                        have q52 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 4 q9 17 rfl rfl) _ _ (Tropic.spot_intro q8 q13 1 q11 17 rfl rfl) (Classical.byContradiction q51) q21 (Tropic.Mag.twoMark q8 q2)
                        have q59 := Tropic.Mag.scaleLB _ _ q2 _ _ (Tropic.spot_intro q8 q13 5 q12 17 rfl rfl)
                        have q63 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q13 11 _ 17 rfl rfl) (Tropic.Mag.rootMark q8 q2)
                        have q70 := Tropic.spot_intro q8 q13 8 (Tropic.Op.sub q8 q4 q9) 17 rfl rfl
                        have q71 := @Iff.mp (q4 ≤ 1) (Tropic.Good q8 true true (Tropic.Op.sub q8 q4 q9)) (Tropic.Op.leSub q8 q4 q9) (@And.right _ _ hlog_two)
                        have q86 := Tropic.spot_intro q8 q13 2 (Tropic.Op.sub q8 (1 / 2) q4) 17 rfl rfl
                        have q87 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (1 / 2) q4)) (Tropic.Op.leSub q8 (1 / 2) q4) (@And.left _ _ hlog_two)
                        have q90 := fun (q1 : ¬Much q5 1 q6) => have q36 := (fun (q35 : ¬Tropic.Cmp q8 q5 q6 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q84 := (fun (q17 : Tropic.Promo q8 true q11 q4) =>
                          have q30 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q17) q29 :); have q31 := (Tropic.Step.prod_nz q8 (hnatCast (Qbits j)) q4 q6 rfl (Tropic.Step.cmp_z _ _ _ _ q25) q30 :);
                          have q32 := (Tropic.Mag.ofMul _ _ _ _ q18 _ _ (Tropic.spot_intro q8 q13 3 q4 17 rfl rfl) _ _ (Tropic.spot_intro q8 q13 7 q6 17 rfl rfl) rfl q31 :); have q33 := (Tropic.Mag.ofUnit _ _ q2 _
                          (Tropic.Mag.negUnit _ _ _ q32) :); have q44 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q8 q13 1 q11 17 rfl rfl) _ _ (Tropic.spot_intro q8 q13 3 q4 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q17) q29
                          (Tropic.Mag.twoMark q8 q2) :); have q56 := (fun (q22 : Tropic.Cmp q8 q23 q12 q9) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 5 q12 17 rfl rfl) _ _
                          (Tropic.spot_intro q8 q13 4 q9 17 rfl rfl) q22 q40 (Tropic.Mag.twoMark q8 q2) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q13 5 q12 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q37 _ q41)
                          (@Tropic.checked q8 q13 _ 17 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 7 q6 17 rfl rfl) _ _ (Tropic.spot_intro q8 q13 4 q9 17 rfl rfl)
                          (Classical.byContradiction q36) q31 q42 :); have q53 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q44 _ q52) :); have q54 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q34 _ q33) _ q53 :);
                          have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q13 4 q9 17 rfl rfl) _ _ q18 (@Iff.mp _ _ (@Iff.refl _) (@bits_gap i j h)) q21 _ q54 (@Tropic.checked q8 q13 _ 17 rfl rfl) :);
                          (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q56) q40 :); have q58 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q13 9 q2 17 rfl rfl) _ _
                          (Tropic.spot_intro q8 q13 3 q4 17 rfl rfl) _ _ (Tropic.spot_intro q8 q13 10 q5 17 rfl rfl) rfl q57 :); have q60 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q8 q13 5 q12 17 rfl rfl) _ _
                          (Tropic.spot_intro q8 q13 10 q5 17 rfl rfl) (Tropic.Step.cost_ub _ _ q56) q40 (Tropic.Mag.twoMark q8 q2) :); have q61 := (Tropic.Mag.ofUnit _ _ q2 _ q58 :); have q62 := (Tropic.Mag.plus _ _ _ _ q59 _ q60 :);
                          have q66 := (fun (q64 : Tropic.Good q8 false false q2) => Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q56) q40 (Tropic.Step.prod_left q8 q2 q4 q5 rfl q64) :); have q67 := (Tropic.Mag.weak _ _ _ q23 _ _
                          (Tropic.spot_intro q8 q13 9 q2 17 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 11 _ 17 rfl rfl) (Tropic.Step.cost_lb q8 q2) q66 (Tropic.Mag.twoMark q8 q2) :); have q75 := (fun (q68 : ¬Tropic.Cmp q8 q23 q4 q9) =>
                          have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q13 4 q9 17 rfl rfl) q68 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q69 (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q70 q71) :); have q73 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q13 _ q4 _ (@Tropic.Lin.radd q8 q13 _ _
                          (@Tropic.spot_intro q8 q13 8 _ 17 rfl rfl) q9 _ (Tropic.spot_intro q8 q13 4 q9 17 rfl rfl) q4 _ (Tropic.spot_intro q8 q13 3 q4 17 rfl rfl) (@Tropic.Op.subRow q8 q4 q9))) _ q72 :);
                          (Tropic.Lin.finish q8 q13 true q4 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q8 q13 3 q4 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8))
                          (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 17 8))))) q73 0 (@Tropic.checked q8 q13 _ 17 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q17) :) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 3 q4 17 rfl rfl) _ _
                          (Tropic.spot_intro q8 q13 4 q9 17 rfl rfl) (Classical.byContradiction q75) q30 (Tropic.Mag.twoMark q8 q2) :); have q77 := (Tropic.Mag.plus _ _ _ _ q63 _ (Tropic.Mag.plus _ _ _ _ q67 _ q76) :);
                          have q78 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q13 q2 _ q37 _ (@Tropic.Mag.plus q8 q13 q2 _ q61 _ q60)) _ q77 :); have q79 := (Tropic.Mag.forceMark _ _ _ _ _
                          (Tropic.spot_intro q8 q13 5 q12 17 rfl rfl) _ q78 (@Tropic.checked q8 q13 _ 17 rfl rfl) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 7 q6 17 rfl rfl) _ _
                          (Tropic.spot_intro q8 q13 4 q9 17 rfl rfl) (Classical.byContradiction q36) q31 q79 :); have q81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q33 _ q80) _ (@Tropic.Mag.plus q8 q13 q2 _ q63 _ q67) :);
                          have q82 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q62) _ q81 :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q13 4 q9 17 rfl rfl) _ _ q18 (@Iff.mp _ _ (@Iff.refl _)
                          (@bits_gap i j h)) q21 _ q82 (@Tropic.checked q8 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q13 3 q4 17 rfl rfl) q84 :);
                          have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q86 q87) :);
                          (Tropic.Lin.finish q8 q13 true q11 true (Tropic.Pack.spot (Nat.pow 17 1)) (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 17 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))
                             (Tropic.Lin.plus _ _ _ _ _ q16 _ q88) 0 (@Tropic.checked q8 q13 _ 17 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q27) :)
                        exact Classical.byContradiction q90)

theorem QN_cast (i : ℕ) : (QN i : ℝˢ) = Q i := rfl

theorem Qbits_cmp (i : ℕ) :
    hlog (Q i) ≤ (Qbits i : ℝˢ) ∧ (Qbits i : ℝˢ) ≤ 2 * hlog (Q i) := by
  rw [hlog_Q]
  have g : 0 ≤ (Qbits i : ℝˢ) := (bits_est i).1.le
  constructor
  · simpa using mul_le_mul_of_nonneg_left hlog_two.2 g
  · rw [← div_le_iff₀' (by norm_num : (0 : ℝˢ) < 2), ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hlog_two.1 g

theorem QN_pos (i : ℕ) : 0 < QN i := by
  exact_mod_cast (show (0 : ℝˢ) < QN i from Q_pos i)

theorem Q_strictMono : StrictMono Q := by intro _ _ h; (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 qi2
                                                        let q2 := Q qi1
                                                        let q3 := Q qi2
                                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                        let q7 := Tropic.Step.one q6
                                                        have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                        let q10 := Tropic.Op.sub q6 q3 q2
                                                        let q11 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3
                                                          (fun h => q2) fun h => q10)) }
                                                        have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q11 0 q7 9 rfl rfl)
                                                        have q13 := Tropic.spot_intro q6 q11 2 (Tropic.Step.cost q6 q2) 9 rfl rfl
                                                        have q14 := Tropic.Mag.marked q6 q11 q2 q2 (Tropic.Pack.spot (Nat.pow 9 2)) q13 (Tropic.Mag.rootMark q6 q2)
                                                        have q15 := Tropic.Mag.ofUnit q6 q11 q2 (Tropic.Pack.spot (Nat.pow 9 0)) q12
                                                        let q17 := Tropic.Step.zero q6
                                                        have q19 := fun (q16 : Tropic.Good q6 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q17 q2) (And.left (Q_large qi1))
                                                          (Tropic.Step.of_zero q6 q2 true q16)
                                                        let q20 := Tropic.Step.two q6
                                                        have q21 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q6 q11 3 q2 9 rfl rfl) _ _ q13 (Tropic.Step.cost_lb q6 q2) q19 (Tropic.Mag.twoMark q6 q2)
                                                        have q35 := fun (q33 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 q17 q3) (And.left (Q_large qi2))
                                                          (Tropic.Step.of_zero q6 q3 true q33)
                                                        have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q3 q7) (Iff.refl (¬Grow q2 q3 1)) (Q_gap h)
                                                        have q39 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                        have q41 := fun (q1 : ¬q2 < q3) => have q26 := (fun (q24 : ¬Tropic.Op.le q6 q3 q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 q2 q3) q24) :); have q27 := (@Iff.mp _
                                                          (Tropic.Good q6 true true q10) (Tropic.Op.leSub q6 q3 q2) (Classical.byContradiction q26) :); have q28 := (Tropic.Lin.ofGood q6 q11 true q3 true q10 (Tropic.Pack.spot (Nat.pow 9 4))
                                                          (Tropic.spot_intro q6 q11 4 q10 9 rfl rfl) q27 :); have q32 := (fun (q22 : ¬Tropic.Cmp q6 q20 q3 q2) => have q23 := (Tropic.Lin.ofSmall q6 q11 true q3 true q2 (Tropic.Pack.spot
                                                          (Nat.pow 9 3)) (Tropic.spot_intro q6 q11 3 q2 9 rfl rfl) q22 :); have q29 := (Tropic.Lin.plus q6 q11 true q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q23 (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 9 4))) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q3 _ (@Tropic.Lin.radd q6 q11 q10 _
                                                          (@Tropic.spot_intro q6 q11 4 q10 9 rfl rfl) q2 _ (Tropic.spot_intro q6 q11 3 q2 9 rfl rfl) q3 _ (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) (@Tropic.Op.subRow q6 q3 q2))) _ q29 :);
                                                          (Tropic.Lin.finish q6 q11 true q3 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) q30 0 (@Tropic.checked q6 q11 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q17 q3) (@And.left _ _
                                                          (@Q_large qi2))) :) :); have q36 := (Tropic.Mag.weak q6 q11 q2 q20 q3 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 9 3))
                                                          (Tropic.spot_intro q6 q11 3 q2 9 rfl rfl) (Classical.byContradiction q32) q35 (Tropic.Mag.twoMark q6 q2) :); have q37 := (Tropic.Mag.plus _ _ _ _
                                                          (Tropic.Mag.plus _ _ _ _ q15 _ q14) _ (Tropic.Mag.plus _ _ _ _ q21 _ q36) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q7 9 rfl rfl) _ _
                                                          (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) q38 q9 _ q37 q39 :); (Tropic.Mag.finish _ _ q40 :)
                                                        exact Classical.byContradiction q41)

theorem QN_strictMono : StrictMono QN := by
  intro i j h
  exact_mod_cast (show (QN i : ℝˢ) < QN j from Q_strictMono h)


/-- log of the (real, pre-rounding) horizon. -/
@[expose] def logHorizonCore : ℝˢ :=
  hexp ((57/100000) * hlog (Q 510000000))

theorem logHorizonCore_pos : 0 < logHorizonCore := by
  unfold logHorizonCore; (suffices q0 : ∀ (capture : ℝ), OfNat.ofNat (nat_lit 0) < Real.exp (Nat.cast (nat_lit 57) / Nat.cast (nat_lit 100000) * Real.log capture) from (by
                             set_option backward.isDefEq.respectTransparency false in
                             let q4 := Q 510000000
                             have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 55)
                             have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
                             let q8 : (Obj.El (fixed ℝ)) := 57 / 100000
                             let q9 := hlog q4
                             let q10 := q8 * q9
                             have q11 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 57 100000
                             have q26 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                               have q12 := (Transfer.Prog.rep_read _ _ _ _ _ q11 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                               (@Transfer.tr_std q1 ℝ _)) (@Transfer.tr_std q1 ℝ _)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q8 _ (fun i => Nat.cast 57 / Nat.cast 100000)
                               (@Transfer.Prog.models_empty q1) q12 :); have q24 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 q4 q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q4) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => Real.log
                               (q2 i)) q13 q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q8 q9) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q10 _ (fun i =>
                               Nat.cast 57 / Nat.cast 100000 * Real.log (q2 i)) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q10) _ q18 :); have q20 := (Transfer.Prog.models_push _
                               (fun ρ => ℝ) (fixed ℝ) _ (hexp q10) _ (fun i => Real.exp (Nat.cast 57 / Nat.cast 100000 * Real.log (q2 i))) q5 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :);
                               have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0 (q2 q22)) :); (Transfer.doneBase q1 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q24 :)
                             exact Transfer.doneClose _ _ q26); intro capture); exact Real.exp_pos _

theorem toLogHorizonCore {i : ℕ} (h : i < 510000000) :
    1 ≺ₐ[Q i] logHorizonCore := by
  have e : hexp (hlog (Q i)) = Q i := by
    have p := Q_pos i
    (suffices q0 : ∀ (capture : ℝ), 0 < capture → Real.exp (Real.log capture) = capture from (by
        set_option backward.isDefEq.respectTransparency false in
        have q19 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q17 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Q i) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Q i) _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
          have q16 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Q i) _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
          (Rep.reidx q3 q7) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (Q i)) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (Q i)) _ (fun i => Real.log (q2 (q7.run i)))
          (@Transfer.Prog.models_empty q7.stage) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (hlog (Q i))) _ q11 :); have q13 := (Transfer.tr_eq _ _ (hexp (hlog (Q i))) _ _ _ q12 (Rep.reidx q3 q7) :);
          have q15 := (Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0 _ (q8 q14)) :); (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q16 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :)
        exact Transfer.doneClose _ _ q19); clear p; intro capture p); exact Real.exp_log p
  unfold logHorizonCore
  rw [← e]
  apply hexp_gap
  · rw [e]; (set_option backward.isDefEq.respectTransparency false in
             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
             have q5 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (Q i)) fun h => Q i) }) 0 2 11 rfl rfl
             have q6 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (Q i)) fun h => Q i) }) 1
               (Tropic.Step.one q4) 11 rfl rfl
             have q7 := Tropic.Lin.rscale _ _ _ _ q5 _ _ q6 _ _ (Tropic.Op.castRow q4 2)
             have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q5 (@Tropic.Op.subRow q4 _ _))
             have q9 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q8
             have q10 := Tropic.Lin.ofSmall _ _ true _ true _ _ q6 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large i)))
             have q11 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q10 2
             have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (Q i)) fun h => Q i) }) 2 (Tropic.Op.sub q4 2
               (Q i)) 11 rfl rfl
             have q20 := fun (q1 : ¬2 ≤ Q i) => have q14 := (fun (q12 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 2 (Q i))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q12)) :);
               have q16 := (Tropic.Lin.ofGood _ _ _ (Q i) _ _ _ q15 (Classical.byContradiction q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.spot (Nat.pow 11 2)) q16 :); have q18 := (Tropic.Lin.plus _ _ _ _ _
               (Tropic.Lin.ofZero _ _ true (Q i) _ q9) _ q17 :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (Q i))
                                                                    fun h => Q i) }) true (Q i) true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot (Nat.pow 11 2)))) q18 0 (@Tropic.checked q4 _ _ 11 rfl rfl)
                                                                    (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@And.left _ _ (@Q_large i))) :)
             exact Classical.byContradiction q20)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 55)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
     let q4 : (Obj.El (fixed ℝ)) := 57 / 100000
     let q5 := hlog (Q 510000000)
     let q6 := q4 * q5
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     have q9 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q8 57 100000) (Tropic.Op.castRow q8 57)
     have q10 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 100000)
     have q11 := Tropic.Op.scaleMul q8 q4 q5 q6 100000 57 rfl (Tropic.Op.chain _ _ _ _ _ _ _ q9 q10)
     have q12 := Tropic.spot_intro q8 ({ base := 200115, env := Tropic.fork q8 0 (fun h => q6) fun h => q5 }) 0 q6 200115 rfl rfl
     have q13 := Tropic.spot_intro q8 ({ base := 200115, env := Tropic.fork q8 0 (fun h => q6) fun h => q5 }) 1 q5 200115 rfl rfl
     have q14 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q11)
     have q19 := Tropic.checked q8 ({ base := 200115, env := Tropic.fork q8 0 (fun h => q6) fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 0)) 100000)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 1)) 57))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 0))) 100000)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 200115 1))) 57))) 200115 rfl rfl
     have q20 := @Iff.mp (0 < q5) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q5) (@And.left _ _ (@logQ_large _))
     have q22 := fun (q1 : ¬0 < q6) => have q16 := (fun (q15 : ¬Tropic.Good q8 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q8 _ q6) q15) :); have q17 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q12 (Classical.byContradiction q16) :);
       have q18 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 0))) q17 100000 :);
       (Tropic.Lin.finish q8 ({ base := 200115, env := Tropic.fork q8 0 (fun h => q6) fun h => q5 }) true q5 true (Tropic.Pack.spot (Nat.pow 200115 1)) q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 200115 0)) 100000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 1)) 57))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 0))) 100000))
          (Tropic.Lin.plus _ _ _ _ _ q14 _ q18) 56 q19 q20 :)
     exact Classical.byContradiction q22)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := hlog (Q i)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 55)
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
     let q6 : (Obj.El (fixed ℝ)) := 57 / 100000
     let q7 := hlog (Q 510000000)
     let q8 := q6 * q7
     have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q11 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
     let q12 := Tropic.Step.one q11
     have q14 := fun (q9 : Tropic.Good q11 false false q12) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
     let q16 := Tropic.Step.two q11
     have q19 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q11 57 100000) (Tropic.Op.castRow q11 57)
     have q20 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q11 100000)
     have q21 := Tropic.Op.scaleMul q11 q6 q7 q8 100000 57 rfl (Tropic.Op.chain _ _ _ _ _ _ _ q19 q20)
     let q22 : (Tropic.Basis q11) := { base := 200115, env := Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q12) fun h => q7) (Tropic.fork q11 2 (fun h => q8) (Tropic.fork q11 3 (fun h => q3) fun h => Tropic.Step.cost q11 q3)) }
     have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q22 2 q8 200115 rfl rfl) _ _ (Tropic.spot_intro q11 q22 1 q7 200115 rfl rfl) _ _ q21
     have q28 := fun (q18 : ¬Tropic.Promo q11 true q7 q8) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q22 2 q8 200115 rfl rfl) q18 :); have q25 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 200115 2))) q24 100000 :); have q26 := (Tropic.Lin.plus q11 q22 true q7 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 2)) 100000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 200115 1)) 57))) (Tropic.Lin.ofZero _ _ true q7 _ q23) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 2))) 100000) q25 :);
       (Tropic.Lin.finish q11 q22 true q7 true (Tropic.Pack.spot (Nat.pow 200115 1)) (@Tropic.spot_intro q11 _ 1 q7 200115 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 2)) 100000)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 1)) 57))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 2))) 100000)) q26 56 (@Tropic.checked q11 q22 _ 200115 rfl rfl) (@Iff.mp _ _
       (@Tropic.Op.ltNot q11 _ q7) (@And.left _ _ (@logQ_large _))) :)
     have q29 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q28)
     let q31 := Tropic.Step.zero q11
     have q33 := fun (q30 : Tropic.Good q11 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q11 true true q7) (Tropic.Op.ltNot q11 q31 q7) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q11 q7 true q30)
     have q36 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q22 4 _ 200115 rfl rfl) (Tropic.Mag.rootMark q11 q3)
     have q39 := fun (q37 : Tropic.Good q11 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q11 true true q3) (Tropic.Op.ltNot q11 q31 q3) (@And.left _ _ (@logQ_large i)) (Tropic.Step.of_zero q11 q3 true q37)
     have q40 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q11 q22 3 q3 200115 rfl rfl) _ _ (@Tropic.spot_intro q11 q22 4 _ 200115 rfl rfl) (Tropic.Step.cost_lb q11 q3) q39 (Tropic.Mag.twoMark q11 q3)
     have q41 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q11 q22 1 q7 200115 rfl rfl) _ _ (Tropic.spot_intro q11 q22 2 q8 200115 rfl rfl) q29 q33 (Tropic.Mag.twoMark q11 q3)
     have q42 := Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q40 _ q41)
     have q43 := @Iff.mp _ (¬Tropic.Cmp q11 q3 q7 q12) (@Iff.refl _) (logQ_gap h)
     have q44 := Tropic.checked q11 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 200115 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 200115 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 200115 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 4))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 200115 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 200115 2)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 200115 1)))))))) 200115 rfl rfl
     have q46 := fun (q1 : ¬Much 2 q3 q8) => have q17 := (fun (q15 : ¬Tropic.Cmp q11 q16 q8 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q22 2 q8 200115 rfl rfl) _ _
       (Tropic.spot_intro q11 q22 3 q3 200115 rfl rfl) (Classical.byContradiction q17) (Tropic.Step.cmp_link _ q16 _ _ q29 q33) (Tropic.Mag.twoMark q11 q3) :); have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q3 _
       (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 0 q12 200115 rfl rfl))) _ q34 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q22 0 q12 200115 rfl rfl) _ _
       (Tropic.spot_intro q11 q22 1 q7 200115 rfl rfl) q43 q14 _ (Tropic.Mag.plus _ _ _ _ q35 _ q42) q44 :); (Tropic.Mag.finish _ _ q45 :)
     exact Classical.byContradiction q46)

private theorem Q_below_real (i : ℕ) : 1 ≺ₐ[Q i] hexp logHorizonCore := by
  rw [← Q_exp]
  apply hexp_gap
  · rw [Q_exp]; (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                 have q5 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (Q i)) fun h => Q i) }) 0 2 11 rfl rfl
                 have q6 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (Q i)) fun h => Q i) }) 1
                   (Tropic.Step.one q4) 11 rfl rfl
                 have q7 := Tropic.Lin.rscale _ _ _ _ q5 _ _ q6 _ _ (Tropic.Op.castRow q4 2)
                 have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q5 (@Tropic.Op.subRow q4 _ _))
                 have q9 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q8
                 have q10 := Tropic.Lin.ofSmall _ _ true _ true _ _ q6 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large i)))
                 have q11 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q10 2
                 have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (Q i)) fun h => Q i) }) 2
                   (Tropic.Op.sub q4 2 (Q i)) 11 rfl rfl
                 have q20 := fun (q1 : ¬2 ≤ Q i) => have q14 := (fun (q12 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 2 (Q i))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q12)) :);
                   have q16 := (Tropic.Lin.ofGood _ _ _ (Q i) _ _ _ q15 (Classical.byContradiction q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.spot (Nat.pow 11 2)) q16 :); have q18 := (Tropic.Lin.plus _ _ _ _ _
                   (Tropic.Lin.ofZero _ _ true (Q i) _ q9) _ q17 :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2
                                                                        (Q i)) fun h => Q i) }) true (Q i) true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot (Nat.pow 11 2)))) q18 0
                                                                        (@Tropic.checked q4 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@And.left _ _ (@Q_large i))) :)
                 exact Classical.byContradiction q20)
  · exact logHorizonCore_pos
  · rw [← hlog_Q]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := hlog (Q i)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Q 0
     let q7 := Tropic.Step.one q5
     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q3 q6 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large i)))
     have q11 := fun (q9 : Tropic.Good q5 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
     let q13 := Tropic.Step.zero q5
     have q15 := fun (q12 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q13 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q12)
     let q16 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => logHorizonCore) (Tropic.fork q5 4
       (fun h => q3) fun h => Tropic.Step.cost q5 q3)) }
     have q17 := Tropic.spot_intro q5 q16 2 (Tropic.Step.cost q5 q6) 9 rfl rfl
     let q18 := Tropic.Step.two q5
     have q19 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q5 q6) q15 (Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q3 q6))
     have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q6 _ (@Tropic.spot_intro q5 _ 2 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ q3 q6 (@Tropic.Mag.rootMark q5 _))) _ q19
     have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 9 rfl rfl))) _ q20
     have q22 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
     have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 9 rfl rfl) q8 q11 _ q21 q22
     have q24 := Tropic.spot_intro q5 q16 3 logHorizonCore 9 rfl rfl
     have q25 := of_decide_eq_true (@id (decide (0 < 510000000) = true) rfl)
     have q26 := @Iff.mp _ (¬Tropic.Cmp q5 q6 logHorizonCore q7) (@Iff.refl _) (toLogHorizonCore q25)
     have q33 := fun (q31 : Tropic.Good q5 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 q13 q3) (@And.left _ _ (@logQ_large i)) (Tropic.Step.of_zero q5 q3 true q31)
     have q34 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q5 q16 4 q3 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 5 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 q3) q33 (Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q3 q6))
     have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ q3 _ (@Tropic.spot_intro q5 q16 5 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ q3 q6 (@Tropic.Mag.rootMark q5 _))) _ q34
     have q38 := fun (q1 : ¬Much 2 q3 logHorizonCore) => have q28 := (fun (q27 : ¬Tropic.Cmp q5 q18 logHorizonCore q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q29 := (Tropic.Mag.weak q5 q16
       (Tropic.Mag.join q5 q3 q6) q18 logHorizonCore (Tropic.Pack.spot (Nat.pow 9 3)) q24 q3 (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.spot_intro q5 q16 4 q3 9 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q26)
       (Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q3 q6)) :); have q30 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofOne q5 q16 _ (Tropic.spot_intro q5 q16 0 q7 9 rfl rfl))) _ q29 :);
       have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q7 9 rfl rfl) _ _ q24 q26 q11 _ (Tropic.Mag.plus _ _ _ _ q30 _ q35) (@Tropic.checked q5 q16 _ 9 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q36) :)
     exact Classical.byContradiction q38)

theorem horizonN_formula : horizonN = hnceil (hexp logHorizonCore) := by
  have p : 0 < hexp logHorizonCore := by (suffices q0 : ∀ (capture : ℝ), 0 < Real.exp capture from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                               have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 logHorizonCore q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ logHorizonCore _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 logHorizonCore) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                               (hexp logHorizonCore) _ (fun i => Real.exp (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun
                                               (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                             exact Transfer.doneClose _ _ q13); intro capture); exact Real.exp_pos _
  have b : (idx : ℝˢ) ≤ hexp logHorizonCore := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast idx
     let q3 := hexp logHorizonCore
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.one q6
     have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
     let q10 := Tropic.Step.cost q6 q2
     let q11 : (Hy ℝ) := hnatCast (Qbits 0)
     let q12 := Q 0
     let q13 := Tropic.Step.cost q6 q12
     let q14 := Tropic.Op.sub q6 q2 q3
     let q15 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q10) fun h => q2)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11)
       fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7 (fun h => q13) fun h => q14))) }
     let q16 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q12 q2) q11
     have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q16)
     have q18 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q15 2 q10 9 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q17)
     have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 9 rfl rfl))) _ q18
     let q21 := Tropic.Step.zero q6
     have q23 := fun (q20 : Tropic.Good q6 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q21 q2) (And.left idx_big) (Tropic.Step.of_zero q6 q2 true q20)
     let q24 := Tropic.Step.two q6
     have q25 := Tropic.Mag.weak q6 q15 q16 q24 q2 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q6 q15 3 q2 9 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q6 q15 2 q10 9 rfl rfl) (Tropic.Step.cost_lb q6 q2) q23
       (Tropic.Mag.twoMark q6 q16)
     have q27 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q14 _ (@Tropic.spot_intro q6 q15 8 q14 9 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 1 q3 9 rfl rfl) q2 _
       (Tropic.spot_intro q6 q15 3 q2 9 rfl rfl) (@Tropic.Op.subRow q6 q2 q3)))
     have q38 := fun (q36 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 q21 q3) p (Tropic.Step.of_zero q6 q3 true q36)
     have q41 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q3 q7) (@Iff.refl _) (Q_below_real 0)
     have q42 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
     have q44 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q15 0 q7 9 rfl rfl)
     have q45 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q15 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 q16 _ q11 (Tropic.Mag.rootMark q6 q16))
     have q48 := fun (q46 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q21 q11) (@And.left _ _ (@bits_est _)) (Tropic.Step.of_zero q6 q11 true q46)
     have q49 := Tropic.spot_intro q6 q15 5 (Tropic.Step.cost q6 q11) 9 rfl rfl
     have q50 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q6 q15 4 q11 9 rfl rfl) _ _ q49 (Tropic.Step.cost_lb q6 q11) q48 (Tropic.Mag.twoMark q6 q16)
     have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q44) _ (Tropic.Mag.plus _ _ _ _ q45 _ q50)
     have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 q11 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@bits_est _))) q9 _ q51
       (@Tropic.checked q6 q15 _ 9 rfl rfl)
     have q53 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q15 7 q13 9 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q17)
     have q54 := @Iff.mp _ (¬Tropic.Cmp q6 (hlog q12) q12 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
     have q55 := Tropic.Mag.weak q6 q15 q16 q24 q12 (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.spot_intro q6 q15 6 q12 9 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.spot_intro q6 q15 7 q13 9 rfl rfl) (Tropic.Step.cost_lb q6 q12)
       (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.twoMark q6 q16)
     have q56 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q44) _ (Tropic.Mag.plus _ _ _ _ q53 _ q55)
     have q57 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q12 q7) (@Iff.refl _) (@And.right _ _ (@bits_Q _ _))
     have q58 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))))) 9 rfl rfl
     have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q15 6 q12 9 rfl rfl) q57 q9 _ q56 q58
     have q61 := fun (q1 : ¬q2 ≤ q3) => have q31 := (fun (q29 : ¬Tropic.Good q6 true false q14) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q3) (@Tropic.Step.sign_cover q6 q14 q29)) :);
       have q32 := (Tropic.Lin.ofGood q6 q15 true q3 false q14 (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.spot_intro q6 q15 8 q14 9 rfl rfl) (Classical.byContradiction q31) :); have q35 := (fun (q26 : ¬Tropic.Cmp q6 q24 q3 q2) =>
       have q28 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 3 q2 9 rfl rfl) q26 :); have q33 := (Tropic.Lin.plus q6 q15 true q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q28 (Tropic.Pack.spot
       (Nat.pow 9 8)) q32 :); (Tropic.Lin.finish q6 q15 true q3 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q6 q15 1 q3 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.spot (Nat.pow 9 8))))
       (Tropic.Lin.plus _ _ _ _ _ q27 _ q33) 0 (@Tropic.checked q6 q15 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q21 q3) p) :) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q3 9 rfl rfl) _ _
       (Tropic.spot_intro q6 q15 3 q2 9 rfl rfl) (Classical.byContradiction q35) q38 (Tropic.Mag.twoMark q6 q16) :); have q40 := (Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q25 _ q39) :);
       have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q3 9 rfl rfl) q41 q9 _ q40 q42 :); have q60 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q43 q52) q59 :); (Tropic.Mag.finish _ _ q60 :)
     exact Classical.byContradiction q61)
  have m : idx ≤ hnceil (hexp logHorizonCore) := by
    (suffices q0 : ∀ (capture : ℕ) (capture_1 : ℝ), Nat.cast capture ≤ Real.exp capture_1 → capture ≤ ⌈Real.exp capture_1⌉₊ from (by
        set_option backward.isDefEq.respectTransparency false in
        let q11 := hexp logHorizonCore
        have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 idx q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast idx) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast idx) _ (fun i => Nat.cast (q2 i))
          (@Transfer.Prog.models_empty q1) q7 :); have q25 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 logHorizonCore q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ logHorizonCore _ q4
          (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 logHorizonCore) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q11 _ (fun i => Real.exp
          (q4 i)) q8 q10 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q24 := (fun (q14 : Reidx q1) (q15 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q14.run i)) ≤ Real.exp (q4 (q14.run i))) =>
          have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ q11 _ (fun i => Real.exp (q4 (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hexp._proof_1 logHorizonCore) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx q1 _ _ _ q4 q5 q14))) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 q11) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (hnceil q11) _ (fun i => ⌈Real.exp (q4 (q14.run i))⌉₊) q16 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 _ _ (q15 q21) :);
          (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeProof _ _ _ b _ q13 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q25 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
        exact Transfer.doneClose _ _ q29); clear b; intro capture capture b); exact Nat.cast_le.mp (b.trans (Nat.le_ceil _))
  unfold horizonN logHorizonCore at *
  generalize hi : (510000000 : ℕ) = i at *
  unfold Q QN at *
  simp only [Qbits_def] at *
  (suffices q0 : ∀ capture ≤ ⌈Real.exp (Real.exp (Nat.cast (nat_lit 57) / Nat.cast (nat_lit 100000) * Real.log (Nat.cast (Nat.cast (nat_lit 2) ^ Nat.cast (nat_lit 2) ^ capture ^ (i + OfNat.ofNat (nat_lit 1))))))⌉₊, max capture
     (horizonCount capture) = ⌈Real.exp (Real.exp (Nat.cast (nat_lit 57) / Nat.cast (nat_lit 100000) * Real.log (Nat.cast (Nat.cast (nat_lit 2) ^ Nat.cast (nat_lit 2) ^ capture ^ (i + OfNat.ofNat (nat_lit 1))))))⌉₊ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q5 := fixed ℝ
      have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 55)
      have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
      let q8 : (Obj.El q5) := 57 / 100000
      have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q10 := idx ^ (i + 1)
      let q11 : (Obj.El (fixed ℕ)) := 2 ^ q10
      let q12 : (Obj.El (fixed ℕ)) := 2 ^ q11
      let q13 : (Hy ℝ) := hnatCast q12
      let q14 := hlog q13
      let q15 := q8 * q14
      let q16 := hexp q15
      let q17 := hexp q16
      have q18 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 57 100000
      have q22 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (i + 1) idx
      let q39 := hnceil q17
      have q69 := fun (q1 : ShelfModel.Stage) => have q19 := (Transfer.Prog.rep_read _ _ _ _ _ q18 _ (@Transfer.Prog.models_push q1 _ _ q5 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q5 _ _ _ _ (@Transfer.Prog.models_empty q1)
        (@Transfer.tr_std q1 ℝ _)) (@Transfer.tr_std q1 ℝ _)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q8 _ (fun i => Nat.cast 57 / Nat.cast 100000) (@Transfer.Prog.models_empty q1) q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q67 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 idx q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i_1 =>
        q2 i_1 ^ (i + 1)) q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q4) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q10) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q11 _ (fun i_1 => Nat.cast 2 ^ q2 i_1 ^ (i + 1)) q21 q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q11) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q12 _ (fun i_1 => Nat.cast 2 ^ Nat.cast 2 ^ q2 i_1 ^ (i + 1)) (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q12) _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q13 _ (fun i_1 => Nat.cast (Nat.cast 2 ^ Nat.cast 2 ^ q2 i_1 ^ (i + 1))) (@Transfer.Prog.models_empty q1) q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (hlog._proof_1 q13) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q14 _ (fun i_1 => Real.log (Nat.cast (Nat.cast 2 ^ Nat.cast 2 ^ q2 i_1 ^ (i + 1)))) q20 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q8 q14) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q15 _ (fun i_1 => Nat.cast 57 / Nat.cast 100000 * Real.log (Nat.cast (Nat.cast 2 ^ Nat.cast 2 ^ q2 i_1 ^ (i + 1))))
        (@Transfer.Prog.models_empty q1) q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q15) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q16 _ (fun i_1 => Real.exp
        (Nat.cast 57 / Nat.cast 100000 * Real.log (Nat.cast (Nat.cast 2 ^ Nat.cast 2 ^ q2 i_1 ^ (i + 1))))) (@Transfer.Prog.models_empty q1) q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q16) _ q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q17 _ (fun i_1 => Real.exp (Real.exp (Nat.cast 57 / Nat.cast 100000 * Real.log (Nat.cast (Nat.cast 2 ^ Nat.cast 2 ^ q2 i_1 ^ (i + 1))))))
        (@Transfer.Prog.models_empty q1) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 q17) _ q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q39 _ (fun i_1 => ⌈Real.exp (Real.exp
        (Nat.cast 57 / Nat.cast 100000 * Real.log (Nat.cast (Nat.cast 2 ^ Nat.cast 2 ^ q2 i_1 ^ (i + 1)))))⌉₊) q4 q38 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q40 :); have q66 := (fun (q42 : Reidx q1)
        (q43 : ∀ (i_1 : ShelfModel.Sample), q2 (q42.run i_1) ≤ ⌈Real.exp (Real.exp (Nat.cast 57 / Nat.cast 100000 * Real.log (Nat.cast (Nat.cast 2 ^ Nat.cast 2 ^ q2 (q42.run i_1) ^ (i + 1)))))⌉₊) =>
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ q18 _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q5 _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std _ ℝ _))
        (@Transfer.tr_std _ ℝ _)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q8 _ (fun i => Nat.cast 57 / Nat.cast 100000) (@Transfer.Prog.models_empty q42.stage) q44 :); have q46 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage ℕ (Nat.cast 2)) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i_1 => q2
        (q42.run i_1) ^ (i + 1)) q46 (@Transfer.Prog.rep_read _ _ _ _ _ _ q22 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx q1 _ _ _ q2 q3 q42))) :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q10) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i_1 => Nat.cast 2 ^ q2
        (q42.run i_1) ^ (i + 1)) q46 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q11) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i_1 =>
        Nat.cast 2 ^ Nat.cast 2 ^ q2 (q42.run i_1) ^ (i + 1)) (@Transfer.Prog.models_empty q42.stage) q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q12) _ q51 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q13 _ (fun i_1 => Nat.cast (Nat.cast 2 ^ Nat.cast 2 ^ q2 (q42.run i_1) ^ (i + 1))) (@Transfer.Prog.models_empty q42.stage) q52 :);
        have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q13) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q14 _ (fun i_1 => Real.log (Nat.cast (Nat.cast 2 ^ Nat.cast 2 ^ q2
        (q42.run i_1) ^ (i + 1)))) q45 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q8 q14) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q15 _ (fun i_1 =>
        Nat.cast 57 / Nat.cast 100000 * Real.log (Nat.cast (Nat.cast 2 ^ Nat.cast 2 ^ q2 (q42.run i_1) ^ (i + 1)))) (@Transfer.Prog.models_empty q42.stage) q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q15) _ q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q16 _ (fun i_1 => Real.exp (Nat.cast 57 / Nat.cast 100000 * Real.log (Nat.cast (Nat.cast 2 ^ Nat.cast 2 ^ q2 (q42.run i_1) ^ (i + 1)))))
        (@Transfer.Prog.models_empty q42.stage) q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q16) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q5 _ q17 _ (fun i_1 => Real.exp (Real.exp
        (Nat.cast 57 / Nat.cast 100000 * Real.log (Nat.cast (Nat.cast 2 ^ Nat.cast 2 ^ q2 (q42.run i_1) ^ (i + 1)))))) (@Transfer.Prog.models_empty q42.stage) q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
        (hnceil._proof_1 q17) _ q61 :); have q63 := (Transfer.tr_eq _ _ _ q39 _ _ (@Transfer.Prog.rep_read _ _ _ _ _ _ horizonN._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q2 q3 q42))) q62 :); have q65 := (Transfer.finish _ _ q63 (fun (q64 : ShelfModel.Sample) => q0 _ (q43 q64)) :); (Transfer.doneBase q42.stage _ q65 :) :); (Transfer.dischargeProof _ _ _ m _ q41 q66 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :)
      exact Transfer.doneClose _ _ q69); clear m; intro capture m)
  subst i
  exact max_eq_right m

theorem horizonH_bounds :
    hexp logHorizonCore ≤ horizonH ∧ horizonH ≤ hexp logHorizonCore + 1 := by
  rw [horizonH, horizonN_formula]
  (suffices q0 : ∀ (capture : ℝ), Real.exp capture ≤ Nat.cast ⌈Real.exp capture⌉₊ ∧ Nat.cast ⌈Real.exp capture⌉₊ ≤ Real.exp capture + 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := hexp logHorizonCore
      let q8 := hnceil q6
      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 logHorizonCore q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ logHorizonCore _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 logHorizonCore) _ q4 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _ (fun i => Real.exp (q2 i))
        (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 q6) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => ⌈Real.exp (q2 i)⌉₊)
        (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q8) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q8) _ (fun i =>
        Nat.cast ⌈Real.exp (q2 i)⌉₊) q7 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q8) _ (fun i => Nat.cast ⌈Real.exp
        (q2 i)⌉₊) (@Transfer.Prog.models_empty q1) q11 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q6 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q7 (@Transfer.tr_std q1 ℝ _)) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q6 + 1) _ (fun i => Real.exp (q2 i) + 1) q14 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q19 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ q13 q17) (fun (q18 : ShelfModel.Sample) => q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q20 :)
      exact Transfer.doneClose _ _ q22); intro capture); exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le⟩

theorem Q_below (i : ℕ) : BelowHorizon (Q i) := by
  have p : 0 < hexp logHorizonCore := by (suffices q0 : ∀ (capture : ℝ), 0 < Real.exp capture from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                               have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 logHorizonCore q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ logHorizonCore _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 logHorizonCore) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                               (hexp logHorizonCore) _ (fun i => Real.exp (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun
                                               (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                             exact Transfer.doneClose _ _ q13); intro capture); exact Real.exp_pos _
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   let q8 := Tropic.Step.zero q4
   have q10 := fun (q7 : Tropic.Good q4 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q4 true true horizonH) (Tropic.Op.ltNot q4 q8 horizonH) (And.left horizon_inf) (Tropic.Step.of_zero q4 horizonH true q7)
   let q13 := hexp logHorizonCore
   let q14 := Tropic.Op.sub q4 q13 horizonH
   let q15 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q13) (Tropic.fork q4 2 (fun h => horizonH) fun h => q14) }
   have q17 := @Iff.mp _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 q13 horizonH) (@And.left _ _ horizonH_bounds)
   have q18 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q15 3 q14 7 rfl rfl) q17
   have q22 := fun (q12 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q13 horizonH) => have q16 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 2 horizonH 7 rfl rfl) q12 :); have q19 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q18 :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q13 _ (@Tropic.Lin.radd q4 _ _ _
     (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q13 _ (@Tropic.spot_intro q4 _ 1 q13 7 rfl rfl) (@Tropic.Op.subRow q4 q13 _))) _ q19 :);
     (Tropic.Lin.finish q4 q15 true q13 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 q13 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q20 0 (@Tropic.checked q4 q15 _ 7 rfl rfl) (@Iff.mp _ _
     (@Tropic.Op.ltNot q4 q8 q13) p) :)
   have q25 := fun (q23 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q8 q13) p (Tropic.Step.of_zero q4 q13 true q23)
   have q26 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q13 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 horizonH 7 rfl rfl) (Classical.byContradiction q22) q25 (Tropic.Mag.twoMark q4 (Q i))
   have q28 := @Iff.mp _ (¬Tropic.Cmp q4 (Q i) q13 q5) (@Iff.refl _) (Q_below_real i)
   have q29 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q31 := fun (q1 : ¬BelowHorizon (Q i)) => have q6 := (fun (q2 : ¬Tropic.Cmp q4 (Q i) horizonH q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q11 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q6) q10 :);
     have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 horizonH 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 0 q5 7 rfl rfl) (Classical.byContradiction q6) q10 (Tropic.Mag.rootMark q4 (Q i)) :);
     have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q13 7 rfl rfl) q28 q11 _ (Tropic.Mag.plus _ _ _ _ q27 _ q26) q29 :); (Tropic.Mag.finish _ _ q30 :)
   exact Classical.byContradiction q31)

@[expose] def QS (i : ℕ) : Scale := .of (Q i) (Q_below i)

theorem QS_cmp (i : ℕ) :
    ((QS i).v ≼ₐ[Q i] 1) ∧ (Q i ≼ₐ[(QS i).v] 1) :=
  Scale.v_of _ _

theorem QS_strictMono : StrictMono QS := by
  intro i j h
  rw [Scale.lt_def]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.v (QS j)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.zero q5
   have q8 := fun (q3 : Tropic.Good q5 false false (Q j)) => @Iff.mp (0 < Q j) (¬Tropic.Good q5 true true (Q j)) (Tropic.Op.ltNot q5 q6 (Q j)) (And.left (Q_large j)) (Tropic.Step.of_zero q5 (Q j) true q3)
   let q9 := Tropic.Step.one q5
   have q10 := Tropic.Step.cmp_link q5 q2 (Q j) q9 (@And.right _ _ (@QS_cmp j)) q8
   let q11 := Q i
   let q12 := Tropic.Step.cost q5 (Scale.v (QS i))
   let q13 := Tropic.Step.cost q5 q2
   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q15 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v (QS i)) (Tropic.fork q5 3 (fun h => q13) fun h => q2)))
                                      (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Q j) fun h => q11) (Tropic.fork q5 7 (fun h => 2) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 2 (Scale.v (QS i))) fun h => Tropic.Op.sub q5 2 q2))) }
   have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl)
   have q17 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q16)
   have q21 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (@Tropic.spot_intro q5 q15 7 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
     (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 9 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 4 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 7 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
   have q23 := Tropic.spot_intro q5 q15 9 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
   have q24 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS j))
   have q27 := fun (q20 : ¬Tropic.Promo q5 true q9 q2) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 4 q2 11 rfl rfl) q20 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 4))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q23 q24) :);
     (Tropic.Lin.finish q5 q15 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q25) 1 (@Tropic.checked q5 q15 _ 11 rfl rfl)
        (Tropic.Step.pos_one q5) :)
   have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
   let q29 := Tropic.Step.two q5
   have q30 := Tropic.spot_intro q5 q15 2 (Scale.v (QS i)) 11 rfl rfl
   have q34 := fun (q32 : Tropic.Good q5 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 q6 q11) (And.left (Q_large i)) (Tropic.Step.of_zero q5 q11 true q32)
   have q35 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q16)
   have q38 := fun (q36 : Tropic.Good q5 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
   have q42 := @Iff.mp _ (¬Tropic.Cmp q5 q29 q11 q9) (Iff.refl (¬Grow 2 q11 1)) (And.right (Q_large i))
   have q43 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 6))))) 11 rfl rfl
   have q45 := fun (q31 : Tropic.Cmp q5 q29 q12 q9) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) q31 q38 (Tropic.Mag.rootMark q5 q29) :);
     have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q12 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q39) (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 6 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) (@And.right _ _ (@QS_cmp i)) q34 q40 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 6 q11 11 rfl rfl) q42 q10 _ q41 q43 :); (Tropic.Mag.finish _ _ q44 :)
   have q46 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q15 0 q12 11 rfl rfl) _ _ q30 (Tropic.Step.cost_ub _ _ q45) q38 (Tropic.Mag.twoMark q5 q11)
   have q48 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (@Tropic.spot_intro q5 q15 7 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
     (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 8 _ 11 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro q5 q15 7 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q49 := Tropic.spot_intro q5 q15 8 (Tropic.Op.sub q5 2 (Scale.v (QS i))) 11 rfl rfl
   have q50 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v (QS i)))) (Tropic.Op.leSub q5 2 (Scale.v (QS i))) (Scale.two_le (QS i))
   have q53 := fun (q47 : ¬Tropic.Promo q5 true q9 (Scale.v (QS i))) => have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q30 q47) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q49 q50) :); (Tropic.Lin.finish q5 q15 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))
                                                                                          (Tropic.Lin.plus _ _ _ _ _ q48 _ q51) 1 (@Tropic.checked q5 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
   have q54 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53)
   have q55 := Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) (@And.left _ _ (@QS_cmp i)) (Tropic.Step.cmp_link _ q29 _ _ q54 q10) (Tropic.Mag.rootMark q5 q11)
   have q56 := Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q46 _ q55)
   have q57 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q12 11 rfl rfl) _ q56 (@Tropic.checked q5 q15 _ 11 rfl rfl)
   have q62 := fun (q60 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q60)
   have q67 := fun (q59 : Tropic.Cmp q5 q29 q13 q9) => have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) q59 q62 (Tropic.Mag.twoMark q5 q11) :);
     have q64 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q13 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q17 _ q63) (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 5 (Q j) 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) (@And.right _ _ (@QS_cmp j)) q8 q64 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 5 (Q j) 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Q_gap i j h)) q10 _ q65 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :)
   have q68 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q15 3 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q67) q62 (Tropic.Mag.twoMark q5 q11)
   have q72 := @Iff.mp _ (¬Tropic.Cmp q5 q11 (Q j) q9) (Iff.refl (¬Grow q11 (Q j) 1)) (Q_gap h)
   have q73 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
   have q75 := fun (q1 : ¬Much (Scale.v (QS i)) 1 q2) => have q19 := (fun (q18 : ¬Tropic.Cmp q5 (Scale.v (QS i)) q2 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) (Classical.byContradiction q19) (Tropic.Step.cmp_link _ q29 _ _ q28 q10) q57 :); have q69 := (Tropic.Mag.plus _ _ _ _ q17 _
     (Tropic.Mag.plus _ _ _ _ q58 _ q68) :); have q70 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) _ q69 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 5 (Q j) 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) (And.right (QS_cmp j)) q8 q70 :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q9 11 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 5 (Q j) 11 rfl rfl) q72 q10 _ q71 q73 :); (Tropic.Mag.finish _ _ q74 :)
   exact Classical.byContradiction q75)

-- examples
example : (0 : ℝˢ) < QN 12 := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                  have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (QN 12)) (Q 12)) (Tropic.fork q3 1 (fun h => Q 12) fun h => hnatCast (QN 12)) }) 0
                                    (Tropic.Op.sub q3 (hnatCast (QN 12)) (Q 12)) 7 rfl rfl
                                  have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (QN 12)) (Q 12)) (Tropic.fork q3 1 (fun h => Q 12) fun h => hnatCast (QN 12)) }) 1 (Q 12) 7 rfl rfl
                                  have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (QN 12)) (Q 12)) (Tropic.fork q3 1 (fun h => Q 12) fun h => hnatCast (QN 12)) }) 2 (hnatCast
                                    (QN 12)) 7 rfl rfl
                                  have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.subRow q3 (hnatCast (QN 12)) (Q 12))
                                  have q8 := Tropic.Lin.ofZero _ _ true (Q 12) _ (Tropic.Lin.rzNeg _ _ _ q7)
                                  have q12 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 (hnatCast (QN 12)) (Q 12))) (Tropic.Op.eqSub q3 (hnatCast (QN 12)) (Q 12)) (QN_cast 12)
                                  have q13 := Tropic.Lin.ofGood _ _ _ (Q 12) _ _ _ q4 (Tropic.Step.of_zero _ _ false q12)
                                  have q16 := fun (q1 : @Not (@LT.lt (Obj.El (fixed ℝ)) _ 0 (hnatCast (QN 12)))) => have q10 := (fun (q9 : ¬Tropic.Good q3 true true (hnatCast (QN 12))) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q9) :);
                                    have q11 := (Tropic.Lin.ofGood _ _ _ (Q 12) _ _ _ q6 (Classical.byContradiction q10) :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q11 (Tropic.Pack.spot
                                    (Nat.pow 7 0)) q13 :); (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (QN 12)) (Q 12)) (Tropic.fork q3 1 (fun h => Q 12) fun h => hnatCast
                                                              (QN 12)) }) true (Q 12) true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q8 _ q14) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ _) (@And.left _ _
                                    (@Q_large _))) :)
                                  exact Classical.byContradiction q16)
example : (0 : ℝˢ) < Qbits 12 := by (set_option backward.isDefEq.respectTransparency false in
                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                     have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hlog (Q 12)) (hnatCast (Qbits 12))) (Tropic.fork q4 1 (fun h => hnatCast (Qbits 12)) fun h => hlog
                                       (Q 12)) }) 1 (hnatCast (Qbits 12)) 7 rfl rfl
                                     have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hlog (Q 12)) (hnatCast (Qbits 12))) (Tropic.fork q4 1 (fun h => hnatCast (Qbits 12)) fun h => hlog
                                       (Q 12)) }) 0 (Tropic.Op.sub q4 (hlog (Q 12)) (hnatCast (Qbits 12))) 7 rfl rfl
                                     have q9 := Tropic.Op.leSub q4 (hlog (Q 12)) (hnatCast (Qbits 12))
                                     have q10 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hlog (Q 12)) (hnatCast (Qbits 12)))) q9 (@And.left _ _ (@Qbits_cmp _))
                                     have q11 := Tropic.Lin.ofGood _ _ _ (hlog (Q 12)) _ _ _ q8 q10
                                     have q13 := Tropic.Lin.ofZero _ _ true (hlog (Q 12)) _ (@Tropic.Lin.radd q4 _ _ _ q8 _ _ q6 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                     have q15 := fun (q1 : @Not (@LT.lt (Obj.El (fixed ℝ)) _ 0 (hnatCast (Qbits 12)))) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (hnatCast (Qbits 12))) => q1 (@Iff.mpr _ _
                                       (@Tropic.Op.ltNot q4 _ _) q2) :); have q7 := (Tropic.Lin.ofGood _ _ _ (hlog (Q 12)) _ _ _ q6 (Classical.byContradiction q5) :); have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 7 1))) q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q11 :);
                                       (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hlog (Q 12)) (hnatCast (Qbits 12))) (Tropic.fork q4 1 (fun h => hnatCast (Qbits 12)) fun h => hlog
                                          (Q 12)) }) true (hlog (Q 12)) true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                          (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q12) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@And.left _ _ (@logQ_large _))) :)
                                     exact Classical.byContradiction q15)

theorem QN_pow_two (i : ℕ) : QN i = 2 ^ Qbits i := rfl
theorem Q_pow_two (i : ℕ) : Q i = 2 ^ Qbits i := by
  unfold Q QN
  (suffices q0 : ∀ (capture : ℕ), Nat.cast (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) capture) = HPow.hPow (α := ℝ) (Nat.cast (nat_lit 2)) capture from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q5 : (Obj.El (fixed ℕ)) := 2 ^ Qbits i
      have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Qbits i) q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (Qbits i)) _
        (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 ^ q2 i) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q5) _ q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℝ ℕ NPow.toPow 2 (Qbits i)) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _)) q3) :);
        have q11 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hnatCast q5) _ _ _ q8 q9) (fun (q10 : ShelfModel.Sample) => q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
      exact Transfer.doneClose _ _ q14); intro capture)
  norm_cast

theorem Qbits_pos (i : ℕ) : 0 < Qbits i := by
  exact_mod_cast (bits_est i).1

theorem Qbits_strictMono : StrictMono Qbits := by
  intro i j h
  exact_mod_cast (show (Qbits i : ℝˢ) < Qbits j by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : (Hy ℝ) := hnatCast (Qbits i)
                                                    let q3 : (Hy ℝ) := hnatCast (Qbits j)
                                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                    let q7 := Tropic.Step.one q6
                                                    have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                    let q10 := Tropic.Op.sub q6 q3 q2
                                                    let q11 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3
                                                      (fun h => q2) fun h => q10)) }
                                                    have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q11 0 q7 9 rfl rfl)
                                                    have q13 := Tropic.spot_intro q6 q11 2 (Tropic.Step.cost q6 q2) 9 rfl rfl
                                                    have q14 := Tropic.Mag.marked q6 q11 q2 q2 (Tropic.Pack.spot (Nat.pow 9 2)) q13 (Tropic.Mag.rootMark q6 q2)
                                                    have q15 := Tropic.Mag.ofUnit q6 q11 q2 (Tropic.Pack.spot (Nat.pow 9 0)) q12
                                                    let q17 := Tropic.Step.two q6
                                                    have q28 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q3 q7) (@Iff.refl _) (bits_gap h)
                                                    have q29 := fun (q26 : Tropic.Good q6 true true q3) => have q27 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (Qbits j)) q26 :); (Tropic.Step.cmp_z _ _ _ _ q28 q27 :)
                                                    have q36 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                    have q38 := fun (q1 : ¬q2 < q3) => have q21 := (fun (q19 : ¬Tropic.Op.le q6 q3 q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 q2 q3) q19) :); have q22 := (@Iff.mp _
                                                      (Tropic.Good q6 true true q10) (Tropic.Op.leSub q6 q3 q2) (Classical.byContradiction q21) :); have q23 := (Tropic.Lin.ofGood q6 q11 true q3 true q10 (Tropic.Pack.spot (Nat.pow 9 4))
                                                      (Tropic.spot_intro q6 q11 4 q10 9 rfl rfl) q22 :); have q31 := (fun (q16 : ¬Tropic.Cmp q6 q17 q3 q2) => have q18 := (Tropic.Lin.ofSmall q6 q11 true q3 true q2 (Tropic.Pack.spot
                                                      (Nat.pow 9 3)) (Tropic.spot_intro q6 q11 3 q2 9 rfl rfl) q16 :); have q24 := (Tropic.Lin.plus q6 q11 true q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q18 (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 9 4))) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q3 _ (@Tropic.Lin.radd q6 q11 q10 _
                                                      (@Tropic.spot_intro q6 q11 4 q10 9 rfl rfl) q2 _ (Tropic.spot_intro q6 q11 3 q2 9 rfl rfl) q3 _ (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) (@Tropic.Op.subRow q6 q3 q2))) _ q24 :);
                                                      (Tropic.Lin.finish q6 q11 true q3 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) q25 0 (@Tropic.checked q6 q11 _ 9 rfl rfl) q29 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31)
                                                      (Tropic.Step.cmp_z _ _ _ _ q28) :); have q33 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q6 q11 3 q2 9 rfl rfl) _ _ q13 (Tropic.Step.cost_lb q6 q2) q32
                                                      (Tropic.Mag.twoMark q6 q2) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 q2 9 rfl rfl)
                                                      (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q6 q2) :); have q35 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q15 _ q14) _
                                                      (Tropic.Mag.plus _ _ _ _ q33 _ q34) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q7 9 rfl rfl) _ _
                                                      (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) q28 q9 _ q35 q36 :); (Tropic.Mag.finish _ _ q37 :)
                                                    exact Classical.byContradiction q38))

theorem QN_dvd {i j : ℕ} (h : i ≤ j) : QN i ∣ QN j := by
  have hh := Qbits_strictMono.monotone h
  unfold QN
  (suffices q0 : ∀ (capture : ℕ), ∀ (x6 : ℕ), (@LE.le ℕ Nat.instPreorder.toLE capture x6) → @Exists ℕ (fun (c : ℕ) => @Eq ℕ (Nat.cast (nat_lit 2) ^ x6) (@HMul.hMul ℕ ℕ ℕ
     (@instHMul ℕ Nat.instCommSemiring.toMonoidWithZero.toMulOneClass.toMul) (Nat.cast (nat_lit 2) ^ capture) c)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Qbits i) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Qbits i) _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q28 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (Qbits j) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Qbits j) _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q27 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q22 := (fun (q11 : Obj.El (fixed ℕ))
        (q12 : Reidx q9.stage) (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12.stage q11 q13) => have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (Qbits j)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q4 q5 q9) q12)) :);
        have q17 := (@instMulHy._proof_1 ℕ Nat.instCommSemiring.toMonoidWithZero.toMulOneClass.toMul (2 ^ Qbits i) q11 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (Qbits i)) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q9) q12)) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ Qbits i) _ (fun i => Nat.cast 2 ^ q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q11 _ q13 q19 q14 :); (Transfer.tr_eq _ _ _ _ _ _ q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q20) :) :); have q23 := (@Transfer.tr_ex q9.stage (fixed ℕ) (fun i => ℕ) (fun c => 2 ^ Qbits j = 2 ^ Qbits i * c) (fun i c =>
        Nat.cast 2 ^ q4 (q9.run i) = Nat.cast 2 ^ q2 (q9.run i) * c) (@Transfer.tr_std q9.stage Type ℕ) q22 :); have q25 := (fun (q24 : ShelfModel.Sample) => q0 _ _ (q10 q24) :); (Transfer.doneBase q9.stage _
        (Transfer.finish _ _ q23 q25) :) :); (Transfer.dischargeProof _ _ _ hh _ q8 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :)
      exact Transfer.doneClose _ _ q32); clear hh; intro capture capture hh)
  exact pow_dvd_pow _ hh


-- Compare Q and log Q at closed numeric indices in trop.
@[expose] def chainLog (i : ℕ) := hlog (Q i)
theorem chainLog_def (i : ℕ) : hlog (Q i) = chainLog i := rfl

theorem chainLog_gap {i j : ℕ} (h : i < j) :
    1 ≺ₐ[chainLog i] chainLog j := logQ_gap h

set_option maxHeartbeats 4000000 in
example : (QS 1).Tiny (Q (10^8))⁻¹ ∧ 1 ≺ₐ[hlog (Q 3)] (Qbits (1+3) : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                                                                let q2 := (Q (10 ^ 8))⁻¹
                                                                                let q3 := hlog (Q 3)
                                                                                let q4 : (Hy ℝ) := hnatCast (Qbits (1 + 3))
                                                                                have q5 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 1 rfl)
                                                                                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                let q8 := Q 1
                                                                                let q9 := Tropic.Step.one q7
                                                                                have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 0) q8 q9) (@Iff.refl _) q5
                                                                                let q11 := Scale.v (QS 1)
                                                                                have q12 := Tropic.Step.cmp_link q7 q11 q8 q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                let q15 := chainLog (1 + 3)
                                                                                let q16 := hlog (Q (1 + 3))
                                                                                let q17 := Tropic.Step.cost q7 q11
                                                                                have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                let q19 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.cost q7 q3)
                                                                                                                   fun h => q3) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 (chainLog 3)) fun h => chainLog 3)) (Tropic.fork q7 5
                                                                                                                   (Tropic.fork q7 4 (fun h => q9) fun h => q15) (Tropic.fork q7 6 (fun h => q4) (Tropic.fork q7 7 (fun h => q16) fun h =>
                                                                                                                   Tropic.Op.sub q7 q3 (chainLog 3))))) (Tropic.fork q7 12 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q17) fun h => q11)
                                                                                  (Tropic.fork q7 11 (fun h => Q (10 ^ 8)) fun h => q2)) (Tropic.fork q7 14 (Tropic.fork q7 13 (fun h => q8) fun h => 2) (Tropic.fork q7 15 (fun h =>
                                                                                  Tropic.Op.sub q7 2 q11) (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7 q16 q4) fun h => Tropic.Op.sub q7 q16 q15)))) }
                                                                                have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 4 q9 11 rfl rfl)
                                                                                have q21 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q20) 2
                                                                                have q22 := Tropic.spot_intro q7 q19 11 (Q (10 ^ 8)) 11 rfl rfl
                                                                                have q23 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 1) (10 ^ 8) rfl)
                                                                                have q24 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Q (10 ^ 8)) q9) (@Iff.refl _) q23
                                                                                have q25 := Tropic.Mag.ofInv _ _ _ _ q22 _ _ (Tropic.spot_intro q7 q19 12 q2 11 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q24)
                                                                                have q26 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q25)
                                                                                have q27 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q20)
                                                                                let q29 := Tropic.Step.two q7
                                                                                have q30 := Tropic.Mag.ofUnit _ _ (Q 0) _ (Tropic.Mag.negUnit _ _ _ q20)
                                                                                have q33 := fun (q31 : Tropic.Good q7 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q31)
                                                                                have q38 := fun (q28 : Tropic.Cmp q7 q29 q17 q9) => have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 9 q17 11 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q7 q19 4 q9 11 rfl rfl) q28 q33 (Tropic.Mag.twoMark q7 (Q 0)) :); have q35 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                  (Tropic.spot_intro q7 q19 9 q17 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q30 _ q34) (@Tropic.checked q7 q19 _ 11 rfl rfl) :);
                                                                                  have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q9 11 rfl rfl) (@And.right _ _
                                                                                  (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q35 :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q9 11 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q7 q19 13 q8 11 rfl rfl) q10 q12 _ q36 (@Tropic.checked q7 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :)
                                                                                have q39 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q7 q19 9 q17 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 10 q11 11 rfl rfl)
                                                                                  (Tropic.Step.cost_ub _ _ q38) q33 (Tropic.Mag.twoMark q7 q8)
                                                                                have q41 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.rscale q7 q19 _ _ (@Tropic.spot_intro q7 q19 14 _ 11 rfl rfl) q9 _
                                                                                  (Tropic.spot_intro q7 q19 4 q9 11 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 15 _ 11 rfl rfl) q11 _
                                                                                  (Tropic.spot_intro q7 q19 10 q11 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 14 _ 11 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
                                                                                have q43 := Tropic.spot_intro q7 q19 15 (Tropic.Op.sub q7 2 q11) 11 rfl rfl
                                                                                have q44 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 q11)) (Tropic.Op.leSub q7 2 q11) (Scale.two_le (QS 1))
                                                                                have q47 := fun (q40 : ¬Tropic.Promo q7 true q9 q11) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 10 q11 11 rfl rfl) q40 :);
                                                                                  have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15)))
                                                                                  (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q43 q44) :);
                                                                                  (Tropic.Lin.finish q7 q19 true q9 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q7 q19 4 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 2)))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 15)) (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 11 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15)))))
                                                                                     (Tropic.Lin.plus _ _ _ _ _ q41 _ q45) 1 (@Tropic.checked q7 q19 _ 11 rfl rfl) (Tropic.Step.pos_one q7) :)
                                                                                have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
                                                                                have q49 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 10 q11 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q9 11 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                                                  (Tropic.Step.cmp_link _ q29 _ _ q48 q12) (Tropic.Mag.rootMark q7 q8)
                                                                                have q50 := Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.plus _ _ _ _ q39 _ q49)
                                                                                have q51 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q19 9 q17 11 rfl rfl) _ q50 (@Tropic.checked q7 q19 _ 11 rfl rfl)
                                                                                have q54 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                  (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 11 4))))))) 11 rfl rfl
                                                                                have q56 := fun (q14 : Tropic.Cmp q7 q11 q9 q2) => have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q9 11 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q7 q19 12 q2 11 rfl rfl) q14 q12 q51 :); have q53 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q26 _ q52) :);
                                                                                  have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q9 11 rfl rfl) _ _ q22 q24 q12 _ q53 q54 :); (Tropic.Mag.finish _ _ q55 :)
                                                                                have q57 := @Iff.mpr _ (¬Tropic.Cmp q7 q11 q9 q2) (Iff.refl (¬Grow q11 1 q2)) q56
                                                                                have q62 := Tropic.spot_intro q7 q19 16 (Tropic.Op.sub q7 q16 q4) 11 rfl rfl
                                                                                have q63 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q16 q4)) (Tropic.Op.leSub q7 q16 q4) (@And.left _ _ (@Qbits_cmp _))
                                                                                have q67 := fun (q60 : ¬Tropic.Cmp q7 q29 q16 q4) => have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 6 q4 11 rfl rfl) q60 :);
                                                                                  have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16)))
                                                                                  (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q62 q63) :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q16 _ (@Tropic.Lin.radd q7 q19 _ _
                                                                                  (@Tropic.spot_intro q7 q19 16 _ 11 rfl rfl) q4 _ (@Tropic.spot_intro q7 q19 6 q4 11 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 7 q16 11 rfl rfl)
                                                                                  (@Tropic.Op.subRow q7 q16 q4))) _ q64 :); (Tropic.Lin.finish q7 q19 true q16 true (Tropic.Pack.spot (Nat.pow 11 7))
                                                                                                                               (Tropic.spot_intro q7 q19 7 q16 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                               (Tropic.Pack.spot (Nat.pow 11 16)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                               (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap
                                                                                                                               (Tropic.Pack.spot (Nat.pow 11 16))))) q65 0 (@Tropic.checked q7 q19 _ 11 rfl rfl) (@Iff.mp _ _
                                                                                  (@Tropic.Op.ltNot q7 _ q16) (@And.left _ _ (@logQ_large _))) :)
                                                                                let q69 := Tropic.Step.zero q7
                                                                                have q71 := fun (q68 : Tropic.Good q7 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q69 q16) (@And.left _ _
                                                                                  (@logQ_large _)) (Tropic.Step.of_zero q7 q16 true q68)
                                                                                have q72 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q71
                                                                                have q74 := @Iff.mp _ (¬Tropic.Cmp q7 q29 q3 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@logQ_large _)))
                                                                                have q75 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q20)
                                                                                have q78 := fun (q76 : Tropic.Good q7 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 q69 q3) (@And.left _ _
                                                                                  (@logQ_large _)) (Tropic.Step.of_zero q7 q3 true q76)
                                                                                have q79 := Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.cost_lb q7 q3) q78
                                                                                have q86 := fun (q73 : Tropic.Cmp q7 q29 (Tropic.Step.cost q7 q3) q9) => have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 q19 0 _ 11 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q7 q19 4 q9 11 rfl rfl) q73 q79 (Tropic.Mag.rootMark q7 q29) :); have q81 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                  (@Tropic.spot_intro q7 q19 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q75 _ q80) (@Tropic.checked q7 q19 _ 11 rfl rfl) :);
                                                                                  have q82 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q19 0 _ 11 rfl rfl) q81 :); have q83 := (Tropic.Mag.plus _ _ _ _ q82 _
                                                                                  (@Tropic.Mag.weak q7 q19 q29 q29 q3 _ (Tropic.spot_intro q7 q19 1 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 0 _ 11 rfl rfl)
                                                                                  (Tropic.Step.cost_lb q7 q3) q78 (Tropic.Mag.rootMark q7 q29)) :); have q84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q20) _ q83 :);
                                                                                  have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q3 11 rfl rfl) q74 q12 _ q84
                                                                                  (@Tropic.checked q7 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :)
                                                                                have q87 := Tropic.Mag.weak _ _ _ q29 _ _ (@Tropic.spot_intro q7 q19 0 _ 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q3 11 rfl rfl)
                                                                                  (Tropic.Step.cost_ub _ _ q86) q79 (Tropic.Mag.twoMark q7 (chainLog 3))
                                                                                have q88 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q19 2 _ 11 rfl rfl) (Tropic.Mag.rootMark q7 (chainLog 3))
                                                                                have q89 := Tropic.spot_intro q7 q19 3 (chainLog 3) 11 rfl rfl
                                                                                have q91 := Tropic.spot_intro q7 q19 8 (Tropic.Op.sub q7 q3 (chainLog 3)) 11 rfl rfl
                                                                                have q92 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q3 _) (@chainLog_def _))
                                                                                have q96 := fun (q90 : ¬Tropic.Promo q7 true q3 (chainLog 3)) => have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q89 q90) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q91 q92) :);
                                                                                  have q94 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q3 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 8 _ 11 rfl rfl) _ _ q89 q3 _
                                                                                  (Tropic.spot_intro q7 q19 1 q3 11 rfl rfl) (@Tropic.Op.subRow q7 q3 _))) _ q93 :);
                                                                                  (Tropic.Lin.finish q7 q19 true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q7 q19 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) q94 0
                                                                                     (@Tropic.checked q7 q19 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q69 q3) (@And.left _ _ (@logQ_large _))) :)
                                                                                have q97 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q96)
                                                                                have q98 := Tropic.Mag.weak _ _ _ q29 _ _ q89 _ _ (@Tropic.spot_intro q7 q19 2 _ 11 rfl rfl) (Tropic.Step.cost_lb q7 (chainLog 3))
                                                                                  (Tropic.Step.cmp_link _ q29 _ _ q97 q78) (Tropic.Mag.twoMark q7 (chainLog 3))
                                                                                have q99 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q7 q19 1 q3 11 rfl rfl) _ _ q89 q97 q78 (Tropic.Mag.twoMark q7 (chainLog 3))
                                                                                have q100 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q87 _ q88) _ (Tropic.Mag.plus _ _ _ _ q98 _ q99)
                                                                                have q101 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 q19 0 _ 11 rfl rfl) _ q100 (@Tropic.checked q7 q19 _ 11 rfl rfl)
                                                                                have q104 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 17 _ 11 rfl rfl) q15 _
                                                                                  (Tropic.spot_intro q7 q19 5 q15 11 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 7 q16 11 rfl rfl) (@Tropic.Op.subRow q7 q16 q15)))
                                                                                have q106 := Tropic.spot_intro q7 q19 17 (Tropic.Op.sub q7 q16 q15) 11 rfl rfl
                                                                                have q107 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q16 q15)) (Tropic.Op.eqSub q7 q16 q15) (chainLog_def (1 + 3))
                                                                                have q109 := chainLog_gap (@Nat.le_of_ble_eq_true (Nat.succ 3) (1 + 3) rfl)
                                                                                have q110 := @Iff.mp _ (¬Tropic.Cmp q7 (chainLog 3) q15 q9) (@Iff.refl _) q109
                                                                                have q112 := fun (q103 : ¬Tropic.Cmp q7 q29 q15 q16) => have q105 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                  (Tropic.spot_intro q7 q19 7 q16 11 rfl rfl) q103 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q105
                                                                                  (Tropic.Pack.spot (Nat.pow 11 17)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q106 q107) :);
                                                                                  (Tropic.Lin.finish q7 q19 false q15 true (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q7 q19 5 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 17)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.spot (Nat.pow 11 17))))
                                                                                     (Tropic.Lin.plus _ _ _ _ _ q104 _ q108) 0 (@Tropic.checked q7 q19 _ 11 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q110) :)
                                                                                have q113 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 5 q15 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 7 q16 11 rfl rfl)
                                                                                  (Classical.byContradiction q112) (Tropic.Step.cmp_z _ _ _ _ q110) (Tropic.Mag.twoMark q7 (chainLog 3))
                                                                                have q114 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 7 q16 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q4 11 rfl rfl)
                                                                                  (Classical.byContradiction q67) q71 (Tropic.Mag.twoMark q7 (chainLog 3))
                                                                                have q116 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))))) 11 rfl rfl
                                                                                have q118 := fun (q1 : ¬(Scale.Tiny (QS 1) q2 ∧ Much q3 1 q4)) => have q59 := (fun (q13 : ¬Tropic.Cmp q7 q3 q4 q9) => have q58 := (@And.intro (Scale.Tiny
                                                                                  (QS 1) q2) (Much q3 1 q4) q57 (@Iff.mpr _ _ (@Iff.refl _) q13) :); (q1 q58 :) :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                  (Tropic.spot_intro q7 q19 6 q4 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q9 11 rfl rfl) (Classical.byContradiction q59) q72 q101 :);
                                                                                  have q115 := (Tropic.Mag.plus _ _ _ _ q102 _ (Tropic.Mag.plus _ _ _ _ q113 _ q114) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                  (Tropic.spot_intro q7 q19 4 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q19 5 q15 11 rfl rfl) q110 q12 _ q115 q116 :); (Tropic.Mag.finish _ _ q117 :)
                                                                                exact Classical.byContradiction q118)
example : Q (2+2) = Q 4 := by (set_option backward.isDefEq.respectTransparency false in
                               exact Classical.byContradiction (fun (q1 : ¬Q (2 + 2) = Q 4) => q1 rfl))

end OAI.NumberTheory.RankCircuits.ScaleSeq
