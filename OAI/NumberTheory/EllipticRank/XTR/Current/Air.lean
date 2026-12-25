-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Room

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

abbrev base := SlackN 700000000
abbrev root := SlackS 700000000

/-- A log-cardinality manageable type. -/
class Air (I : NSA.Obj.{0}) : Prop where
  finite : HFinite I
  size : ∃ n : ℕˢ, root.Mod n ∧ hcard I ≤ 2^n

namespace Air

private theorem exp_bound (i n : ℕˢ) (h : i ≤ 2^n) : (i : ℝˢ) ≤ hexp n := by
  (suffices q0 : ∀ (i n : ℕ), i ≤ Nat.cast (nat_lit 2) ^ n → Nat.cast i ≤ Real.exp (Nat.cast n) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q26 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ n : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i =>
        Nat.cast 2 ^ q4 i : (ShelfModel.Sample → ℕ)) :) q6 q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q25 := (fun (q11 : Reidx q1) (q12 : (∀ (i : ShelfModel.Sample), q2
        (q11.run i) ≤ Nat.cast 2 ^ q4 (q11.run i) :)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast i) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast i) _ (fun i => Nat.cast (q2 (q11.run i)))
        (@Transfer.Prog.models_empty q11.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :);
        have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q4 (q11.run i)))
        (@Transfer.Prog.models_empty q11.stage) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (hnatCast n)) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp (hnatCast n)) _ (fun i =>
        Real.exp (Nat.cast (q4 (q11.run i)))) q15 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 _ _ (q12 q22) :); (Transfer.doneBase q11.stage _
        (Transfer.finish _ _ q21 q23) :) :); (Transfer.dischargeProof _ _ _ h _ q10 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
      exact Transfer.doneClose _ _ q30); clear i n h; intro i n h)
  rw [← mul_one (n:ℝ),Real.exp_nat_mul]
  exact le_trans (show (i:ℝ) ≤ 2 ^ n by exact_mod_cast h)
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)

theorem log (I : NSA.Obj.{0}) [Air I] : root.Mod (hlog (hcard I)) := by
  obtain ⟨n,m,h⟩ := Air.size (I := I)
  have b (i : ℕˢ) (e : (i:ℝˢ) ≤ hexp n) : 0 ≤ hlog i ∧ hlog i ≤ n := by
    (suffices q0 : ∀ (i n : ℕ), Nat.cast i ≤ Real.exp (Nat.cast n) → 0 ≤ Real.log (Nat.cast i) ∧ Real.log (Nat.cast i) ≤ Nat.cast n from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := fixed ℝ
        have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast i) _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast i) _ (fun i => Nat.cast (q2 i))
          (@Transfer.Prog.models_empty q1) q7 :); have q34 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :);
          have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast n) _ (fun i => Nat.cast (q4 i))
          (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (hnatCast n)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hexp (hnatCast n)) _ (fun i => Real.exp
          (Nat.cast (q4 i))) q9 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q33 := (fun (q16 : Reidx q1) (q17 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q16.run i)) ≤ Real.exp (Nat.cast (q4
          (q16.run i)))) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage ℝ 0) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ i _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast i) _ q19 :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast i) _ (fun i => Nat.cast (q2 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1
          (hnatCast i)) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hlog (hnatCast i)) _ (fun i => Real.log (Nat.cast (q2 (q16.run i)))) q18 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hlog (hnatCast i)) _ (fun i => Real.log (Nat.cast (q2 (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) q22 :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q5 q16) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast n) _ (fun i => Nat.cast (q4 (q16.run i))) q25 q27 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q28 :); have q31 := (fun (q30 : ShelfModel.Sample) => q0 _ _ (q17 q30) :); have q32 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q24 q29) q31 :); (Transfer.doneBase q16.stage _ q32 :) :);
          (Transfer.dischargeProof _ _ _ e _ q15 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
        exact Transfer.doneClose _ _ q38); clear n m h i e; intro i n e)
    cases i with
    | zero => simp
    | succ _ => exact ⟨Real.log_nonneg (by simp), (Real.log_le_iff_le_exp (by positivity)).mpr e⟩
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := hlog (hnatCast (hcard I))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Slack 700000000
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
   let q9 := Tropic.Step.one q5
   have q10 := Tropic.Step.cmp_link q5 (Scale.v root) q6 q9 (@And.right _ _ (@SlackS_cmp _)) q8
   have q12 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast n))) (Tropic.Op.leSub q5 q2 (hnatCast n)) (And.right (b _ (exp_bound _ _ h)))
   have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) 3 (Tropic.Op.sub q5 q2
     (hnatCast n)) 7 rfl rfl
   have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) 2 (hnatCast n) 7 rfl rfl
   have q23 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) 0 q9 7 rfl rfl
   have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) 1 q2 7 rfl rfl
   have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q29 := fun (q1 : ¬Scale.Mod root q2) => have q19 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (And.left (b _ (exp_bound _ _ h))) q17 :); (Tropic.Step.cmp_z q5
     (Scale.v root) q2 q9 q1 q18 :) :); have q21 := (fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast n)) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q13 q12) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _
     (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q15 :); (Tropic.Lin.finish q5
     ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 q2 (hnatCast n)) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
     (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21)
     (Tropic.Step.cmp_z q5 (Scale.v root) q2 q9 q1) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q23 m q22 (Tropic.Mag.rootMark q5 (Scale.v root)) :); have q25 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.weak q5 _ _ _ q2 _
     (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q14 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v root) q2 q9 q1) (@Tropic.Mag.twoMark q5 _)) :);
     have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q26 q1 q10 _ q25 q27 :); (Tropic.Mag.finish _ _ q28 :)
   exact Classical.byContradiction q29)

end Air

scoped instance (priority := 10) (I : NSA.Obj.{0}) [Air I] : Testable I := by
  have := Air.finite (I := I)
  obtain ⟨n,m,h⟩ := Air.size (I := I)
  have b : (n:ℝˢ) ≤ Slack 1 := by unfold root at *; (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := Slack 1
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Slack 700000000
                                                     have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                                                       (Tropic.Step.of_zero q5 q6 true q3)
                                                     let q9 := Scale.v (SlackS 700000000)
                                                     let q10 := Tropic.Step.one q5
                                                     have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@SlackS_cmp _)) q8
                                                     let q13 := Tropic.Step.two q5
                                                     let q14 := Tropic.Step.cost q5 q9
                                                     have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q16 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q10) (Tropic.fork q5 2 (fun h => q9) fun h => q2))
                                                                                        (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => hnatCast n) fun h => Tropic.Op.sub q5 (hnatCast n) q2) (Tropic.fork q5 6 (fun h => 2) fun h =>
                                                       Tropic.Op.sub q5 2 q9)) }
                                                     have q17 := Tropic.spot_intro q5 q16 5 (Tropic.Op.sub q5 (hnatCast n) q2) 11 rfl rfl
                                                     have q18 := Tropic.spot_intro q5 q16 4 (hnatCast n) 11 rfl rfl
                                                     have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) _ _ q18 (Tropic.Op.subRow q5 (hnatCast n) q2)
                                                     have q20 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                     have q28 := @Nat.le_of_ble_eq_true (Nat.succ 1) 700000000 rfl
                                                     have q29 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q2 q10) (@Iff.refl _) (Slack_gap q28)
                                                     have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 1 q10 11 rfl rfl)
                                                     have q32 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q31)
                                                     have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q2 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                     have q35 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ q31)
                                                     have q38 := fun (q36 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
                                                     have q47 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.rscale q5 q16 _ _ (@Tropic.spot_intro q5 q16 6 _ 11 rfl rfl) q10 _
                                                       (Tropic.spot_intro q5 q16 1 q10 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 7 _ 11 rfl rfl) q9 _
                                                       (Tropic.spot_intro q5 q16 2 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 6 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q9)))
                                                     have q49 := Tropic.spot_intro q5 q16 7 (Tropic.Op.sub q5 2 q9) 11 rfl rfl
                                                     have q50 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q9)) (Tropic.Op.leSub q5 2 q9) (Scale.two_le (SlackS 700000000))
                                                     have q53 := fun (q46 : ¬Tropic.Promo q5 true q10 q9) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q9 11 rfl rfl) q46 :);
                                                       have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))
                                                       (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q49 q50) :); (Tropic.Lin.finish q5 q16 true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q16 1 q10 11 rfl rfl) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                          (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot
                                                                                                          (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                          (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q51) 1
                                                                                                          (@Tropic.checked q5 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                     have q54 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53)
                                                     have q55 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q10 11 rfl rfl) (@And.left _ _ (@SlackS_cmp _))
                                                       (Tropic.Step.cmp_link _ q13 _ _ q54 q11) (Tropic.Mag.rootMark q5 q6)
                                                     have q60 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 3)))))) 11 rfl rfl
                                                     have q62 := fun (q1 : ¬hnatCast n ≤ q2) => have q23 := (fun (q21 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (hnatCast n) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2)
                                                       (@Tropic.Step.sign_cover q5 _ q21)) :); have q24 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q17 (Classical.byContradiction q23) :); have q27 := (fun (q12 : ¬Tropic.Cmp q5 q13 q2
                                                       (hnatCast n)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q12) (Tropic.Pack.spot
                                                       (Nat.pow 11 5)) q24 :); (Tropic.Lin.finish q5 q16 true q2 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q25) 0 (@Tropic.checked q5 q16 _ 11 rfl rfl) (@Iff.mp _ _
                                                       (@Tropic.Op.ltNot q5 _ q2) (@And.left _ _ (@Slack_growth _))) :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) :);
                                                       have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) _ _ q18 (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q5
                                                       (Q 509999999)) :); have q44 := (fun (q33 : Tropic.Cmp q5 q13 q14 q10) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q14 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q16 1 q10 11 rfl rfl) q33 q38 (Tropic.Mag.twoMark q5 (Q 509999999)) :); have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q14 11 rfl rfl) _
                                                       (Tropic.Mag.plus _ _ _ _ q35 _ q39) (@Tropic.checked q5 q16 _ 11 rfl rfl) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q5 q16 1 q10 11 rfl rfl) m q30 q40 :);
                                                       have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) q34 q11 _ (Tropic.Mag.plus _ _ _ _ q41 _ q42)
                                                       (@Tropic.checked q5 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q5 q16 0 q14 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q16 2 q9 11 rfl rfl) (Tropic.Step.cost_ub _ _ q44) q38 (Tropic.Mag.twoMark q5 q6) :); have q56 := (Tropic.Mag.plus _ _ _ _ q32 _
                                                       (Tropic.Mag.plus _ _ _ _ q45 _ q55) :); have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q14 11 rfl rfl) _ q56 (@Tropic.checked q5 q16 _ 11 rfl rfl) :);
                                                       have q58 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q5 q16 1 q10 11 rfl rfl) m q30 q57 :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) _ _ q18 (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q5 q6) :);
                                                       have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q2 11 rfl rfl) q29 q11 _
                                                       (Tropic.Mag.plus _ _ _ _ q58 _ q59) q60 :); (Tropic.Mag.finish _ _ q61 :)
                                                     exact Classical.byContradiction q62)
  have d : hexp n ≤ Cloud 1 := by unfold Cloud; (suffices q0 : ∀ (n : ℕ) (capture : ℝ), Nat.cast n ≤ capture → Real.exp (Nat.cast n) ≤ Real.exp capture from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q6 := Slack 1
                                                    have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                      (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q27 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 q6 q4) =>
                                                      have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _ q4 q9 q5 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q26 := (fun
                                                      (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q12.run i)) ≤ q4 (q12.run i)) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
                                                      (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q14 :);
                                                      have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 (q12.run i))) (@Transfer.Prog.models_empty q12.stage) q15 :);
                                                      have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (hnatCast n)) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp (hnatCast n)) _ (fun i =>
                                                      Real.exp (Nat.cast (q2 (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _ (fun i => q4 (q12.run i))
                                                      (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q5 q12) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q6) _ q19 :); have q21 := (Transfer.Prog.models_push _
                                                      (fun ρ => ℝ) (fixed ℝ) _ (hexp q6) _ (fun i => Real.exp (q4 (q12.run i))) q18 q20 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); have q24 := (fun
                                                      (q23 : ShelfModel.Sample) => q0 _ _ (q13 q23) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q22 q24) :) :); (Transfer.dischargeProof _ _ _ b _ q11 q26 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :)
                                                    exact Transfer.doneClose _ _ q31); clear n m h b; intro n capture b); exact Real.exp_le_exp.mpr b
  rw [testable_iff_card]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hcard I)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Slack 700000000
   let q7 := Tropic.Step.zero q5
   have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
   let q10 := Tropic.Step.one q5
   have q11 := Tropic.Step.cmp_link q5 (Scale.v root) q6 q10 (@And.right _ _ (@SlackS_cmp _)) q9
   let q12 := Cloud 1
   have q13 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
     (Tropic.fork q5 4 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 7 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp
     (hnatCast n)) q12))) }) 0 q10 11 rfl rfl
   have q14 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 horizonH q12) _ (Tropic.Mag.ofOne _ _ _ q13)
   have q15 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
     (Tropic.fork q5 4 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 7 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp
     (hnatCast n)) q12))) }) 2 (Tropic.Step.cost q5 q12) 11 rfl rfl
   have q16 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 horizonH q12)
   have q17 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q16)
   have q20 := fun (q18 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q7 q12) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.of_zero q5 q12 true q18)
   let q21 := Tropic.Step.two q5
   have q22 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
     (Tropic.fork q5 4 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 7 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp
     (hnatCast n)) q12))) }) 3 q12 11 rfl rfl
   have q23 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 horizonH q12)
   have q24 := Tropic.Mag.weak _ _ _ q21 _ _ q22 _ _ q15 (Tropic.Step.cost_lb q5 q12) q20 q23
   have q26 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) q12 _ q22 _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q12)))
   have q27 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
     (Tropic.fork q5 4 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 7 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp
     (hnatCast n)) q12))) }) 6 (Tropic.Op.sub q5 q2 (hexp (hnatCast n))) 11 rfl rfl
   have q28 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hexp (hnatCast n)))) (Tropic.Op.leSub q5 q2 (hexp (hnatCast n))) (Air.exp_bound _ _ h)
   have q29 := Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q27 q28)
   have q30 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
     (Tropic.fork q5 4 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 7 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp
     (hnatCast n)) q12))) }) 8 (Tropic.Op.sub q5 (hexp (hnatCast n)) q12) 11 rfl rfl
   have q31 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (hexp (hnatCast n)) q12)) (Tropic.Op.leSub q5 (hexp (hnatCast n)) q12) d
   have q40 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
     (Tropic.fork q5 4 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 7 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp
     (hnatCast n)) q12))) }) 1 q2 11 rfl rfl
   have q41 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 7 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp (hnatCast n)) q12))) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 1))))))) 11 rfl rfl
   have q43 := @Iff.mp _ (¬Tropic.Cmp q5 q12 horizonH q10) (Iff.refl (¬Grow q12 horizonH 1)) (And.right (And.right (Cloud_growth 1)))
   have q44 := Tropic.Mag.plus _ _ _ _ q14 _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q12 q16)) _ (@Tropic.Mag.weak q5 _ _ q21 _ _
     (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 q12 _ q10 q43) q23))
   have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q43 q11 _ q44 (@Tropic.checked q5 _ _ 11 rfl rfl)
   have q47 := fun (q1 : ¬Grow horizonH q2 1) => have q35 := (fun (q33 : Tropic.Good q5 true true q2) => have q34 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard I)) q33 :); (Tropic.Step.cmp_z q5 horizonH q2 q10 q1 q34 :) :);
     have q37 := (fun (q25 : ¬Tropic.Cmp q5 q21 q2 q12) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q25) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q30 q31) :); (Tropic.Lin.finish q5
     ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => horizonH) fun h =>
     Tropic.Step.cost q5 horizonH) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 7 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp (hnatCast n)) q12))) }) true q2 true (Tropic.Pack.spot
     (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q35 :) :);
     have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ q22 (Classical.byContradiction q37) (Tropic.Step.cmp_z q5 horizonH q2 q10 q1) q23 :); have q39 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q14 _ q17) _ (Tropic.Mag.plus _ _ _ _ q24 _ q38) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q40 q1 q11 _ q39 q41 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q42 q45) :)
   exact Classical.byContradiction q47)

variable {I J : NSA.Obj.{0}}

instance (priority := low) [root.Small I] : Air I :=
  ⟨root.small_hFinite I, hcard I,root.small_mod I, by
    (suffices q0 : ∀ {I : Type}, Nat.card I ≤ Nat.cast (nat_lit 2) ^ Nat.card I from (by
        set_option backward.isDefEq.respectTransparency false in
        have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 i))
          (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (hcard I)) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ hcard I : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i =>
          Nat.cast 2 ^ Nat.card (q2 i) : (ShelfModel.Sample → ℕ)) :) q6 q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q12 := (Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) => @q0
          (q2 q11)) :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q13 :)
        exact Transfer.doneClose _ _ q15); rename_i qc0; clear I instAirOfSmallRoot qc0; intro I); exact (Nat.lt_two_pow_self).le⟩

instance [Air I] [Air J] : Air (I ×ᵢ J) := by
  obtain ⟨m,r,b⟩ := Air.size (I := I)
  obtain ⟨n,s,d⟩ := Air.size (I := J)
  refine ⟨inferInstance,m+n,by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Hy ℝ) := hnatCast m + hnatCast n
                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                           let q6 := Slack 700000000
                                           have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                                             (Tropic.Step.of_zero q5 q6 true q3)
                                           let q9 := Tropic.Step.one q5
                                           have q10 := Tropic.Step.cmp_link q5 (Scale.v root) q6 q9 (@And.right _ _ (@SlackS_cmp _)) q8
                                           let q12 := Tropic.Step.two q5
                                           have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => hnatCast m) }) 3
                                             (hnatCast m) 7 rfl rfl
                                           have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => hnatCast m) }) 2
                                             (hnatCast n) 7 rfl rfl
                                           have q15 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => hnatCast m) }) 1 q2 7 rfl rfl
                                           have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q2)
                                           have q17 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                           have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => hnatCast m) }) 0 q9 7 rfl rfl
                                           have q29 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => hnatCast m) }) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                           have q31 := fun (q1 : ¬Scale.Mod root q2) => have q21 := (fun (q18 : Tropic.Cmp q5 q12 q2 (hnatCast m)) => have q19 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q13 q9 _
                                             (@Tropic.spot_intro q5 _ 0 q9 7 rfl rfl) r (@Tropic.Step.cmp_link q5 q12 q2 _ q18 (@Tropic.Step.cmp_z q5 _ q2 q9 q1)) (@Tropic.Mag.rootMark q5 _)) _
                                             (@Tropic.Mag.weak q5 _ _ q12 q2 _ q15 _ _ q13 q18 (@Tropic.Step.cmp_z q5 _ q2 q9 q1) (@Tropic.Mag.twoMark q5 _)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (@Tropic.spot_intro q5 _ 0 q9 7 rfl rfl) _ _ q15 q1 q10 _ q19 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q20 :) :); have q24 := (fun (q11 : ¬Tropic.Cmp q5 q12 q2
                                             (hnatCast n)) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q21) (Tropic.Pack.spot (Nat.pow 7 2))
                                             (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q11) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q17 _ q22) 0
                                             (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v root) q2 q9 q1) :) :); have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z q5
                                             (Scale.v root) q2 q9 q1) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q26 s q25 (Tropic.Mag.rootMark q5 (Scale.v root)) :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _
                                             (@Tropic.Mag.weak q5 _ _ q12 q2 _ q15 _ _ q14 (Classical.byContradiction q24) (Tropic.Step.cmp_z q5 (Scale.v root) q2 q9 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                             have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q15 q1 q10 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
                                           exact Classical.byContradiction q31),?_⟩
  (suffices q0 : ∀ {I : Type} (m : ℕ), Nat.card I ≤ Nat.cast (nat_lit 2) ^ m → ∀ {J : Type} (n : ℕ), Nat.card J ≤ Nat.cast (nat_lit 2) ^ n → Nat.card (I × J) ≤ Nat.cast (nat_lit 2) ^ (m + n) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 i))
        (@Transfer.Prog.models_empty q1) q7 :); have q50 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 m) _
        (@Transfer.Prog.models_push q1 _ _ _ _ m _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ ((2 ^ m : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q4 i : (ShelfModel.Sample → ℕ)) :) q8 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q49 := (fun (q13 : Reidx q1)
        (q14 : (∀ (i : ShelfModel.Sample), Nat.card (q2 (q13.run i)) ≤ Nat.cast 2 ^ q4 (q13.run i) :)) => have q47 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q13.stage J q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ J _ q15 (@Transfer.Prog.models_empty q13.stage) q16 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (hcard J) _ (fun i => Nat.card (q15 i)) (@Transfer.Prog.models_empty q13.stage) q20 :); have q45 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q13.stage n q17) => have q22 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _ (@Transfer.Prog.models_push _ _ _ _ _ n _ q17 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std _ ℕ _)) q18) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ n : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q17 i : (ShelfModel.Sample → ℕ)) :) q21 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q23 :); have q44 := (fun (q25 : Reidx q13.stage) (q26 : (∀ (i : ShelfModel.Sample), Nat.card (q15 (q25.run i)) ≤ Nat.cast 2 ^ q17 (q25.run i) :)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q13.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q13) q25) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ J _ (fun i => q15 (q25.run i)) q27 (Rep.reidx q16 q25) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (ProdObj I J) _ (fun i => q2 (q13.run (q25.run i)) × q15 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ProdObj I J)) _ q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (ProdObj I J)) _ (fun i => Nat.card (q2 (q13.run (q25.run i)) × q15 (q25.run i))) (@Transfer.Prog.models_empty q25.stage) q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℕ (Nat.cast 2)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ m _ (fun i => q4 (q13.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q5 q13) q25) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q17
        (q25.run i)) q34 (Rep.reidx q18 q25) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m n) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m + n) _ (fun i => q4
        (q13.run (q25.run i)) + q17 (q25.run i)) q33 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (m + n)) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        ((2 ^ (m + n) : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ (q4 (q13.run (q25.run i)) + q17 (q25.run i)) : (ShelfModel.Sample → ℕ)) :) q32 q38 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :);
        have q42 := (fun (q41 : ShelfModel.Sample) => q0 _ (q14 (q25.run q41)) _ (q26 q41) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q40 q42) :) :); (Transfer.dischargeProof _ _ _ d _ q24 q44 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage (Type 1) Type) q47 :) :); (Transfer.dischargeProof _ _ _ b _ q12 q49 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :)
      exact Transfer.doneClose _ _ q54); rename_i qc1 qc0; clear I J instAirProdObj qc1 qc0 m r b n s d; intro I m b J n d)
  rw [Nat.card_prod,pow_add]; gcongr

instance [root.Small I] [Air J] : Air (I ⟶ᵢ J) := by
  obtain ⟨n,s,d⟩ := Air.size (I := J)
  refine ⟨inferInstance,n*hcard I,by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1 _
                                                 let q2 : (Hy ℝ) := hnatCast n * hnatCast (hcard I)
                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                 let q6 := Slack 700000000
                                                 have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                                                   (Tropic.Step.of_zero q5 q6 true q3)
                                                 let q9 := Tropic.Step.one q5
                                                 have q10 := Tropic.Step.cmp_link q5 (Scale.v root) q6 q9 (@And.right _ _ (@SlackS_cmp _)) q8
                                                 have q11 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => hnatCast
                                                   (hcard I)) }) 0 q9 11 rfl rfl
                                                 have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
                                                 have q23 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => hnatCast
                                                   (hcard I)) }) 1 q2 11 rfl rfl
                                                 have q24 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) fun h => hnatCast (hcard I)) })
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                                                 have q26 := fun (q1 : ¬Scale.Mod root q2) => have q13 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v root) _ q12) _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofMul q5 _ _ _
                                                   (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) rfl (@Tropic.Step.cmp_z q5 _ q2 q9 q1))) :);
                                                   have q16 := (fun (q14 : Tropic.Good q5 false false (hnatCast (hcard I))) => have q15 := (Tropic.Step.prod_right q5 (hnatCast n) (hnatCast (hcard I)) q2 rfl q14 :); (Tropic.Step.cmp_z q5
                                                   (Scale.v root) q2 q9 q1 q15 :) :); have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) _ _ q11 (@Scale.small_mod _ _ qi1) q16 (Tropic.Mag.rootMark q5
                                                   (Scale.v root)) :); have q20 := (fun (q18 : Tropic.Good q5 false false (hnatCast n)) => have q19 := (Tropic.Step.prod_left q5 (hnatCast n) (hnatCast (hcard I)) q2 rfl q18 :);
                                                   (Tropic.Step.cmp_z q5 (Scale.v root) q2 q9 q1 q19 :) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) _ _ q11 s q20 (Tropic.Mag.rootMark q5
                                                   (Scale.v root)) :); have q22 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q17 _ q21) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q23 q1 q10 _ q22 q24 :);
                                                   (Tropic.Mag.finish _ _ q25 :)
                                                 exact Classical.byContradiction q26),?_⟩
  have i : HFinite I := inferInstance
  have j : HFinite J := inferInstance
  (suffices q0 : ∀ {J : Type} (n : ℕ), Nat.card J ≤ Nat.cast (nat_lit 2) ^ n → ∀ {I : Type}, Finite I → Finite J → Nat.card (I → J) ≤ Nat.cast (nat_lit 2) ^ (n * Nat.card I) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q30 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (n * hcard I)
      have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q2 i))
        (@Transfer.Prog.models_empty q1) q7 :); have q49 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _
        (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ ((2 ^ n : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q4 i : (ShelfModel.Sample → ℕ)) :) q8 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q48 := (fun (q13 : Reidx q1)
        (q14 : (∀ (i : ShelfModel.Sample), Nat.card (q2 (q13.run i)) ≤ Nat.cast 2 ^ q4 (q13.run i) :)) => have q46 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q13.stage I q15) => have q17 := (Transfer.tr_fact (IsHFinite I) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ q15 (@Transfer.Prog.models_empty _) q16)) :); have q45 := (fun (q18 : Reidx q13.stage) (q19 : ∀ (i : ShelfModel.Sample), Finite (q15
        (q18.run i))) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q13.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q13) q18) :);
        have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q20 :); have q43 := (fun (q22 : Reidx q18.stage) (q23 : ∀ (i : ShelfModel.Sample), Finite (q2 (q13.run (q18.run (q22.run i))))) =>
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q15 (q18.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q16 q18) q22) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q13.run (q18.run (q22.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q18) q22) :);
        have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Arr I J) _ (fun i => q15 (q18.run (q22.run i)) → q2 (q13.run (q18.run
        (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Arr I J)) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Arr I J)) _
        (fun i => Nat.card (q15 (q18.run (q22.run i)) → q2 (q13.run (q18.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage ℕ (Nat.cast 2)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q13.run (q18.run (q22.run i))))
        (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q18) q22) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q24 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q15 (q18.run (q22.run i)))) q32 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n (hcard I)) _ q34 :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (n * hcard I) _ (fun i => q4 (q13.run (q18.run (q22.run i))) * Nat.card (q15 (q18.run (q22.run i)))) q31 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        ((2 ^ (n * hcard I) : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ (q4 (q13.run (q18.run (q22.run i))) * Nat.card (q15 (q18.run (q22.run i)))) : (ShelfModel.Sample → ℕ)) :) q29
        (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q36) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q41 := (fun (q39 : ShelfModel.Sample) => q0 _ (q14 (q18.run (q22.run q39))) (q19 (q22.run q39))
        (q23 q39) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q38 q41) :) :); (Transfer.dischargeProof _ _ _ j _ (Transfer.tr_fact (IsHFinite J) _ q21) q43 :) :); (Transfer.dischargeProof _ _ _ i _ q17 q45 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage (Type 1) Type) q46 :) :); (Transfer.dischargeProof _ _ _ d _ q12 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q49 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :)
      exact Transfer.doneClose _ _ q53); rename_i qc1 qc0; clear I J instAirArrOfSmallRoot qc1 qc0 n s d i j; intro J n d I i j)
  rw [Nat.card_fun,pow_mul]; gcongr

instance [root.Small I] : Air (HFinset I) := by
  have i : HFinite I := inferInstance
  refine ⟨by (suffices q0 : ∀ {I : Type}, Finite I → Finite (Finset I) from (by
                 set_option backward.isDefEq.respectTransparency false in
                 have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                   (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q11 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) =>
                   have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFinset I) _ (fun i => Finset (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 _ _ I q2 q3 q5))) :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q7 :);
                   have q10 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (HFinset I)) _ q8) (fun (q9 : ShelfModel.Sample) => q0 (q6 q9)) :); (Transfer.doneBase q5.stage _ q10 :) :); (Transfer.dischargeProof _ _ _ i _ q4 q11 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q12 :)
                 exact Transfer.doneClose _ _ q14); rename_i qc0; clear I instAirHFinsetOfSmallRoot qc0 i; intro I i); let := Fintype.ofFinite I; infer_instance, hcard I, root.small_mod I,?_⟩
  (suffices q0 : ∀ {I : Type}, Finite I → Nat.card (Finset I) ≤ Nat.cast (nat_lit 2) ^ Nat.card I from (by
      set_option backward.isDefEq.respectTransparency false in
      have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q20 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (HFinset I) _ (fun i => Finset (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 _ _ I q2 q3 q5))) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (HFinset I)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard
        (HFinset I)) _ (fun i => Nat.card (Finset (q2 (q5.run i)))) (@Transfer.Prog.models_empty q5.stage) q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℕ (Nat.cast 2)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i))
        (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card
        (q2 (q5.run i))) q11 q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (hcard I)) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ hcard I : (NSA.Obj.El
        (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ Nat.card (q2 (q5.run i)) : (ShelfModel.Sample → ℕ)) :) q9 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q19 := (Transfer.finish _ _ q17 (fun
        (q18 : ShelfModel.Sample) => q0 (q6 q18)) :); (Transfer.doneBase q5.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ i _ q4 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
      exact Transfer.doneClose _ _ q23); rename_i qc0; clear I instAirHFinsetOfSmallRoot qc0 i; intro I i)
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]

theorem pen (I : Type) [Finite I] : Nat.card (I ≃ I) ≤ 2^(Nat.card I)^2 := by
  calc
    _ ≤ Nat.card (I → I) := Nat.card_le_card_of_injective _ DFunLike.coe_injective
    _ ≤ (2 ^ Nat.card I)^Nat.card I := by rw [Nat.card_fun]; gcongr; exact Nat.lt_two_pow_self.le
    _ = 2^(Nat.card I)^2 := by rw [← pow_mul]; ring_nf

instance [root.Small I] : Air (HPerm I) := by
  have i : HFinite I := inferInstance
  refine ⟨by (suffices q0 : ∀ {I : Type}, Finite I → Finite (I ≃ I) from (by
                 set_option backward.isDefEq.respectTransparency false in
                 have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                   (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q14 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) =>
                   have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _
                   (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) q7 (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _
                   (fun ρ => Type) (GermKit.U.standard Type) _ (HPerm I) _ (fun i => q2 (q5.run i) ≃ q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q10 :);
                   have q13 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (HPerm I)) _ q11) (fun (q12 : ShelfModel.Sample) => q0 (q6 q12)) :); (Transfer.doneBase q5.stage _ q13 :) :); (Transfer.dischargeProof _ _ _ i _ q4 q14 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q15 :)
                 exact Transfer.doneClose _ _ q17); rename_i qc0; clear I instAirHPermOfSmallRoot qc0 i; intro I i); infer_instance, (hcard I)^2,
    by push_cast; (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                   let q5 := Slack 700000000
                   have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q5 true q2)
                   let q8 := Tropic.Step.one q4
                   have q9 := Tropic.Step.cmp_link q4 (Scale.v root) q5 q8 (@And.right _ _ (@SlackS_cmp _)) q7
                   have q10 := Tropic.spot_intro q4 (({ base := 11, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => hnatCast (hcard I) ^ 2) fun h => hnatCast (hcard I)) } : (Tropic.Basis q4)) :) 0 q8 11 rfl rfl
                   have q11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q10)
                   have q15 := Tropic.spot_intro q4 (({ base := 11, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => hnatCast (hcard I) ^ 2) fun h => hnatCast (hcard I)) } : (Tropic.Basis q4)) :) 2 (hnatCast
                     (hcard I)) 11 rfl rfl
                   have q16 := Tropic.spot_intro q4 (({ base := 11, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => hnatCast (hcard I) ^ 2) fun h => hnatCast (hcard I)) } : (Tropic.Basis q4)) :) 1 ((hnatCast
                     (hcard I) ^ 2 : (Hy ℝ)) :) 11 rfl rfl
                   have q17 := @Eq.refl (NSA.Obj.El (fixed ℝ)) ((hnatCast (hcard I) ^ 2 : (Hy ℝ)) :)
                   have q20 := Tropic.Mag.ofUnit q4 (({ base := 11, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => hnatCast (hcard I) ^ 2) fun h => hnatCast (hcard I)) } : (Tropic.Basis q4)) :) (Scale.v root)
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q11
                   have q21 := Tropic.checked q4 (({ base := 11, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => hnatCast (hcard I) ^ 2) fun h => hnatCast (hcard I)) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 11 2)))) 2)))) 11 rfl rfl
                   have q23 := fun (q1 : (¬Scale.Mod root (hnatCast (hcard I) ^ 2) :)) => have q14 := (fun (q12 : Tropic.Good q4 false false (hnatCast (hcard I))) => Tropic.Step.cmp_z q4 (Scale.v root) ((hnatCast
                     (hcard I) ^ 2 : (Hy ℝ)) :) q8 q1 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 _ _ 1 rfl) q12) :); have q18 := (Tropic.Mag.ofUnit _ _ (Scale.v root) _ (Tropic.Mag.ofPow _ _ _ _ q15 _ _ q16 _ q17 q14) :);
                     have q19 := (Tropic.Mag.plus _ _ _ _ q18 _ (@Tropic.Mag.times q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q15 q8 _ q10 (@Scale.small_mod _ I qi1) q14 (@Tropic.Mag.rootMark q4 _)) 2) :);
                     have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q16 q1 q9 _ (Tropic.Mag.plus _ _ _ _ q20 _ q19) q21 :); (Tropic.Mag.finish _ _ q22 :)
                   exact Classical.byContradiction q23),?_⟩
  (suffices q0 : ∀ {I : Type}, Finite I → Nat.card (I ≃ I) ≤ Nat.cast (nat_lit 2) ^ Nat.card I ^ OfNat.ofNat (nat_lit 2) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q14 := hcard I ^ 2
      have q16 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 (hcard I)
      have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q25 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
        (q5.run i)) q7 (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HPerm I) _ (fun i => q2
        (q5.run i) ≃ q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (HPerm I)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard
        (HPerm I)) _ (fun i => Nat.card (q2 (q5.run i) ≃ q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℕ (Nat.cast 2)) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q7 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (hcard I) _ (fun i => Nat.card (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => Nat.card (q2 (q5.run i)) ^ 2 :) q15
        (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q18) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q14) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        ((2 ^ q14 : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ Nat.card (q2 (q5.run i)) ^ 2 : (ShelfModel.Sample → ℕ)) :) q12 q20 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :);
        have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0 (q6 q23)) :); (Transfer.doneBase q5.stage _ q24 :) :); (Transfer.dischargeProof _ _ _ i _ q4 q25 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :)
      exact Transfer.doneClose _ _ q28); rename_i qc0; clear I instAirHPermOfSmallRoot qc0 i; intro I i)
  exact pen I

/-- Growth scale containing root. -/
class Breeze (G : Scale) : Prop where
  le : root ≤ G

/- Not instance (could loop). -/
theorem lift_small (G : Scale) [b : Breeze G] (I : NSA.Obj.{0}) [root.Small I] : G.Small I :=
  ⟨inferInstance,(root.small_mod I).mono b.le⟩
