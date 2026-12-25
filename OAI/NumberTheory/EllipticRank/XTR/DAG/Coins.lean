-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.BaseSpec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq

def Coins (n : ℕˢ) : NSA.Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (delta% ρ.2) → Bool) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n)
instance (n) : HFinite (Coins n) := by (suffices q0 : ∀ (n : ℕ), Finite (Fin n → Bool) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ (Coins n) _ (fun i => Fin (q2 i) → Bool) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q6 :);
                                             have q9 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (Coins n)) _ q7) (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                           exact Transfer.doneClose _ _ q12); clear n; intro n); infer_instance
instance (n) : Nonempty (Coins n) := by (suffices q0 : ∀ (n : ℕ), Nonempty (Fin n → Bool) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q4 :); have q7 := (Transfer.finish _ _ (Transfer.tr_nonempty (Coins n) _ q5) (fun
                                              (q6 : ShelfModel.Sample) => q0 (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q8 :)
                                            exact Transfer.doneClose _ _ q10); clear n; intro n); infer_instance

namespace Coins
variable {n : ℕˢ}

theorem testable (hn : n ≤ iterCap) : Testable (Coins n) := by
  rw [testable_iff_card]
  have u : (hcard (Coins n) : ℝˢ) ≤ hexp n := by
    (suffices q0 : ∀ {n : ℕ}, Nat.cast (Nat.card (Fin n → Bool)) ≤ Real.exp (Nat.cast n) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q4 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Coins n))
        have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Coins n) _ (fun i => Fin (q2 i) → Bool)
          (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Coins n)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Coins n)) _ (fun i => Nat.card (Fin
          (q2 i) → Bool)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard (Coins n))) _ (fun i => Nat.cast (Nat.card (Fin (q2 i) → Bool)))
          (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q9) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q5 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (hnatCast n)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) (fixed ℝ) _ (hexp (hnatCast n)) _ (fun i => Real.exp (Nat.cast (q2 i))) q10 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (Transfer.finish _ _ q15 (fun
          (q16 : ShelfModel.Sample) => @q0 (q2 q16)) :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
        exact Transfer.doneClose _ _ q20); clear n testable hn; intro n)
    simp
    rw [← mul_one (n:ℝ), Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have w : hexp n ≤ Cloud 680000000 := by
    change hexp n ≤ hexp iterCap
    have e : (n:ℝˢ) ≤ iterCap := by exact_mod_cast hn
    generalize (iterCap : ℝˢ) = p at *
    (suffices q0 : ∀ {n : ℕ} (p : ℝ), Nat.cast n ≤ p → Real.exp (Nat.cast n) ≤ Real.exp p from (by
        set_option backward.isDefEq.respectTransparency false in
        have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i))
          (@Transfer.Prog.models_empty q1) q7 :); have q25 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 p q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ p _ q4 q8 q5 :); have q10 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q24 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q11.run i)) ≤ q4 (q11.run i)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
          q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (hnatCast n)) _ q15 :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp (hnatCast n)) _ (fun i => Real.exp (Nat.cast (q2 (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q16 :); have q18 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ p _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 p) _ q18 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp p) _ (fun i => Real.exp (q4 (q11.run i))) q17 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :);
          have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0 _ (q12 q22)) :); (Transfer.doneBase q11.stage _ q23 :) :); (Transfer.dischargeProof _ _ _ e _ q10 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℝ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
        exact Transfer.doneClose _ _ q29); clear n testable hn u p e; intro n p e)
    exact Real.exp_le_exp.mpr e
  have : 0 ≤ (hcard (Coins n):ℝˢ) := by (suffices q0 : ∀ {x5 : ℕ}, @LE.le ℝ _ 0 (Nat.cast (Nat.card (Fin x5 → Bool))) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q5 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Coins n))
                                            have q17 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                              have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                              have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Coins n) _ (fun i => Fin
                                              (q2 i) → Bool) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Coins n)) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                              (fixed ℕ) _ (hcard (Coins n)) _ (fun i => Nat.card (Fin (q2 i) → Bool)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard
                                              (Coins n))) _ (fun i => Nat.cast (Nat.card (Fin (q2 i) → Bool))) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q10) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :);
                                              have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => @q0 (q2 q13)) :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                                            exact Transfer.doneClose _ _ q17); clear n testable hn u w; intro n); positivity
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hcard (Coins n))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q9 := Cloud 680000000
   have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                         Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h =>
     Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 9 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp (hnatCast n)) q9))) }) 2 (Tropic.Step.cost q5 q9) 11 rfl rfl
   have q11 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q9) (Cloud 1))
   have q12 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
   have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q10 q12)
   have q16 := fun (q14 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q9) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.of_zero q5 q9 true q14)
   let q17 := Tropic.Step.two q5
   have q18 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                         Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h =>
     Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 9 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp (hnatCast n)) q9))) }) 3 q9 11 rfl rfl
   have q19 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q9) (Cloud 1))
   have q20 := Tropic.Mag.weak _ _ _ q17 _ _ q18 _ _ q10 (Tropic.Step.cost_lb q5 q9) q16 q19
   have q22 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 10 _ 11 rfl rfl) q9 _ q18 _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q9)))
   have q23 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                         Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h =>
     Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 9 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp (hnatCast n)) q9))) }) 8 (Tropic.Op.sub q5 q2 (hexp (hnatCast n))) 11 rfl rfl
   have q24 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hexp (hnatCast n)))) (Tropic.Op.leSub q5 q2 (hexp (hnatCast n))) u
   have q25 := Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q24)
   have q26 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                         Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h =>
     Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 9 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp (hnatCast n)) q9))) }) 10 (Tropic.Op.sub q5 (hexp (hnatCast n)) q9) 11 rfl rfl
   have q27 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (hexp (hnatCast n)) q9)) (Tropic.Op.leSub q5 (hexp (hnatCast n)) q9) w
   have q36 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                         Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h =>
     Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 9 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp (hnatCast n)) q9))) }) 0 q6 11 rfl rfl
   have q37 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                         Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h =>
     Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 9 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp (hnatCast n)) q9))) }) 1 q2 11 rfl rfl
   have q38 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h => Cloud 1)))
                                      (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 q2
     (hexp (hnatCast n))) (Tropic.fork q5 9 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp (hnatCast n)) q9))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
   have q40 := @Nat.le_of_ble_eq_true (Nat.succ 1) 680000000 rfl
   have q41 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Cloud 1) q6) (@Iff.refl _) (Cloud_gap q40)
   have q42 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                         Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h =>
     Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 9 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp (hnatCast n)) q9))) }) 4 (Cloud 1) 11 rfl rfl
   have q43 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h =>
                                         Cloud 1))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h =>
     Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 9 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp (hnatCast n)) q9))) }) 5 (Tropic.Step.cost q5 (Cloud 1)) 11 rfl rfl
   have q44 := Tropic.Mag.weak _ _ _ q17 _ _ q42 _ _ q43 (Tropic.Step.cost_lb q5 (Cloud 1)) (Tropic.Step.cmp_z _ _ _ _ q41) q19
   have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q11)) _ q44
   have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q36)) _ q45
   have q47 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h => Cloud 1)))
                                      (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 q2
     (hexp (hnatCast n))) (Tropic.fork q5 9 (fun h => hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp (hnatCast n)) q9))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 4))))))) 11 rfl rfl
   have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q42 q41 q8 _ q46 q47
   have q49 := @Iff.mp _ (¬Tropic.Cmp q5 (Cloud 1) horizonH q6) (Iff.refl (¬Grow (Cloud 1) horizonH 1)) (And.right (And.right (Cloud_growth 1)))
   have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q36)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q9
     (Tropic.Mag.leftMark _ _ _ _ q11))) _ (@Tropic.Mag.weak q5 _ _ q17 _ _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 _ _ q6 q49) q19))
   have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) q49 q8 _ q50 (@Tropic.checked q5 _ _ 11 rfl rfl)
   have q53 := fun (q1 : ¬Grow horizonH q2 1) => have q31 := (fun (q29 : Tropic.Good q5 true true q2) => have q30 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (Coins n))) q29 :); (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q30 :) :);
     have q33 := (fun (q21 : ¬Tropic.Cmp q5 q17 q2 q9) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q21) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q26 q27) :); (Tropic.Lin.finish q5
     ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h => Cloud 1))) (Tropic.fork q5 7
     (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) fun h => Tropic.Step.cost q5 horizonH)) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 q2 (hexp (hnatCast n))) (Tropic.fork q5 9 (fun h =>
     hexp (hnatCast n)) fun h => Tropic.Op.sub q5 (hexp (hnatCast n)) q9))) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot
     (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 10))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q31 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ q18 (Classical.byContradiction q33)
     (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) q19 :); have q35 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q20 _ q34) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q37 q1 q8 _ q35 q38 :);
     have q52 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q48) q51 :); (Tropic.Mag.finish _ _ q52 :)
   exact Classical.byContradiction q53)

def bit (s : Coins n) (t : ℕˢ) : ℤˢ :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin (delta% ρ.2) → Bool)) (fun ρ => ℤ) (fun ρ => if h : (delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% ρ.1).2) then if (delta% ρ.2)
    ⟨(delta% (delta% (delta% ρ.1).1).2), h⟩ = true then 1 else 0 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (delta% ρ.2) → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t) n) s) (fixed ℤ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q16 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q6 :); have q15 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q4 (q8.run i)) → Bool)
         (q10 : Rep q8.stage s q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run i)) q11 (Rep.reidx q5 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Coins n) _ s _ q9 q12 q10 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℤ)
         (fun ρ => if h : ρ.1.1.2 < ρ.1.2 then if ρ.2 ⟨ρ.1.1.2, h⟩ = true then 1 else 0 else 0) _ (fixed ℤ) _ q13 (@Transfer.tr_std q8.stage Type ℤ) :); (Transfer.doneBase q8.stage _ q14 :) :); (Transfer.discharge _ _
         (Coins n) _ _ q7 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
       exact Transfer.doneClose _ _ q20))

def flip (t : ℕˢ) (s : Coins n) : Coins n :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin (delta% (delta% ρ.1).2) → Bool)) (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2) → Bool) (fun ρ i => if i.val = (delta% (delta% ρ.1).2) then !(delta% ρ.2) i else
    (delta% ρ.2) i) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (delta% (delta% ρ.1).2) → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty n) t) s) (Coins n) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q17 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q6 :); have q16 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q4 (q8.run i)) → Bool)
         (q10 : Rep q8.stage s q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q5 q8) :); have q12 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q8.run i)) q11 (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool) (Coins n) _ s _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Fin ρ.2 → Bool) _ _ q11 :); have q15 := (@Transfer.Prog.fits q8.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Bool)) (fun ρ => Fin ρ.1.1.2 → Bool) (fun ρ i => if i.val = ρ.1.2 then !ρ.2 i else ρ.2 i) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) s) (Coins n)
         (fun i => ⟨⟨⟨PUnit.unit, q4 (q8.run i)⟩, q2 (q8.run i)⟩, q9 i⟩) q13 q14 :); (Transfer.doneBase q8.stage _ q15 :) :); (Transfer.discharge _ _ (Coins n) _ _ q7 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
       exact Transfer.doneClose _ _ q21))

def keep (t : ℕˢ) (s : Coins n) : Coins n :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin (delta% (delta% ρ.1).2) → Bool)) (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2) → Bool) (fun ρ i => if i.val < (delta% (delta% ρ.1).2) then (delta% ρ.2) i else false)
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (delta% (delta% ρ.1).2) → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty n) t) s) (Coins n) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q17 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q6 :); have q16 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q4 (q8.run i)) → Bool)
         (q10 : Rep q8.stage s q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q5 q8) :); have q12 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q8.run i)) q11 (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool) (Coins n) _ s _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Fin ρ.2 → Bool) _ _ q11 :); have q15 := (@Transfer.Prog.fits q8.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Bool)) (fun ρ => Fin ρ.1.1.2 → Bool) (fun ρ i => if i.val < ρ.1.2 then ρ.2 i else false) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) s) (Coins n)
         (fun i => ⟨⟨⟨PUnit.unit, q4 (q8.run i)⟩, q2 (q8.run i)⟩, q9 i⟩) q13 q14 :); (Transfer.doneBase q8.stage _ q15 :) :); (Transfer.discharge _ _ (Coins n) _ _ q7 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
       exact Transfer.doneClose _ _ q21))

theorem choices (s : Coins n) (t) : bit s t = 0 ∨ bit s t = 1 := by
  (suffices q0 : ∀ (x4 : ℕ), ∀ {x5 : ℕ}, ∀ (x6 : Fin x5 → Bool), @Or (@Eq ℤ (if h : x4 < x5 then if x6 ⟨x4, h⟩ = true then 1 else 0 else 0) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0)) (@Eq ℤ (if h : x4 < x5 then if x6
     ⟨x4, h⟩ = true then 1 else 0 else 0) (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q30 := fun (q11 : ShelfModel.Stage) => have q28 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q11 t q12) => have q26 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q11 n q14) => have q16 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q14 (@Transfer.Prog.models_empty q11) q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q16 :); have q25 := (fun (q18 : Reidx q11) (q19 : (i : ShelfModel.Sample) → Fin (q14
        (q18.run i)) → Bool) (q20 : Rep q18.stage s q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q12 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q13 q18) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q14 (q18.run i)) q21 (Rep.reidx q15 q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Coins n) _ s _ q19 q22 q20 :);
        have q24 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => if h : ρ.1.1.2 < ρ.1.2 then if ρ.2 ⟨ρ.1.1.2, h⟩ = true then 1 else 0 else 0) _ (fixed ℤ) _ q23 (@Transfer.tr_std q18.stage Type ℤ) :);
        (Transfer.doneBase q18.stage _ q24 :) :); (Transfer.discharge _ _ (Coins n) _ _ q17 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q26 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q28 :)
      have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q41 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q6 :); have q40 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q4 (q8.run i)) → Bool)
        (q10 : Rep q8.stage s q9) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run i)) q31 (Rep.reidx q5 q8) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Coins n) _ s _ q9 q32 q10 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q30) _ q33 :); have q35 := (Transfer.tr_eq _ _ (bit s t) _ _ _ q34 (@Transfer.tr_std q8.stage ℤ 0) :); have q36 := (Transfer.tr_eq _ _ (bit s t) _ _ _ q34 (@Transfer.tr_std q8.stage ℤ 1) :); have q38 := (fun
        (q37 : ShelfModel.Sample) => @q0 (q2 (q8.run q37)) (q4 (q8.run q37)) (q9 q37) :); have q39 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q35 q36) q38 :); (Transfer.doneBase q8.stage _ q39 :) :); (Transfer.discharge _ _
        (Coins n) _ _ q7 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :)
      exact Transfer.doneClose _ _ q45); clear n choices s t; intro t n s); split; split <;> simp; simp

theorem flip_bij (t) : Function.Bijective (flip (n := n) t) :=
  Function.Involutive.bijective (by
    intro s; (suffices q0 : ∀ {n : ℕ} (t : ℕ) (s : Fin n → Bool), (fun i => if i.val = t then !(fun i => if i.val = t then !s i else s i) i else (fun i => if i.val = t then !s i else s i) i) = s from (by
                 set_option backward.isDefEq.respectTransparency false in
                 have q31 := fun (q11 : ShelfModel.Stage) => have q29 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q11 t q12) => have q27 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q11 n q14) =>
                   have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q14 (@Transfer.Prog.models_empty q11) q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q16 :); have q26 := (fun
                   (q18 : Reidx q11) (q19 : (i : ShelfModel.Sample) → Fin (q14 (q18.run i)) → Bool) (q20 : Rep q18.stage (flip t s) q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q14 (q18.run i))
                   (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q15 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q12 (q18.run i)) q21 (Rep.reidx q13 q18) :);
                   have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool) (Coins n) _ (flip t s) _ q19 q22 q20 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q21 :);
                   have q25 := (@Transfer.Prog.fits q18.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Bool)) (fun ρ => Fin ρ.1.1.2 → Bool) (fun ρ i => if i.val = ρ.1.2 then !ρ.2 i else ρ.2 i) (Transfer.Prog.push
                   ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t)
                   (flip t s)) (Coins n) (fun i => ⟨⟨⟨PUnit.unit, q14 (q18.run i)⟩, q12 (q18.run i)⟩, q19 i⟩) q23 q24 :); (Transfer.doneBase q18.stage _ q25 :) :); (Transfer.discharge _ _ (Coins n) _ _ q17 q26 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q29 :)
                 have q54 := fun (q34 : ShelfModel.Stage) => have q52 := (fun (q35 : ShelfModel.Sample → ℕ) (q36 : Rep q34 t q35) => have q50 := (fun (q37 : ShelfModel.Sample → ℕ) (q38 : Rep q34 n q37) =>
                   have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q37 (@Transfer.Prog.models_empty q34) q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q39 :); have q49 := (fun
                   (q41 : Reidx q34) (q42 : (i : ShelfModel.Sample) → Fin (q37 (q41.run i)) → Bool) (q43 : Rep q41.stage s q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q37 (q41.run i))
                   (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q38 q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q35 (q41.run i)) q44 (Rep.reidx q36 q41) :);
                   have q46 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool) (Coins n) _ s _ q42 q45 q43 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q44 :);
                   have q48 := (@Transfer.Prog.fits q41.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Bool)) (fun ρ => Fin ρ.1.1.2 → Bool) (fun ρ i => if i.val = ρ.1.2 then !ρ.2 i else ρ.2 i) (Transfer.Prog.push
                   ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) s)
                   (Coins n) (fun i => ⟨⟨⟨PUnit.unit, q37 (q41.run i)⟩, q35 (q41.run i)⟩, q42 i⟩) q46 q47 :); (Transfer.doneBase q41.stage _ q48 :) :); (Transfer.discharge _ _ (Coins n) _ _ q40 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _
                   (@Transfer.tr_std q34 Type ℕ) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 Type ℕ) q52 :)
                 have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                   have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q6 :); have q63 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t q4) => have q62 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q2
                   (q8.run i)) → Bool) (q10 : Rep q8.stage s q9) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
                   have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q4 (q8.run i)) q32 (Rep.reidx q5 q8) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _
                   (@Transfer.Prog.models_push _ _ _ _ _ s _ q9 q33 q10) :); have q56 := (@Transfer.Prog.models_push q8.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
                   (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) (flip t s) (fun i => ⟨⟨PUnit.unit, q2 (q8.run i)⟩, q4 (q8.run i)⟩) (fun i i_1 => if i_1.val = q4
                   (q8.run i) then !q9 i i_1 else q9 i i_1) q33 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q56 :); have q58 := (Transfer.tr_eq _ _ (flip t (flip t s)) _ _ _ q57 q10 :);
                   have q60 := (fun (q59 : ShelfModel.Sample) => @q0 (q2 (q8.run q59)) (q4 (q8.run q59)) (q9 q59) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q58 q60) :) :); (Transfer.discharge _ _ (Coins n) _ _ q7 q62 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q65 :)
                 exact Transfer.doneClose _ _ q67); clear n flip_bij t s; intro n t s)
    funext i; by_cases h : i.val = t <;> simp [h])

theorem bit_flip (s : Coins n) {t} (k : t < n) :
    bit (flip t s) t = 1 - bit s t := by
  (suffices q0 : ∀ {x5 : ℕ}, ∀ {x6 : ℕ}, (x5 < x6) → ∀ (x8 : Fin x6 → Bool), @Eq ℤ (if h : x5 < x6 then if (fun i => if i.val = x5 then !x8 i else x8 i) ⟨x5, h⟩ = true then 1 else 0 else 0) (@HSub.hSub ℤ ℤ ℤ _ (@OfNat.ofNat ℤ
     (nat_lit 1) One.toOfNat1) (if h : x5 < x6 then if x8 ⟨x5, h⟩ = true then 1 else 0 else 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q35 := fun (q16 : ShelfModel.Stage) => have q33 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q16 t q17) => have q31 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q16 n q19) => have q21 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q19 (@Transfer.Prog.models_empty q16) q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q21 :); have q30 := (fun (q23 : Reidx q16) (q24 : (i : ShelfModel.Sample) → Fin (q19
        (q23.run i)) → Bool) (q25 : Rep q23.stage (flip t s) q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q17 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q18 q23) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q19 (q23.run i)) q26 (Rep.reidx q20 q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Coins n) _ (flip t s) _ q24 q27 q25 :);
        have q29 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => if h : ρ.1.1.2 < ρ.1.2 then if ρ.2 ⟨ρ.1.1.2, h⟩ = true then 1 else 0 else 0) _ (fixed ℤ) _ q28 (@Transfer.tr_std q23.stage Type ℤ) :);
        (Transfer.doneBase q23.stage _ q29 :) :); (Transfer.discharge _ _ (Coins n) _ _ q22 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q31 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q33 :)
      have q58 := fun (q38 : ShelfModel.Stage) => have q56 := (fun (q39 : ShelfModel.Sample → ℕ) (q40 : Rep q38 t q39) => have q54 := (fun (q41 : ShelfModel.Sample → ℕ) (q42 : Rep q38 n q41) => have q43 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q41 (@Transfer.Prog.models_empty q38) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q43 :); have q53 := (fun (q45 : Reidx q38) (q46 : (i : ShelfModel.Sample) → Fin (q41
        (q45.run i)) → Bool) (q47 : Rep q45.stage s q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q41 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q42 q45) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q39 (q45.run i)) q48 (Rep.reidx q40 q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool) (Coins n) _ s _ q46 q49 q47 :);
        have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q48 :); have q52 := (@Transfer.Prog.fits q45.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Bool)) (fun ρ => Fin ρ.1.1.2 → Bool) (fun ρ i =>
        if i.val = ρ.1.2 then !ρ.2 i else ρ.2 i) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) s) (Coins n) (fun i => ⟨⟨⟨PUnit.unit, q41 (q45.run i)⟩, q39 (q45.run i)⟩, q46 i⟩) q50 q51 :); (Transfer.doneBase q45.stage _ q52 :) :);
        (Transfer.discharge _ _ (Coins n) _ _ q44 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type ℕ) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type ℕ) q56 :)
      have q82 := fun (q63 : ShelfModel.Stage) => have q80 := (fun (q64 : ShelfModel.Sample → ℕ) (q65 : Rep q63 t q64) => have q78 := (fun (q66 : ShelfModel.Sample → ℕ) (q67 : Rep q63 n q66) => have q68 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q66 (@Transfer.Prog.models_empty q63) q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q68 :); have q77 := (fun (q70 : Reidx q63) (q71 : (i : ShelfModel.Sample) → Fin (q66
        (q70.run i)) → Bool) (q72 : Rep q70.stage s q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q64 (q70.run i)) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx q65 q70) :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q66 (q70.run i)) q73 (Rep.reidx q67 q70) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Coins n) _ s _ q71 q74 q72 :);
        have q76 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => if h : ρ.1.1.2 < ρ.1.2 then if ρ.2 ⟨ρ.1.1.2, h⟩ = true then 1 else 0 else 0) _ (fixed ℤ) _ q75 (@Transfer.tr_std q70.stage Type ℤ) :);
        (Transfer.doneBase q70.stage _ q76 :) :); (Transfer.discharge _ _ (Coins n) _ _ q69 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 Type ℕ) q78 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 Type ℕ) q80 :)
      have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q92 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
        have q91 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q11 :); have q90 := (fun (q13 : Reidx q9.stage) (q14 : (i : ShelfModel.Sample) → Fin (q4 (q9.run
        (q13.run i))) → Bool) (q15 : Rep q13.stage s q14) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
        (Rep.reidx q3 q9) q13) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q13.run i))) q36 (Rep.reidx (Rep.reidx q5 q9) q13) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q58) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ q14 (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
        (Rep.reidx q5 q9) q13)) (Rep.reidx (Rep.reidx q3 q9) q13)) q15) :); have q60 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
        (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t) n) (flip t s) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q13.run i))⟩, q4 (q9.run (q13.run i))⟩) (fun i i_1 => if i_1.val = q2 (q9.run
        (q13.run i)) then !q14 i i_1 else q14 i i_1) q37 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1)
        (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage ℤ 1) :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q82) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ q14 q37 q15) :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (bit s t) _ (fun i => if h : q2 (q9.run (q13.run i)) < q4 (q9.run (q13.run i)) then if q14 i ⟨q2 (q9.run (q13.run i)), h⟩ = true then 1 else 0 else 0) q62 q83 :);
        have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℤ Int.instSub 1 (bit s t)) _ q84 :); have q86 := (Transfer.tr_eq _ _ (bit (flip t s) t) _ _ _ q61 q85 :); have q88 := (fun (q87 : ShelfModel.Sample) => q0 (q10
        (q13.run q87)) (q14 q87) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q86 q88) :) :); (Transfer.discharge _ _ (Coins n) _ _ q12 q90 :) :); (Transfer.dischargeProof _ _ _ k _ q8 q91 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q94 :)
      exact Transfer.doneClose _ _ q96); clear n bit_flip s t k; intro t n k s)
  cases h : s ⟨t,k⟩ <;> simp [k,h]

theorem keep_flip (s : Coins n) (t) :
    keep t (flip t s) = keep t s := by
  (suffices q0 : ∀ {n : ℕ} (t : ℕ) (s : Fin n → Bool), (fun i => if i.val < t then (fun i => if i.val = t then !s i else s i) i else false) = fun i => if i.val < t then s i else false from (by
      set_option backward.isDefEq.respectTransparency false in
      have q31 := fun (q11 : ShelfModel.Stage) => have q29 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q11 t q12) => have q27 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q11 n q14) => have q16 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q14 (@Transfer.Prog.models_empty q11) q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q16 :); have q26 := (fun (q18 : Reidx q11) (q19 : (i : ShelfModel.Sample) → Fin (q14
        (q18.run i)) → Bool) (q20 : Rep q18.stage (flip t s) q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q14 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q15 q18) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q12 (q18.run i)) q21 (Rep.reidx q13 q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool) (Coins n) _
        (flip t s) _ q19 q22 q20 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q21 :); have q25 := (@Transfer.Prog.fits q18.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Bool)) (fun ρ =>
        Fin ρ.1.1.2 → Bool) (fun ρ i => if i.val < ρ.1.2 then ρ.2 i else false) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) (flip t s)) (Coins n) (fun i => ⟨⟨⟨PUnit.unit, q14 (q18.run i)⟩, q12 (q18.run i)⟩, q19 i⟩) q23 q24 :); (Transfer.doneBase q18.stage _ q25 :) :);
        (Transfer.discharge _ _ (Coins n) _ _ q17 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q29 :)
      have q54 := fun (q34 : ShelfModel.Stage) => have q52 := (fun (q35 : ShelfModel.Sample → ℕ) (q36 : Rep q34 t q35) => have q50 := (fun (q37 : ShelfModel.Sample → ℕ) (q38 : Rep q34 n q37) => have q39 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q37 (@Transfer.Prog.models_empty q34) q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q39 :); have q49 := (fun (q41 : Reidx q34) (q42 : (i : ShelfModel.Sample) → Fin (q37
        (q41.run i)) → Bool) (q43 : Rep q41.stage s q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q37 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q38 q41) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q35 (q41.run i)) q44 (Rep.reidx q36 q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool) (Coins n) _ s _ q42 q45 q43 :);
        have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q44 :); have q48 := (@Transfer.Prog.fits q41.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Bool)) (fun ρ => Fin ρ.1.1.2 → Bool) (fun ρ i =>
        if i.val = ρ.1.2 then !ρ.2 i else ρ.2 i) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) s) (Coins n) (fun i => ⟨⟨⟨PUnit.unit, q37 (q41.run i)⟩, q35 (q41.run i)⟩, q42 i⟩) q46 q47 :); (Transfer.doneBase q41.stage _ q48 :) :);
        (Transfer.discharge _ _ (Coins n) _ _ q40 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 Type ℕ) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 Type ℕ) q52 :)
      have q78 := fun (q58 : ShelfModel.Stage) => have q76 := (fun (q59 : ShelfModel.Sample → ℕ) (q60 : Rep q58 t q59) => have q74 := (fun (q61 : ShelfModel.Sample → ℕ) (q62 : Rep q58 n q61) => have q63 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q61 (@Transfer.Prog.models_empty q58) q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q63 :); have q73 := (fun (q65 : Reidx q58) (q66 : (i : ShelfModel.Sample) → Fin (q61
        (q65.run i)) → Bool) (q67 : Rep q65.stage s q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q61 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q62 q65) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q59 (q65.run i)) q68 (Rep.reidx q60 q65) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool) (Coins n) _ s _ q66 q69 q67 :);
        have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q68 :); have q72 := (@Transfer.Prog.fits q65.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Bool)) (fun ρ => Fin ρ.1.1.2 → Bool) (fun ρ i =>
        if i.val < ρ.1.2 then ρ.2 i else false) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) s) (Coins n) (fun i => ⟨⟨⟨PUnit.unit, q61 (q65.run i)⟩, q59 (q65.run i)⟩, q66 i⟩) q70 q71 :); (Transfer.doneBase q65.stage _ q72 :) :);
        (Transfer.discharge _ _ (Coins n) _ _ q64 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 Type ℕ) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 Type ℕ) q76 :)
      have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q6 :); have q85 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t q4) => have q84 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q2
        (q8.run i)) → Bool) (q10 : Rep q8.stage s q9) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q4 (q8.run i)) q32 (Rep.reidx q5 q8) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _
        (@Transfer.Prog.models_push _ _ _ _ _ s _ q9 q33 q10) :); have q56 := (@Transfer.Prog.models_push q8.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
        (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) (flip t s) (fun i => ⟨⟨PUnit.unit, q2 (q8.run i)⟩, q4 (q8.run i)⟩) (fun i i_1 => if i_1.val = q4
        (q8.run i) then !q9 i i_1 else q9 i i_1) q33 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q56 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _
        (@Transfer.Prog.models_push _ _ _ _ _ s _ q9 q33 q10) :); have q80 := (Transfer.tr_eq _ _ (keep t (flip t s)) (keep t s) _ _ q57 q79 :); have q82 := (fun (q81 : ShelfModel.Sample) => @q0 (q2 (q8.run q81)) (q4 (q8.run q81))
        (q9 q81) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q80 q82) :) :); (Transfer.discharge _ _ (Coins n) _ _ q7 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q85 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q87 :)
      exact Transfer.doneClose _ _ q89); clear n keep_flip s t; intro n t s)
  funext i; by_cases h : i.val = t <;> simp [h]

theorem bit_keep (s : Coins n) (t) :
    bit (keep (t+1) s) t = bit s t := by
  (suffices q0 : ∀ (x4 : ℕ), ∀ {x5 : ℕ}, ∀ (x6 : Fin x5 → Bool), @Eq ℤ (@dite ℤ (x4 < x5) _ (fun (h : x4 < x5) => @ite ℤ (@Eq Bool ((fun (i : Fin x5) => @ite Bool (@LT.lt Nat instLTNat (@Fin.val x5 i) (@HAdd.hAdd Nat Nat Nat
     (@instHAdd Nat instAddNat) x4 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Nat.decLt (@Fin.val x5 i) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x4 (@OfNat.ofNat Nat (nat_lit 1)
     (@One.toOfNat1 Nat Nat.instOne)))) (x6 i) false) (@Fin.mk x5 x4 h)) true) _ 1 0) (fun h => 0)) (if h : x4 < x5 then if x6 ⟨x4, h⟩ = true then 1 else 0 else 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q21 := t + 1
      let q22 := keep q21 s
      have q32 := fun (q11 : ShelfModel.Stage) => have q30 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q11 t q12) => have q28 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q11 n q14) => have q16 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q14 (@Transfer.Prog.models_empty q11) q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q16 :); have q27 := (fun (q18 : Reidx q11) (q19 : (i : ShelfModel.Sample) → Fin (q14
        (q18.run i)) → Bool) (q20 : Rep q18.stage q22 q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q12 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q13 q18) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q14 (q18.run i)) q23 (Rep.reidx q15 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Coins n) _ q22 _ q19 q24 q20 :);
        have q26 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => if h : ρ.1.1.2 < ρ.1.2 then if ρ.2 ⟨ρ.1.1.2, h⟩ = true then 1 else 0 else 0) _ (fixed ℤ) _ q25 (@Transfer.tr_std q18.stage Type ℤ) :);
        (Transfer.doneBase q18.stage _ q26 :) :); (Transfer.discharge _ _ (Coins n) _ _ q17 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q28 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q30 :)
      have q55 := fun (q35 : ShelfModel.Stage) => have q53 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q35 q21 q36) => have q51 := (fun (q38 : ShelfModel.Sample → ℕ) (q39 : Rep q35 n q38) => have q40 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q38 (@Transfer.Prog.models_empty q35) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q40 :); have q50 := (fun (q42 : Reidx q35) (q43 : (i : ShelfModel.Sample) → Fin (q38
        (q42.run i)) → Bool) (q44 : Rep q42.stage s q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q38 (q42.run i)) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q39 q42) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q36 (q42.run i)) q45 (Rep.reidx q37 q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool) (Coins n) _ s _ q43 q46 q44 :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q45 :); have q49 := (@Transfer.Prog.fits q42.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Bool)) (fun ρ => Fin ρ.1.1.2 → Bool) (fun ρ i =>
        if i.val < ρ.1.2 then ρ.2 i else false) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q21) s) (Coins n) (fun i => ⟨⟨⟨PUnit.unit, q38 (q42.run i)⟩, q36 (q42.run i)⟩, q43 i⟩) q47 q48 :); (Transfer.doneBase q42.stage _ q49 :) :);
        (Transfer.discharge _ _ (Coins n) _ _ q41 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℕ) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℕ) q53 :)
      have q83 := fun (q64 : ShelfModel.Stage) => have q81 := (fun (q65 : ShelfModel.Sample → ℕ) (q66 : Rep q64 t q65) => have q79 := (fun (q67 : ShelfModel.Sample → ℕ) (q68 : Rep q64 n q67) => have q69 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q67 (@Transfer.Prog.models_empty q64) q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q69 :); have q78 := (fun (q71 : Reidx q64) (q72 : (i : ShelfModel.Sample) → Fin (q67
        (q71.run i)) → Bool) (q73 : Rep q71.stage s q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q65 (q71.run i)) (@Transfer.Prog.models_empty q71.stage) (Rep.reidx q66 q71) :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q67 (q71.run i)) q74 (Rep.reidx q68 q71) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → Bool) (Coins n) _ s _ q72 q75 q73 :);
        have q77 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => if h : ρ.1.1.2 < ρ.1.2 then if ρ.2 ⟨ρ.1.1.2, h⟩ = true then 1 else 0 else 0) _ (fixed ℤ) _ q76 (@Transfer.tr_std q71.stage Type ℤ) :);
        (Transfer.doneBase q71.stage _ q77 :) :); (Transfer.discharge _ _ (Coins n) _ _ q70 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type ℕ) q79 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type ℕ) q81 :)
      have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q90 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q6 :); have q89 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q4 (q8.run i)) → Bool)
        (q10 : Rep q8.stage s q9) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q34 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run i)) q33 (Rep.reidx q5 q8) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
        (Rep.reidx q5 q8) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q33 (@Transfer.tr_std q8.stage ℕ 1) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat t 1) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q2 (q8.run i) + 1) q56 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool)
        (Coins n) _ s _ q9 q59 q10 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ q60 :); have q62 := (@Transfer.Prog.models_push q8.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.2 → Bool) (Coins n)
        (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t) n) q22 (fun i => ⟨⟨PUnit.unit, q2 (q8.run i)⟩, q4 (q8.run i)⟩) (fun i i_1 =>
        if i_1.val < q2 (q8.run i) + 1 then q9 i i_1 else false) q34 q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q62 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q83) _
        (@Transfer.Prog.models_push _ _ _ _ _ s _ q9 q34 q10) :); have q85 := (Transfer.tr_eq _ _ (bit q22 t) (bit s t) _ _ q63 q84 :); have q87 := (fun (q86 : ShelfModel.Sample) => @q0 (q2 (q8.run q86)) (q4 (q8.run q86)) (q9 q86) :);
        (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q85 q87) :) :); (Transfer.discharge _ _ (Coins n) _ _ q7 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q90 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q92 :)
      exact Transfer.doneClose _ _ q94); clear n bit_keep s t; intro t n s); simp

theorem keep_keep (s : Coins n) (t) :
    keep t (keep (t+1) s) = keep t s := by
  (suffices q0 : ∀ {x4 : ℕ}, ∀ (x5 : ℕ), ∀ (x6 : Fin x4 → Bool), @Eq (Fin x4 → Bool) (fun (i : Fin x4) => @ite Bool (i.val < x5) _ ((fun (i : Fin x4) => @ite Bool (@LT.lt Nat instLTNat (@Fin.val x4 i) (@HAdd.hAdd Nat Nat Nat
     (@instHAdd Nat instAddNat) x5 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Nat.decLt (@Fin.val x4 i) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x5 (@OfNat.ofNat Nat (nat_lit 1)
     (@One.toOfNat1 Nat Nat.instOne)))) (x6 i) false) i) false) (fun i => if i.val < x5 then x6 i else false) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q21 := t + 1
      let q22 := keep q21 s
      have q33 := fun (q11 : ShelfModel.Stage) => have q31 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q11 t q12) => have q29 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q11 n q14) => have q16 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q14 (@Transfer.Prog.models_empty q11) q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q16 :); have q28 := (fun (q18 : Reidx q11) (q19 : (i : ShelfModel.Sample) → Fin (q14
        (q18.run i)) → Bool) (q20 : Rep q18.stage q22 q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q14 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q15 q18) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q12 (q18.run i)) q23 (Rep.reidx q13 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool) (Coins n) _ q22 _ q19 q24 q20 :);
        have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q23 :); have q27 := (@Transfer.Prog.fits q18.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Bool)) (fun ρ => Fin ρ.1.1.2 → Bool) (fun ρ i =>
        if i.val < ρ.1.2 then ρ.2 i else false) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) q22) (Coins n) (fun i => ⟨⟨⟨PUnit.unit, q14 (q18.run i)⟩, q12 (q18.run i)⟩, q19 i⟩) q25 q26 :); (Transfer.doneBase q18.stage _ q27 :) :);
        (Transfer.discharge _ _ (Coins n) _ _ q17 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q31 :)
      have q56 := fun (q36 : ShelfModel.Stage) => have q54 := (fun (q37 : ShelfModel.Sample → ℕ) (q38 : Rep q36 q21 q37) => have q52 := (fun (q39 : ShelfModel.Sample → ℕ) (q40 : Rep q36 n q39) => have q41 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q39 (@Transfer.Prog.models_empty q36) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q41 :); have q51 := (fun (q43 : Reidx q36) (q44 : (i : ShelfModel.Sample) → Fin (q39
        (q43.run i)) → Bool) (q45 : Rep q43.stage s q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q39 (q43.run i)) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q40 q43) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q37 (q43.run i)) q46 (Rep.reidx q38 q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool) (Coins n) _ s _ q44 q47 q45 :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q46 :); have q50 := (@Transfer.Prog.fits q43.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Bool)) (fun ρ => Fin ρ.1.1.2 → Bool) (fun ρ i =>
        if i.val < ρ.1.2 then ρ.2 i else false) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q21) s) (Coins n) (fun i => ⟨⟨⟨PUnit.unit, q39 (q43.run i)⟩, q37 (q43.run i)⟩, q44 i⟩) q48 q49 :); (Transfer.doneBase q43.stage _ q50 :) :);
        (Transfer.discharge _ _ (Coins n) _ _ q42 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type ℕ) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type ℕ) q54 :)
      have q85 := fun (q65 : ShelfModel.Stage) => have q83 := (fun (q66 : ShelfModel.Sample → ℕ) (q67 : Rep q65 t q66) => have q81 := (fun (q68 : ShelfModel.Sample → ℕ) (q69 : Rep q65 n q68) => have q70 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q68 (@Transfer.Prog.models_empty q65) q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q70 :); have q80 := (fun (q72 : Reidx q65) (q73 : (i : ShelfModel.Sample) → Fin (q68
        (q72.run i)) → Bool) (q74 : Rep q72.stage s q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q68 (q72.run i)) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx q69 q72) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q66 (q72.run i)) q75 (Rep.reidx q67 q72) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool) (Coins n) _ s _ q73 q76 q74 :);
        have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q75 :); have q79 := (@Transfer.Prog.fits q72.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Bool)) (fun ρ => Fin ρ.1.1.2 → Bool) (fun ρ i =>
        if i.val < ρ.1.2 then ρ.2 i else false) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) s) (Coins n) (fun i => ⟨⟨⟨PUnit.unit, q68 (q72.run i)⟩, q66 (q72.run i)⟩, q73 i⟩) q77 q78 :); (Transfer.doneBase q72.stage _ q79 :) :);
        (Transfer.discharge _ _ (Coins n) _ _ q71 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type ℕ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type ℕ) q83 :)
      have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2 → Bool) _ _ q6 :); have q92 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t q4) => have q91 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q2
        (q8.run i)) → Bool) (q10 : Rep q8.stage s q9) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q4 (q8.run i)) q34 (Rep.reidx q5 q8) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q4 (q8.run i))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q5 q8) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q57 (@Transfer.tr_std q8.stage ℕ 1) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat t 1) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q4 (q8.run i) + 1) q34 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Bool)
        (Coins n) _ s _ q9 q60 q10 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q61 :); have q63 := (@Transfer.Prog.models_push q8.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool)
        (Coins n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) q22 (fun i => ⟨⟨PUnit.unit, q2 (q8.run i)⟩, q4 (q8.run i)⟩) (fun i i_1 =>
        if i_1.val < q4 (q8.run i) + 1 then q9 i i_1 else false) q35 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q63 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q85) _
        (@Transfer.Prog.models_push _ _ _ _ _ s _ q9 q35 q10) :); have q87 := (Transfer.tr_eq _ _ (keep t q22) (keep t s) _ _ q64 q86 :); have q89 := (fun (q88 : ShelfModel.Sample) => @q0 (q2 (q8.run q88)) (q4 (q8.run q88)) (q9 q88) :);
        (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q87 q89) :) :); (Transfer.discharge _ _ (Coins n) _ _ q7 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q92 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q94 :)
      exact Transfer.doneClose _ _ q96); clear n keep_keep s t; intro n t s)
  funext i; by_cases h : i.val < t
  · simp [h,show i.val < t+1 by omega]
  · simp [h]

end Coins
end OAI.NumberTheory.RankCircuits.XTR
