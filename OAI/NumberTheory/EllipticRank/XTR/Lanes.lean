-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Output

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable {I : NSA.Obj.{0}} [HFinite I]

theorem laneTest (small : accuracy.Mod (hcard I)) : Testable (Lane I lanes) := by
  have i : HFinite I := inferInstance
  have h : (hcard (Lane I lanes) : ℝˢ)
      = hexp (lanes * ((hcard I + (1:ℝˢ))*hlog 2)) := by
    (suffices q0 : ∀ {I : Type}, Finite I → ∀ (capture : ℕ), Nat.cast (Nat.card (Fin capture → (I → Bool) × Bool)) = Real.exp (Nat.cast capture * ((Nat.cast (Nat.card I) + OfNat.ofNat (nat_lit 1)) * Real.log (Nat.cast (nat_lit 2)))) from
       (by
        set_option backward.isDefEq.respectTransparency false in
        let q9 := Lane I lanes
        let q25 := fixed ℝ
        let q26 : (Hy ℝ) := hnatCast (hcard I) + 1
        have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q28 := q26 * hlog 2
        let q29 := hnatCast lanes * q28
        have q30 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast lanes) q28
        have q33 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (hcard I)) 1
        have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q53 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q13
          (@Transfer.tr_std q5.stage Type Bool) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet I) _ (fun i => q2
          (q5.run i) → Bool) (@Transfer.Prog.models_empty q5.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q16 (@Transfer.tr_std q5.stage Type Bool) :);
          have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q13 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _
          (fun i => Nat.card (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q35 :); have q37 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q25 _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run i)))) (@Transfer.Prog.models_empty q5.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ 1 _ (fun i => 1) q37
          (@Transfer.tr_std q5.stage ℝ 1) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ q26 _ (fun i => Nat.cast (Nat.card (q2 (q5.run i))) + 1) (@Transfer.Prog.models_empty q5.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q38) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℝ (Nat.cast 2)) :);
          have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q39 q41 :);
          have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q26 (hlog 2)) _ q42 :); have q51 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q5.stage (SlackN 690000000) q7) =>
          have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ q7 (@Transfer.Prog.models_empty q5.stage) q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :);
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin lanes) _ (fun i => Fin (q7 i)) (@Transfer.Prog.models_empty q5.stage) q11 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (ProdObj (Packet I) Bit) _ (fun i => (q2 (q5.run i) → Bool) × Bool) q12 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => Fin (q7 i) → (q2 (q5.run i) → Bool) × Bool) (@Transfer.Prog.models_empty q5.stage) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q9) _ q21 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q9) _ (fun i => Nat.card (Fin (q7 i) → (q2 (q5.run i) → Bool) × Bool)) (@Transfer.Prog.models_empty q5.stage) q22 :);
          have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard q9)) _ q23 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast lanes) _ q10 :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ (hnatCast lanes) _ (fun i => Nat.cast (q7 i)) (@Transfer.Prog.models_empty q5.stage) q31 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ q28 _ (fun i =>
          (Nat.cast (Nat.card (q2 (q5.run i))) + 1) * Real.log (Nat.cast 2)) q32 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q25 _ q29 _ (fun i => Nat.cast (q7 i) * ((Nat.cast (Nat.card (q2 (q5.run i))) + 1) * Real.log
          (Nat.cast 2))) (@Transfer.Prog.models_empty q5.stage) (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q44) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q29) _ q45 :); have q47 := (Transfer.tr_eq _ _ (hnatCast
          (hcard q9)) (hexp q29) _ _ q24 q46 :); have q49 := (fun (q48 : ShelfModel.Sample) => q0 (q6 q48) (q7 q48) :); (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q47 q49) :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q5.stage Type ℕ) q51 :) :); (Transfer.dischargeProof _ _ _ i _ q4 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q54 :)
        exact Transfer.doneClose _ _ q56); rename_i qc0; clear I qc0 laneTest small i; intro I i capture)
    rw [Real.exp_nat_mul,add_mul,Real.exp_add,one_mul,
      Real.exp_nat_mul,Real.exp_log (by norm_num)]
    simp [Nat.card_fun]
  have b : (hcard (Lane I lanes):ℝˢ) ≤ Cloud 689000000 := by
    rw [h]; unfold Cloud
    have m : ∀ x y, x ≤ y → hexp x ≤ hexp y := by (suffices q0 : ∀ (x y : ℝ), x ≤ y → Real.exp x ≤ Real.exp y from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have q20 := fun (q1 : Obj.El (fixed ℝ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℝ) (q4 : Rep q2.stage q1 q3) => have q18 := (fun (q5 : Obj.El (fixed ℝ))
                                                        (q6 : Reidx q2.stage) (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q6.stage q5 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ (fun i => q3 (q6.run i))
                                                        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q4 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ q7 q9 q8 :);
                                                        have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q1) _ q9 :);
                                                        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp q1) _ (fun i => Real.exp (q3 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q12 :);
                                                        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ q7 (@Transfer.Prog.models_empty q6.stage) q8 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                                        (hexp._proof_1 q5) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp q5) _ (fun i => Real.exp (q7 i)) q13 q15 :);
                                                        have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); (Transfer.tr_arrow _ _ _ _ q11 q17 :) :);
                                                        (Transfer.tr_all _ _ (fun y => q1 ≤ y → hexp q1 ≤ hexp y) (fun i y => q3 i ≤ y → Real.exp (q3 i) ≤ Real.exp y) (@Transfer.tr_std q2.stage Type ℝ) q18 :)
                                                      have q21 := Transfer.tr_all _ _ (fun x => ∀ (y : Obj.El (fixed ℝ)), x ≤ y → hexp x ≤ hexp y) (fun i x => ∀ (y : ℝ), x ≤ y → Real.exp x ≤ Real.exp y)
                                                        (@Transfer.tr_std ShelfModel.Stage.first Type ℝ) q20
                                                      exact Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0))); simp
    exact m _ _ (by unfold lanes; (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Hy ℝ) := hnatCast (SlackN 690000000)
                                   let q3 : (Hy ℝ) := hnatCast (hcard I) + 1
                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q5 := hlog 2
                                   let q6 := q3 * q5
                                   let q7 := q2 * q6
                                   let q8 := Slack 689000000
                                   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q11 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                   let q12 := Q 503000000
                                   let q13 := Tropic.Step.zero q11
                                   have q15 := fun (q9 : Tropic.Good q11 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q11 true true q12) (Tropic.Op.ltNot q11 q13 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q11 q12 true q9)
                                   let q16 := Tropic.Step.one q11
                                   have q17 := Tropic.Step.cmp_link q11 (Scale.v accuracy) q12 q16 (@And.right _ _ (@QS_cmp _)) q15
                                   let q18 := Slack 690000000
                                   let q19 := Tropic.Mag.join q11 (Tropic.Mag.join q11 q18 q12) (Q 509999999)
                                   let q20 := Tropic.Step.cost q11 (Scale.v accuracy)
                                   let q21 := Tropic.Op.sub q11 q5 q16
                                   let q22 := Tropic.Op.inv q11 2
                                   let q23 : (Tropic.Basis q11) := { base := 27, env := Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q20) fun h => q16) (Tropic.fork q11 2 (fun h => Scale.v accuracy)
                                                                       (Tropic.fork q11 3 (fun h => q8) fun h => q3))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q5) (Tropic.fork q11 6 (fun h => q6) fun h => q2)) (Tropic.fork q11 8
                                                                       (fun h => q7) (Tropic.fork q11 9 (fun h => hnatCast (hcard I)) fun h => Tropic.Step.cost q11 q18)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11
                                     (fun h => q18) fun h => q21) (Tropic.fork q11 13 (fun h => Q 509999999) (Tropic.fork q11 14 (fun h => Tropic.Step.cost q11 (Q 509999999)) fun h => q22))) (Tropic.fork q11 18 (Tropic.fork q11 16 (fun h =>
                                     Tropic.Op.sub q11 q7 q8) (Tropic.fork q11 17 (fun h => 2) fun h => Tropic.Op.sub q11 2 (Scale.v accuracy))) (Tropic.fork q11 19 (fun h => Tropic.Op.sub q11 q2 q18) (Tropic.fork q11 20 (fun h => 1 / 2)
                                     fun h => Tropic.Op.sub q11 (1 / 2) q5)))) }
                                   have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl)
                                   have q25 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q24)
                                   have q28 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q11 q23 _ (@Tropic.Lin.radd q11 q23 _ _ (@Tropic.spot_intro q11 q23 16 _ 27 rfl rfl) q8 _ (Tropic.spot_intro q11 q23 3 q8 27 rfl rfl) q7 _
                                     (@Tropic.spot_intro q11 q23 8 q7 27 rfl rfl) (@Tropic.Op.subRow q11 q7 q8)))
                                   have q38 := @Nat.le_of_ble_eq_true (Nat.succ 689000000) 690000000 rfl
                                   have q39 := @Iff.mp _ (¬Tropic.Cmp q11 q18 q8 q16) (@Iff.refl _) (Slack_gap q38)
                                   let q40 := Tropic.Step.two q11
                                   have q45 := Tropic.spot_intro q11 q23 9 (hnatCast (hcard I)) 27 rfl rfl
                                   have q48 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q23 10 _ 27 rfl rfl) (Tropic.Mag.rootMark q11 q18)
                                   have q51 := fun (q49 : Tropic.Good q11 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q11 true true q18) (Tropic.Op.ltNot q11 q13 q18) (@And.left _ _ (@Slack_growth _))
                                     (Tropic.Step.of_zero q11 q18 true q49)
                                   have q52 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q11 q23 11 q18 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 10 _ 27 rfl rfl) (Tropic.Step.cost_lb q11 q18) q51 (Tropic.Mag.twoMark q11 q18)
                                   have q58 := Tropic.spot_intro q11 q23 19 (Tropic.Op.sub q11 q2 q18) 27 rfl rfl
                                   have q59 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q2 q18) (@SlackN_cast _))
                                   have q78 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q11 2)
                                   have q79 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q23 15 q22 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) _ _ q78
                                   have q80 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q23 12 q21 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 5 q5 27 rfl rfl)
                                     (Tropic.Op.subRow q11 q5 q16)
                                   have q81 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q79 _ q80)
                                   have q83 := Tropic.spot_intro q11 q23 2 (Scale.v accuracy) 27 rfl rfl
                                   have q85 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q23 17 2 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) _ _ (Tropic.Op.castRow q11 2)
                                   have q86 := Tropic.Lin.rzPlus _ _ _ q85 _ (@Tropic.Lin.rzPlus q11 q23 _ (@Tropic.Lin.rzTimes q11 q23 _ (@Tropic.Lin.rzNeg q11 q23 _ q79) 2) _ (@Tropic.Lin.radd q11 q23 _ _
                                     (@Tropic.spot_intro q11 q23 18 _ 27 rfl rfl) _ _ q83 _ _ (Tropic.spot_intro q11 q23 17 2 27 rfl rfl) (@Tropic.Op.subRow q11 _ _)))
                                   have q87 := Tropic.spot_intro q11 q23 18 (Tropic.Op.sub q11 2 (Scale.v accuracy)) 27 rfl rfl
                                   have q88 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 2 (Scale.v accuracy))) (Tropic.Op.leSub q11 2 (Scale.v accuracy)) (Scale.two_le (QS 503000000))
                                   have q92 := fun (q84 : ¬Tropic.Promo q11 true q22 (Scale.v accuracy)) => have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))
                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q83 q84) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q87 q88) :); have q90 := (Tropic.Lin.plus _ _ _ _ _
                                     (Tropic.Lin.ofZero _ _ true q22 _ q86) _ q89 :); (Tropic.Lin.finish q11 q23 true q22 true (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro q11 q23 15 q22 27 rfl rfl) (Tropic.Pack.plus
                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                         (Nat.pow 27 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 15)) 2)
                                                                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18))
                                                                                         (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                         (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) q90 3 (@Tropic.checked q11 q23 _ 27 rfl rfl)
                                                                                         (Tropic.Op.scalePos _ _ _ _ q78) :)
                                   have q93 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92)
                                   have q96 := fun (q94 : Tropic.Good q11 false false q22) => Tropic.Op.scalePos _ _ _ _ q78 (Tropic.Step.of_zero _ _ true q94)
                                   have q97 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q11 q19 _ _ (@Tropic.Mag.rootMark q11 q19))
                                   have q98 := Tropic.Mag.weak _ _ _ _ _ _ q83 _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q40 _ _ q93 q96) q97
                                   have q99 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q11 q19 _ _ (@Tropic.Mag.rootMark q11 q19))
                                   have q100 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q23 10 _ 27 rfl rfl) q99
                                   have q113 := Tropic.spot_intro q11 q23 13 (Q 509999999) 27 rfl rfl
                                   have q114 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q23 14 _ 27 rfl rfl) (@Tropic.Mag.rightMark q11 q19 _ _ (@Tropic.Mag.rootMark q11 q19))
                                   have q115 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509999999 rfl
                                   have q116 := @Iff.mp _ (¬Tropic.Cmp q11 q12 (Q 509999999) q16) (@Iff.refl _) (Q_gap q115)
                                   have q117 := Tropic.Mag.weak _ _ _ q40 _ _ q113 _ _ (@Tropic.spot_intro q11 q23 14 _ 27 rfl rfl) (Tropic.Step.cost_lb q11 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q116) (Tropic.Mag.twoMark q11 q19)
                                   have q118 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q24) _ (Tropic.Mag.plus _ _ _ _ q114 _ q117)
                                   have q119 := Tropic.checked q11 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 27 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 13))))))) 27 rfl rfl
                                   have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) _ _ q113 q116 q17 _ q118 q119
                                   have q121 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 509999999) q18 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                   have q122 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q24) _ (@Tropic.Mag.plus q11 q23 q19 _ q100 _ (@Tropic.Mag.weak q11 q23 q19 q40 q18 _ (Tropic.spot_intro q11 q23 11 q18 27 rfl rfl) _ _
                                     (@Tropic.spot_intro q11 q23 10 _ 27 rfl rfl) (Tropic.Step.cost_lb q11 q18) q51 (Tropic.Mag.twoMark q11 q19)))
                                   have q123 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 11 q18 27 rfl rfl) q121 q17 _ q122 (@Tropic.checked q11 q23 _ 27 rfl rfl)
                                   have q134 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q11 q16 2) (Tropic.Op.oneRow q11)
                                   have q135 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q23 20 (1 / 2) 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 15 q22 27 rfl rfl) _ _ q134
                                   have q136 := Tropic.Lin.rzPlus _ _ _ q79 _ (Tropic.Lin.rzTimes _ _ _ q135 2)
                                   have q137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q11 q23 _ (@Tropic.Lin.radd q11 q23 _ _ (@Tropic.spot_intro q11 q23 21 _ 27 rfl rfl) q5 _ (Tropic.spot_intro q11 q23 5 q5 27 rfl rfl) _ _
                                     (Tropic.spot_intro q11 q23 20 (1 / 2) 27 rfl rfl) (@Tropic.Op.subRow q11 _ q5)) 2) _ (@Tropic.Lin.rzTimes q11 q23 _ q80 2)
                                   have q138 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q136 _ q137)
                                   have q140 := Tropic.spot_intro q11 q23 21 (Tropic.Op.sub q11 (1 / 2) q5) 27 rfl rfl
                                   have q141 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 (1 / 2) q5)) (Tropic.Op.leSub q11 (1 / 2) q5) (@And.left _ _ hlog_two)
                                   have q142 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q140 q141) 2
                                   have q163 := Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q24)
                                   have q166 := fun (q164 : Tropic.Good q11 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q164)
                                   have q203 := Tropic.checked q11 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 15)) 2) (Tropic.Pack.swap
                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 27 15)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 5)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 27 5)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) 2)))
                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 2))) 27 rfl rfl
                                   have q211 := Tropic.checked q11 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))) (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))))))) 27 rfl rfl
                                   have q214 := fun (q1 : ¬q7 ≤ q8) => have q32 := (fun (q30 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q7 q8)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q7 q8) (@Tropic.Step.sign_cover q11 _ q30)) :);
                                     have q33 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q11 q23 16 _ 27 rfl rfl) (Classical.byContradiction q32) :); have q36 := (fun (q27 : ¬Tropic.Promo q11 true q8 q7) =>
                                     have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q23 8 q7 27 rfl rfl) q27 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q29
                                     (Tropic.Pack.spot (Nat.pow 27 16)) q33 :); (Tropic.Lin.finish q11 q23 true q8 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q11 q23 3 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.spot (Nat.pow 27 16)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q34) 0 (@Tropic.checked q11 q23 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q11 q13 q8)
                                     (@And.left _ _ (@Slack_growth _))) :) :); have q37 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36) :); have q42 := (fun (q26 : Tropic.Good q11 false false q6) =>
                                     Tropic.Step.cmp_link _ q40 _ _ q37 (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Step.prod_right q11 q2 q6 q7 rfl q26) :); have q43 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q23 4 q3 27 rfl rfl) _ _
                                     (Tropic.spot_intro q11 q23 5 q5 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 6 q6 27 rfl rfl) rfl q42 :); have q44 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.ofUnit _ _ q19 _ q43) :);
                                     have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q23 q18 _ (@Tropic.Mag.ofMul q11 q23 q2 _ (@Tropic.spot_intro q11 q23 7 q2 27 rfl rfl) q6 _ (Tropic.spot_intro q11 q23 6 q6 27 rfl rfl) q7 _
                                     (Tropic.spot_intro q11 q23 8 q7 27 rfl rfl) rfl (@Tropic.Step.cmp_link q11 q40 q8 q7 q37 (Tropic.Step.cmp_z _ _ _ _ q39)))) _ (Tropic.Mag.plus _ _ _ _ q48 _ q52) :); have q54 := (Tropic.Mag.plus _ _ _ _
                                     (@Tropic.Mag.plus q11 q23 q18 _ (@Tropic.Mag.ofUnit q11 q23 q18 _ (Tropic.Mag.negUnit _ _ _ q24)) _ (@Tropic.Mag.ofUnit q11 q23 q18 _ q43)) _ q53 :); have q55 := (Tropic.Mag.weak _ _ _ q40 _ _
                                     (Tropic.spot_intro q11 q23 3 q8 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 8 q7 27 rfl rfl) q37 (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q11 q18) :); have q65 := (fun
                                     (q62 : Tropic.Good q11 true true q2) => have q63 := (Tropic.Step.sign_zero q11 q2 (trop_hnatCast (SlackN 690000000)) q62 :); (Tropic.Step.cmp_link _ q40 _ _ q37 (Tropic.Step.cmp_z _ _ _ _ q39)
                                     (Tropic.Step.prod_left q11 q2 q6 q7 rfl q63) :) :); have q67 := (fun (q56 : ¬Tropic.Cmp q11 q40 q2 q18) => have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                     (Tropic.spot_intro q11 q23 11 q18 27 rfl rfl) q56 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19)))
                                     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q58 q59) :); have q61 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q23 _ q2 _ (@Tropic.Lin.radd q11 q23 _ _ (@Tropic.spot_intro q11 q23 19 _ 27 rfl rfl) q18 _
                                     (Tropic.spot_intro q11 q23 11 q18 27 rfl rfl) q2 _ (Tropic.spot_intro q11 q23 7 q2 27 rfl rfl) (@Tropic.Op.subRow q11 q2 q18))) _ q60 :); (Tropic.Lin.finish q11 q23 true q2 true (Tropic.Pack.spot
                                     (Nat.pow 27 7)) (Tropic.spot_intro q11 q23 7 q2 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))))) q61 0
                                     (@Tropic.checked q11 q23 _ 27 rfl rfl) q65 :) :); have q70 := (fun (q68 : Tropic.Good q11 false false q2) => Tropic.Step.cmp_link _ q40 _ _ q37 (Tropic.Step.cmp_z _ _ _ _ q39)
                                     (Tropic.Step.prod_left q11 q2 q6 q7 rfl q68) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 7 q2 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 11 q18 27 rfl rfl)
                                     (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q11 q18) :); have q75 := (fun (q72 : Tropic.Good q11 false false q3) => have q73 := (Tropic.Step.prod_right q11 q2 q6 q7 rfl
                                     (Tropic.Step.prod_left q11 q3 q5 q6 rfl q72) :); (Tropic.Step.cmp_link _ q40 _ _ q37 (Tropic.Step.cmp_z _ _ _ _ q39) q73 :) :); have q101 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q23 q19 _
                                     (@Tropic.Mag.ofMul q11 q23 q2 _ (Tropic.spot_intro q11 q23 7 q2 27 rfl rfl) q6 _ (Tropic.spot_intro q11 q23 6 q6 27 rfl rfl) q7 _ (Tropic.spot_intro q11 q23 8 q7 27 rfl rfl) rfl
                                     (@Tropic.Step.cmp_link q11 q40 q8 q7 q37 (Tropic.Step.cmp_z _ _ _ _ q39)))) _ (Tropic.Mag.plus _ _ _ _ q98 _ q100) :); have q102 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q23 q19 q40 q18 _
                                     (Tropic.spot_intro q11 q23 11 q18 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 10 _ 27 rfl rfl) (Tropic.Step.cost_lb q11 q18) q51 (@Tropic.Mag.twoMark q11 q19)) _ (@Tropic.Mag.plus q11 q23 q19 _
                                     (@Tropic.Mag.weak q11 q23 q19 q40 q22 _ (Tropic.spot_intro q11 q23 15 q22 27 rfl rfl) _ _ q83 q93 q96 (@Tropic.Mag.twoMark q11 q19)) _ (@Tropic.Mag.weak q11 q23 q19 q40 q8 _
                                     (Tropic.spot_intro q11 q23 3 q8 27 rfl rfl) q7 _ (Tropic.spot_intro q11 q23 8 q7 27 rfl rfl) q37 (Tropic.Step.cmp_z _ _ _ _ q39) (@Tropic.Mag.twoMark q11 q19))) :);
                                     have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 7 q2 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 11 q18 27 rfl rfl) (Classical.byContradiction q67) q70
                                     (Tropic.Mag.twoMark q11 q19) :); have q108 := (fun (q105 : Tropic.Good q11 false false q5) => have q106 := (Tropic.Step.prod_right q11 q2 q6 q7 rfl (Tropic.Step.prod_right q11 q3 q5 q6 rfl q105) :);
                                     (Tropic.Step.cmp_link _ q40 _ _ q37 (Tropic.Step.cmp_z _ _ _ _ q39) q106 :) :); have q155 := (fun (q47 : Tropic.Cmp q11 q40 q3 q16) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _
                                     (Tropic.spot_intro q11 q23 4 q3 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) q47 q75 (Tropic.Mag.twoMark q11 q18) :); have q104 := (Tropic.Mag.weak _ _ _ _ _ _
                                     (Tropic.spot_intro q11 q23 4 q3 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) q47 q75 (Tropic.Mag.twoMark q11 q19) :); have q125 := (fun (q82 : Tropic.Cmp q11 q40 q5 q22) =>
                                     have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 5 q5 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 15 q22 27 rfl rfl) q82 q108 (Tropic.Mag.twoMark q11 q19) :);
                                     have q110 := (Tropic.Mag.plus _ _ _ _ q103 _ (Tropic.Mag.plus _ _ _ _ q104 _ q109) :); have q111 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q101) _
                                     (Tropic.Mag.plus _ _ _ _ q102 _ q110) :); have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 3 q8 27 rfl rfl) q39 q17 _ q111
                                     (@Tropic.checked q11 q23 _ 27 rfl rfl) :); have q124 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q112 q120) q123 :); (Tropic.Mag.finish _ _ q124 :) :);
                                     have q126 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q23 15 q22 27 rfl rfl) q125 :); have q127 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 15))) q126 2 :); have q131 := (fun (q77 : ¬Tropic.Cmp q11 q40 q5 q21) => have q128 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q23 12 q21 27 rfl rfl) q77 :);
                                     have q129 := (Tropic.Lin.plus _ _ _ _ _ q127 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q128 :); (Tropic.Lin.finish q11 q23 false q5 true (Tropic.Pack.spot (Nat.pow 27 5))
                                     (Tropic.spot_intro q11 q23 5 q5 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 27 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))
                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q129) 0
                                     (@Tropic.checked q11 q23 _ 27 rfl rfl) q108 :) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 5 q5 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 12 q21 27 rfl rfl)
                                     (Classical.byContradiction q131) q108 (Tropic.Mag.twoMark q11 q18) :); have q147 := (fun (q144 : Tropic.Good q11 true false q21) => have q145 := (Tropic.Step.sign_zero _ _ q144 (@Iff.mp _ _
                                     (@Tropic.Op.leSub q11 q5 q16) (@And.right _ _ hlog_two)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q131) q108 q145 :) :); have q149 := (fun (q133 : ¬Tropic.Cmp q11 q40 q21 q16) =>
                                     have q139 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) q133 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 1))) q139 _ q142 :); (Tropic.Lin.finish q11 q23 true q21 false (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.spot_intro q11 q23 12 q21 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 1))) (Tropic.Pack.times
                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 15)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) 2))) (Tropic.Lin.plus _ _ _ _ _ q138 _ q143) 1 (@Tropic.checked q11 q23 _ 27 rfl rfl) q147 :) :);
                                     have q150 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q131) q108 :); have q151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 12 q21 27 rfl rfl) _ _
                                     (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) (Classical.byContradiction q149) q150 (Tropic.Mag.twoMark q11 q18) :); have q152 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q132 _ q151) :);
                                     have q153 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q55 _ q71) _ q152 :); have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) _ _
                                     (Tropic.spot_intro q11 q23 3 q8 27 rfl rfl) q39 q17 _ (Tropic.Mag.plus _ _ _ _ q54 _ q153) (@Tropic.checked q11 q23 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q154 :) :);
                                     have q156 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) q155 :); have q160 := (fun (q46 : ¬Tropic.Cmp q11 q40 q3 (hnatCast (hcard I))) =>
                                     have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 1)) q156 (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q45 q46) :);
                                     have q158 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q23 _ q3 _ (@Tropic.Lin.rzNeg q11 q23 _ (@Tropic.Lin.radd q11 q23 _ _ q45 q16 _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) q3 _
                                     (Tropic.spot_intro q11 q23 4 q3 27 rfl rfl) rfl))) _ q157 :); (Tropic.Lin.finish q11 q23 false q3 false (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.spot_intro q11 q23 4 q3 27 rfl rfl) (Tropic.Pack.plus
                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.spot (Nat.pow 27 9)))) q158 0 (@Tropic.checked q11 q23 _ 27 rfl rfl) q75 :) :); have q161 := (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q160) q75 :); have q170 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 4 q3 27 rfl rfl) _ _ q45 (Classical.byContradiction q160) q75
                                     (Tropic.Mag.rootMark q11 q40) :); have q172 := (fun (q162 : Tropic.Cmp q11 q40 q20 q16) => have q167 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 0 q20 27 rfl rfl) _ _
                                     (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) q162 q166 (Tropic.Mag.rootMark q11 q40) :); have q168 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q23 0 q20 27 rfl rfl) _
                                     (Tropic.Mag.plus _ _ _ _ q163 _ q167) (@Tropic.checked q11 q23 _ 27 rfl rfl) :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) small q161 q168 :);
                                     have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 4 q3 27 rfl rfl) q155 q17 _ (Tropic.Mag.plus _ _ _ _ q169 _ q170)
                                     (@Tropic.checked q11 q23 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q171 :) :); have q173 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q11 q23 0 q20 27 rfl rfl) _ _ q83
                                     (Tropic.Step.cost_ub _ _ q172) q166 (Tropic.Mag.twoMark q11 q19) :); have q174 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q173 _ q98) :); have q175 := (Tropic.Mag.forceMark _ _ _ _ _
                                     (Tropic.spot_intro q11 q23 0 q20 27 rfl rfl) _ q174 (@Tropic.checked q11 q23 _ 27 rfl rfl) :); have q176 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _
                                     (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) small q161 q175 :); have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q23 q19 _ (@Tropic.Mag.ofMul q11 q23 q2 _
                                     (@Tropic.spot_intro q11 q23 7 q2 27 rfl rfl) q6 _ (Tropic.spot_intro q11 q23 6 q6 27 rfl rfl) q7 _ (Tropic.spot_intro q11 q23 8 q7 27 rfl rfl) rfl (@Tropic.Step.cmp_link q11 q40 q8 q7 q37
                                     (Tropic.Step.cmp_z _ _ _ _ q39)))) _ (Tropic.Mag.plus _ _ _ _ q176 _ q100) :); have q178 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 4 q3 27 rfl rfl) _ _ q45
                                     (Classical.byContradiction q160) q75 (Tropic.Mag.twoMark q11 q19) :); have q181 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q11 q23 0 q20 27 rfl rfl) q175 :); have q182 := (Tropic.Mag.plus _ _ _ _
                                     (@Tropic.Mag.ofUnit q11 q23 q19 _ (@Tropic.Mag.ofMul q11 q23 q2 _ (Tropic.spot_intro q11 q23 7 q2 27 rfl rfl) q6 _ (Tropic.spot_intro q11 q23 6 q6 27 rfl rfl) q7 _
                                     (Tropic.spot_intro q11 q23 8 q7 27 rfl rfl) rfl (@Tropic.Step.cmp_link q11 q40 q8 q7 q37 (Tropic.Step.cmp_z _ _ _ _ q39)))) _ q181 :); have q183 := (Tropic.Mag.plus _ _ _ _
                                     (Tropic.Mag.ofUnit _ _ q19 _ q43) _ q182 :); have q184 := (Tropic.Mag.plus _ _ _ _ q183 _ (@Tropic.Mag.plus q11 q23 q19 _ (@Tropic.Mag.weak q11 q23 q19 q40 _ _ q83 q20 _
                                     (Tropic.spot_intro q11 q23 0 q20 27 rfl rfl) (@Tropic.Step.cost_lb q11 _) (Tropic.Step.cmp_link _ q40 _ _ q93 q96) (Tropic.Mag.twoMark q11 q19)) _ (Tropic.Mag.plus _ _ _ _ q176 _ q100)) :);
                                     have q188 := (fun (q180 : Tropic.Cmp q11 q40 q5 q22) => have q185 := (Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.plus q11 q23 q19 _ q103 _ (@Tropic.Mag.plus q11 q23 q19 _ q178 _
                                     (@Tropic.Mag.weak q11 q23 q19 q40 q5 _ (Tropic.spot_intro q11 q23 5 q5 27 rfl rfl) q22 _ (Tropic.spot_intro q11 q23 15 q22 27 rfl rfl) q180 q108 (Tropic.Mag.twoMark q11 q19)))) :);
                                     have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 3 q8 27 rfl rfl) q39 q17 _ (Tropic.Mag.plus _ _ _ _ q184 _ q185)
                                     (@Tropic.checked q11 q23 _ 27 rfl rfl) :); have q187 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q186 q120) q123 :); (Tropic.Mag.finish _ _ q187 :) :);
                                     have q189 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q23 15 q22 27 rfl rfl) q188 :); have q190 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 15))) q189 2 :); have q194 := (fun (q179 : ¬Tropic.Cmp q11 q40 q5 q21) => have q191 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q23 12 q21 27 rfl rfl) q179 :);
                                     have q192 := (Tropic.Lin.plus _ _ _ _ _ q190 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q191 :); (Tropic.Lin.finish q11 q23 false q5 true (Tropic.Pack.spot (Nat.pow 27 5))
                                     (Tropic.spot_intro q11 q23 5 q5 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 27 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))
                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q192) 0
                                     (@Tropic.checked q11 q23 _ 27 rfl rfl) q108 :) :); have q195 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 5 q5 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 12 q21 27 rfl rfl)
                                     (Classical.byContradiction q194) q108 (Tropic.Mag.twoMark q11 q19) :); have q200 := (fun (q197 : Tropic.Good q11 true false q21) => have q198 := (Tropic.Step.sign_zero _ _ q197 (@Iff.mp _ _
                                     (@Tropic.Op.leSub q11 q5 q16) (@And.right _ _ hlog_two)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q194) q108 q198 :) :); have q205 := (fun (q196 : ¬Tropic.Cmp q11 q40 q21 q16) =>
                                     have q201 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) q196 :); have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 1))) q201 _ q142 :); (Tropic.Lin.finish q11 q23 true q21 false (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.spot_intro q11 q23 12 q21 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 1))) (Tropic.Pack.times
                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 15)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) 2))) (Tropic.Lin.plus _ _ _ _ _ q138 _ q202) 1 q203 q200 :) :); have q206 := (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q194) q108 :); have q207 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 12 q21 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl)
                                     (Classical.byContradiction q205) q206 (Tropic.Mag.twoMark q11 q19) :); have q208 := (Tropic.Mag.plus _ _ _ _ q178 _ (Tropic.Mag.plus _ _ _ _ q195 _ q207) :); have q209 := (Tropic.Mag.plus _ _ _ _
                                     (@Tropic.Mag.plus q11 q23 q19 _ (@Tropic.Mag.weak q11 q23 q19 q40 q18 _ (Tropic.spot_intro q11 q23 11 q18 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 10 _ 27 rfl rfl) (Tropic.Step.cost_lb q11 q18) q51
                                     (Tropic.Mag.twoMark q11 q19)) _ (@Tropic.Mag.plus q11 q23 q19 _ (@Tropic.Mag.weak q11 q23 q19 q40 q8 _ (Tropic.spot_intro q11 q23 3 q8 27 rfl rfl) q7 _ (Tropic.spot_intro q11 q23 8 q7 27 rfl rfl) q37
                                     (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q11 q19)) _ q103)) _ q208 :); have q210 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q177) _ q209 :);
                                     have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q11 q23 3 q8 27 rfl rfl) q39 q17 _ q210 q211 :); have q213 := (Tropic.Mag.joinOut _ _ _ _
                                     (Tropic.Mag.joinOut _ _ _ _ q212 q120) q123 :); (Tropic.Mag.finish _ _ q213 :)
                                   exact Classical.byContradiction q214))
  rw [testable_iff_card]; (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Hy ℝ) := hnatCast (hcard (Lane I lanes))
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := Q 503000000
                           let q7 := Tropic.Step.zero q5
                           have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
                           let q10 := Tropic.Step.one q5
                           have q11 := Tropic.Step.cmp_link q5 (Scale.v accuracy) q6 q10 (@And.right _ _ (@QS_cmp _)) q9
                           let q12 := Cloud 689000000
                           have q13 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 2 (Tropic.Step.cost q5 q12) 9 rfl rfl
                           have q14 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q12) (Cloud 1))
                           have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                           have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q10 9 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q13 q15)
                           have q19 := fun (q17 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q7 q12) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.of_zero q5 q12 true q17)
                           let q20 := Tropic.Step.two q5
                           have q21 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 3 q12 9 rfl rfl
                           have q22 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q12) (Cloud 1))
                           have q23 := Tropic.Mag.weak _ _ _ q20 _ _ q21 _ _ q13 (Tropic.Step.cost_lb q5 q12) q19 q22
                           have q25 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 8 (Tropic.Op.sub q5 q2 q12) 9 rfl rfl
                           have q26 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q12)) (Tropic.Op.leSub q5 q2 q12) b
                           have q36 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 0 q10 9 rfl rfl
                           have q37 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 1 q2 9 rfl rfl
                           have q38 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                              (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                           have q40 := @Nat.le_of_ble_eq_true (Nat.succ 1) 689000000 rfl
                           have q41 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Cloud 1) q10) (@Iff.refl _) (Cloud_gap q40)
                           have q42 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 4 (Cloud 1) 9 rfl rfl
                           have q43 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 5 (Tropic.Step.cost q5 (Cloud 1)) 9 rfl rfl
                           have q44 := Tropic.Mag.weak _ _ _ q20 _ _ q42 _ _ q43 (Tropic.Step.cost_lb q5 (Cloud 1)) (Tropic.Step.cmp_z _ _ _ _ q41) q22
                           have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q14)) _ q44
                           have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q36)) _ q45
                           have q47 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                              (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 9 4))))))) 9 rfl rfl
                           have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q42 q41 q11 _ q46 q47
                           have q49 := @Iff.mp _ (¬Tropic.Cmp q5 (Cloud 1) horizonH q10) (Iff.refl (¬Grow (Cloud 1) horizonH 1)) (And.right (And.right (Cloud_growth 1)))
                           have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q36)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl)
                             (@Tropic.Mag.leftMark q5 _ _ q12 (Tropic.Mag.leftMark _ _ _ _ q14))) _ (@Tropic.Mag.weak q5 _ _ q20 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl)
                             (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 _ _ q10 q49) q22))
                           have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) q49 q11 _ q50 (@Tropic.checked q5 _ _ 9 rfl rfl)
                           have q53 := fun (q1 : ¬Grow horizonH q2 1) => have q31 := (fun (q29 : Tropic.Good q5 true true q2) => have q30 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (Lane I lanes))) q29 :);
                             (Tropic.Step.cmp_z q5 horizonH q2 q10 q1 q30 :) :); have q33 := (fun (q24 : ¬Tropic.Cmp q5 q20 q2 q12) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                             (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q25 q26) :); have q28 := (Tropic.Lin.plus _ _ _ _ _
                             (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 9 rfl rfl) q12 _ q21 q2 _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q12))) _ q27 :);
                             (Tropic.Lin.finish q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
                             (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
                             Tropic.Op.sub q5 q2 q12))) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8))
                             (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 9 8))))) q28 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q31 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q21 (Classical.byContradiction q33)
                             (Tropic.Step.cmp_z q5 horizonH q2 q10 q1) q22 :); have q35 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q23 _ q34) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q37 q1 q11 _ q35 q38 :);
                             have q52 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q48) q51 :); (Tropic.Mag.finish _ _ q52 :)
                           exact Classical.byContradiction q53)
