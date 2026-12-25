-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Desk.Hit
public import OAI.NumberTheory.EllipticRank.ScaleOracle
public import OAI.NumberTheory.EllipticRank.Low.Result

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff
open Flux

lemma lane_bound : receipt.Mod (hlog (hcard z.M.L)) := by
  have p : (1 : ℝˢ) ≤ hcard z.M.L := by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         have q3 := Tropic.Op.leSub ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                           (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast (hcard (M z).L))
                                         have q4 := @Iff.mp (@LE.le (Hy ℝ) _ 1 (hnatCast (hcard (M z).L))) (Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } true true
                                           (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                           (hnatCast (hcard (M z).L)))) q3 (@Settings.lge _)
                                         have q5 := @Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hnatCast (hcard (M z).L))) (Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } true true
                                           (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                           (hnatCast (hcard (M z).L)))) q3 q4
                                         have q6 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hnatCast (hcard (M z).L)))) => q1 q5
                                         exact Classical.byContradiction q6)
  have : 0 ≤ hlog (hcard z.M.L) := by (suffices q0 : ∀ (capture : Type), (@LE.le ℝ _ 1 (Nat.cast (Nat.card capture))) → 0 ≤ Real.log (Nat.cast (Nat.card capture)) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q5 := (M z).L
                                          let q6 := hcard q5
                                          let q11 : (Hy ℝ) := hnatCast q6
                                          have q28 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :);
                                            have q26 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 (Playhouse.sound z.toPlayhouse).L q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q5) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i =>
                                            Nat.card (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q9 :); have q12 := (Transfer.Prog.models_push _
                                            (fun ρ => ℝ) (fixed ℝ) _ q11 _ (fun i => Nat.cast (Nat.card (q2 i))) q4 q10 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q25 := (fun (q14 : Reidx q1)
                                            (q15 : ∀ (i : ShelfModel.Sample), @LE.le ℝ _ 1 (Nat.cast (Nat.card (q2 (q14.run i))))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
                                            (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage ℝ 0) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => Nat.card (q2 (q14.run i)))
                                            (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _ (@Transfer.Prog.models_empty q14.stage)
                                            (@Rep.reidx q1 _ _ _ q2 q3 q14))) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                            (fixed ℝ) _ q11 _ (fun i => Nat.cast (Nat.card (q2 (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q11) _ q19 :);
                                            have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q11) _ (fun i => Real.log (Nat.cast (Nat.card (q2 (q14.run i))))) q16 q20 :); have q22 := (Transfer.Prog.tr_readProp _
                                            (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0 _ (q15 q23)) :); (Transfer.doneBase q14.stage _ q24 :) :);
                                            (Transfer.dischargeProof _ _ _ p _ q13 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :)
                                          exact Transfer.doneClose _ _ q28); clear p; intro capture p); exact Real.log_nonneg p
  change StageSize.floorG.Mod _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := hlog (hnatCast (hcard (M z).L))
   have q3 := @Nat.le_of_ble_eq_true (Nat.succ 600000000) 640000000 rfl
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Slack 640000000
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Slack 600000000) q7) (@Iff.refl _) (Slack_gap q3)
   have q9 := Tropic.Step.cmp_link q5 (Scale.v StageSize.floorG) (Slack 600000000) q7 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   have q10 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h =>
     Slack 600000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 0 q7 9 rfl rfl
   have q11 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v StageSize.floorG) q6) _ (Tropic.Mag.ofOne _ _ _ q10)
   have q12 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h =>
     Slack 600000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 2 (Tropic.Step.cost q5 q6) 9 rfl rfl
   have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v StageSize.floorG) q6)
   have q14 := Tropic.Mag.marked _ _ _ _ _ q12 (Tropic.Mag.rightMark _ _ _ _ q13)
   have q17 := fun (q15 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q15)
   let q18 := Tropic.Step.two q5
   have q19 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h =>
     Slack 600000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 3 q6 9 rfl rfl
   have q20 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v StageSize.floorG) q6)
   have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q12 (Tropic.Step.cost_lb q5 q6) q17 q20
   have q23 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h =>
     Slack 600000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 5 (Tropic.Op.sub q5 q2 q6) 9 rfl rfl
   have q24 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6)) (Tropic.Op.leSub q5 q2 q6) (log_volume z)
   have q35 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h =>
     Slack 600000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 1 q2 9 rfl rfl
   have q36 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h =>
     Slack 600000000) fun h => Tropic.Op.sub q5 q2 q6)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
   have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q7 _ q10 (@And.right _ _ (@SlackS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.leftMark q5 _ _ q6 q13)) (@Tropic.checked q5 _ _ 9 rfl rfl)
   have q40 := fun (q1 : ¬Scale.Mod StageSize.floorG q2) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 (Scale.v StageSize.floorG) q2 q7 q1 (Tropic.Step.sign_zero q5 q2 this q27) :); have q31 := (fun
     (q22 : ¬Tropic.Cmp q5 q18 q2 q6) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q24) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) q6 _ q19 q2 _
     (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q25 :); (Tropic.Lin.finish q5
     ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Slack 600000000) fun h =>
     Tropic.Op.sub q5 q2 q6)) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q26 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q29 :) :);
     have q32 := (Tropic.Step.cmp_z q5 (Scale.v StageSize.floorG) q2 q7 q1 :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q19 (Classical.byContradiction q31) q32 q20 :);
     have q34 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q11 _ q14) _ (Tropic.Mag.plus _ _ _ _ q21 _ q33) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q35 q1 q9 _ q34 q36 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q38) :)
   exact Classical.byContradiction q40)

lemma room : 1 ≺ₐ[receipt.v] (z.pairing .mid).cold.A := by
  rw [show (z.pairing .mid).cold.A = logHorizonCore from (z.fuel .mid).budget]
  change _ ≺ₐ[StageSize.floorG.v] _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.v StageSize.floorG
   have q3 := of_decide_eq_true (@id (decide (0 < 600000000) = true) rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Slack 600000000
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 logHorizonCore q7) (@Iff.refl _) (Slack_horizon_gap q3)
   have q11 := fun (q9 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q9)
   have q12 := Tropic.Step.cmp_link q5 q2 q6 q7 (@And.right _ _ (@SlackS_cmp _)) q11
   let q15 := Tropic.Step.cost q5 q2
   have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q17 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q7) fun h => q2)) (Tropic.fork q5 3 (fun h => logHorizonCore) (Tropic.fork q5 4 (fun h => 2) fun h =>
     Tropic.Op.sub q5 2 q2)) }) 1 q7 11 rfl rfl
   have q18 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q17)
   let q20 := Tropic.Step.two q5
   have q23 := fun (q21 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q21)
   have q25 := Tropic.Mag.ofUnit q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q7) fun h => q2)) (Tropic.fork q5 3 (fun h => logHorizonCore) (Tropic.fork q5 4 (fun h => 2) fun h =>
     Tropic.Op.sub q5 2 q2)) }) q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q18
   have q30 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q7) fun h => q2)) (Tropic.fork q5 3 (fun h => logHorizonCore) (Tropic.fork q5 4 (fun h => 2) fun h =>
     Tropic.Op.sub q5 2 q2)) }) 0 q15 11 rfl rfl
   have q31 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q7) fun h => q2)) (Tropic.fork q5 3 (fun h => logHorizonCore) (Tropic.fork q5 4 (fun h => 2) fun h =>
     Tropic.Op.sub q5 2 q2)) }) 2 q2 11 rfl rfl
   have q34 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q7 _ q17 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 _ _ _
     (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) q2 _ q31 _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
   have q35 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q7) fun h => q2)) (Tropic.fork q5 3 (fun h => logHorizonCore) (Tropic.fork q5 4 (fun h => 2) fun h =>
     Tropic.Op.sub q5 2 q2)) }) 5 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
   have q36 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (SlackS 600000000))
   have q39 := fun (q33 : ¬Tropic.Promo q5 true q7 q2) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q33) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q35 q36) :); (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q7) fun h => q2)) (Tropic.fork q5 3 (fun h =>
                                                                        logHorizonCore) (Tropic.fork q5 4 (fun h => 2) fun h => Tropic.Op.sub q5 2 q2)) }) true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) q17 (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q37) 1
                                                                        (@Tropic.checked q5 _ _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
   have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
   have q41 := Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q17 (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q20 _ _ q40 q12) (Tropic.Mag.rootMark q5 q6)
   have q44 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q7) fun h => q2)) (Tropic.fork q5 3 (fun h => logHorizonCore) (Tropic.fork q5 4 (fun h => 2) fun h =>
     Tropic.Op.sub q5 2 q2)) }) 3 logHorizonCore 11 rfl rfl
   have q47 := fun (q1 : ¬Much q2 1 logHorizonCore) => have q14 := (fun (q13 : ¬Tropic.Cmp q5 q2 logHorizonCore q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q29 := (fun (q19 : Tropic.Cmp q5 q20 q15 q7) =>
     have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q15 11 rfl rfl) _ _ q17 q19 q23 (Tropic.Mag.twoMark q5 q6) :); have q26 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q15 11 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q25 _ q24) (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) _ _ q17 (Classical.byContradiction q14)
     (Tropic.Step.cmp_z _ _ _ _ q8) q26 :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q8 q12 _ q27 (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :);
     have q32 := (Tropic.Mag.weak _ _ _ q20 _ _ q30 _ _ q31 (Tropic.Step.cost_ub _ _ q29) q23 (Tropic.Mag.twoMark q5 q6) :); have q42 := (Tropic.Mag.plus _ _ _ _ q32 _ q41 :); have q43 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q25 _ q42) (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ q17 (Classical.byContradiction q14)
     (Tropic.Step.cmp_z _ _ _ _ q8) q43 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) q8 q12 _ q45 (@Tropic.checked q5 _ _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q46 :)
   exact Classical.byContradiction q47)

lemma discount : z.M.rate.val ≺ₐ[z.M.h.v] 1 := by
  change _ ≺ₐ[StageSize.H.v] _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (Chassis.rate (M z).toChassis)
   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 12) 17 rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 12) (Ej 17) q6) (@Iff.refl _) q3
   have q8 := Tropic.Step.cmp_link q5 (Scale.v (EjS 17)) (Ej 17) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
   let q9 := Q 510000000
   have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.H)) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v StageSize.H)
                                         (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 (Ej 12)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 12) fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) (Ej 12))
     (Tropic.fork q5 8 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q9))) }) 1 q6 11 rfl rfl
   have q11 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Q 400000000) (Ej 12)) _ (Tropic.Mag.ofOne _ _ _ q10)
   have q12 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.H)) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v StageSize.H)
                                         (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 (Ej 12)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 12) fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) (Ej 12))
     (Tropic.fork q5 8 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q9))) }) 4 (Tropic.Step.cost q5 (Ej 12)) 11 rfl rfl
   have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 400000000) (Ej 12))
   have q14 := Tropic.Mag.marked _ _ _ _ _ q12 (Tropic.Mag.rightMark _ _ _ _ q13)
   have q15 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 12 rfl)
   have q16 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 12) q6) (@Iff.refl _) q15
   let q17 := Tropic.Step.two q5
   have q18 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.H)) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v StageSize.H)
                                         (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 (Ej 12)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 12) fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) (Ej 12))
     (Tropic.fork q5 8 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q9))) }) 5 (Ej 12) 11 rfl rfl
   have q19 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Q 400000000) (Ej 12))
   have q20 := Tropic.Mag.weak _ _ _ q17 _ _ q18 _ _ q12 (Tropic.Step.cost_lb q5 (Ej 12)) (Tropic.Step.cmp_z _ _ _ _ q16) q19
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 _ _
     (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl) q9 _ (@Tropic.spot_intro q5 _ 3 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q9)))
   have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.H)) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v StageSize.H)
                                         (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 (Ej 12)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 12) fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) (Ej 12))
     (Tropic.fork q5 8 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q9))) }) 7 (Tropic.Op.sub q5 (Ej 0) (Ej 12)) 11 rfl rfl
   have q25 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 12))) (Tropic.Op.leSub q5 (Ej 0) (Ej 12)) (@And.left _ _ (@Ej_trigger _))
   have q26 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q9)) (Tropic.Op.eqSub q5 (Ej 0) q9) (And.left (And.right (Ej_trigger 17)))
   have q27 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.H)) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v StageSize.H)
                                         (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 (Ej 12)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 12) fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) (Ej 12))
     (Tropic.fork q5 8 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q9))) }) 9 (Tropic.Op.sub q5 (Ej 0) q9) 11 rfl rfl
   have q28 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q27 (Tropic.Step.of_zero _ _ false q26)
   have q29 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 q25) (Tropic.Pack.spot (Nat.pow 11 9)) q28
   have q31 := fun (q21 : ¬Tropic.Promo q5 true q9 (Ej 12)) => have q23 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))
     (@Tropic.Lin.ofNotPromo q5 _ q9 _ _ _ q18 q21) :); (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.H)) fun h => q6) (Tropic.fork q5 2
                                                                                   (fun h => Scale.v StageSize.H) (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 (Ej 12)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 12)
                                                           fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) (Ej 12)) (Tropic.fork q5 8 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q9))) }) true q9 true (Tropic.Pack.spot
                                                           (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7))
                                                           (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9))
                                                           (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q29) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) (@Iff.mp _ _
     (@Tropic.Op.ltNot q5 _ q9) (@And.left _ _ (@Q_large _))) :)
   have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
   have q33 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
   have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 400000000) q9 q6) (@Iff.refl _) (Q_gap q33)
   have q35 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q5 _ 3 q9 11 rfl rfl) _ _ q18 q32 (Tropic.Step.cmp_z _ _ _ _ q34) q19
   have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q11 _ q14) _ (Tropic.Mag.plus _ _ _ _ q20 _ q35)
   have q37 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.H)) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v StageSize.H)
                                         (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 (Ej 12)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 12) fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) (Ej 12))
     (Tropic.fork q5 8 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q9))) }) 3 q9 11 rfl rfl
   have q38 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.H)) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v StageSize.H) (Tropic.fork q5 3
                                      (fun h => q9) fun h => Tropic.Step.cost q5 (Ej 12)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 12) fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) (Ej 12)) (Tropic.fork q5 8
     (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q9))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
   have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q37 q34 q8 _ q36 q38
   have q40 := @Watered.rebate (Showpiece.plates z.piece View.mid Rack.big) instSmallLevelMidQuota (Showpiece.Ready.watered (ready z))
   have q41 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 12) q6 q2) (@Iff.refl _) q40
   have q46 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (M z).r) (Scale.v StageSize.H) q6) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
   have q47 := Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.cost_lb q5 (Scale.v StageSize.H)) (Tropic.Step.cmp_z _ _ _ _ q46)
   have q48 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.H)) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v StageSize.H)
                                         (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 (Ej 12)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 12) fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) (Ej 12))
     (Tropic.fork q5 8 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q9))) }) 0 (Tropic.Step.cost q5 (Scale.v StageSize.H)) 11 rfl rfl
   have q54 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.H)) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v StageSize.H)
                                         (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 (Ej 12)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 12) fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) (Ej 12))
     (Tropic.fork q5 8 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q9))) }) 2 (Scale.v StageSize.H) 11 rfl rfl
   have q55 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.H)) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v StageSize.H) (Tropic.fork q5 3
                                      (fun h => q9) fun h => Tropic.Step.cost q5 (Ej 12)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 12) fun h => q2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) (Ej 12)) (Tropic.fork q5 8
     (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q9))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
   have q57 := fun (q45 : Tropic.Cmp q5 q17 (Tropic.Step.cost q5 (Scale.v StageSize.H)) q6) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q10 q45 q47 (Tropic.Mag.twoMark q5 (Scale.v (M z).r)) :); have q50 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.negUnit q5 _ _ (Tropic.Mag.ofOne _ _ _ q10))) _ q49 :); have q51 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _ q50 (@Tropic.checked q5 _ _ 11 rfl rfl) :);
     have q52 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q48 q51) _ (@Tropic.Mag.weak q5 _ _ q17 _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q5 (Scale.v StageSize.H))
     (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q5 (Scale.v (M z).r))) :); have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (Tropic.Mag.ofOne _ _ _ q10)) _ q52 :);
     have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q54 q46 q8 _ q53 q55 :); (Tropic.Mag.finish _ _ q56 :)
   have q58 := Tropic.Mag.weak _ _ _ q17 _ _ q48 _ _ q54 (Tropic.Step.cost_ub _ _ q57) q47 q19
   have q59 := Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.weak q5 _ _ _ _ _ q54 q6 _ q10 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q46) (@Tropic.Mag.leftMark q5 _ _ _ q13))
   have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.negUnit q5 _ _ (Tropic.Mag.ofOne _ _ _ q10))) _ q59
   have q61 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _ q60 (@Tropic.checked q5 _ _ 11 rfl rfl)
   have q65 := fun (q1 : ¬Much (Scale.v StageSize.H) q2 1) => have q43 := (fun (q42 : ¬Tropic.Cmp q5 (Scale.v StageSize.H) q6 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q42) :); have q44 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q43) q8 :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q5 _ 6 q2 11 rfl rfl) (Classical.byContradiction q43) q8 q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 6 q2 11 rfl rfl) _ _ q10 q41 q44 _ q62 (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q63) :)
   exact Classical.byContradiction q65)

attribute [local implicit_reducible] Span.sheets Rolling.trial
open Low OAI.NumberTheory.RankCircuits.XTR
namespace Hit
variable {z} {p : Concert} [Rooted z.M] (d : z.Hit p)

abbrev scope : Scope d.b.sheets.toParams :=
  ⟨receipt,by change StageSize.floorG ≤ EjS 17; (set_option backward.isDefEq.respectTransparency false in
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 let q5 := Slack 600000000
                                                 have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _))
                                                   (Tropic.Step.of_zero q4 q5 true q2)
                                                 have q8 := Tropic.Step.cmp_link q4 (Scale.v StageSize.floorG) q5 (Tropic.Step.one q4) (@And.right _ _ (@SlackS_cmp _)) q7
                                                 let q9 := Slack 0
                                                 let q10 := Q 510000000
                                                 have q11 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v StageSize.floorG) (Tropic.fork q4 2
                                                                                       (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0) (Tropic.fork q4 6 (fun h =>
                                                   Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 0 (Tropic.Step.one q4) 15 rfl rfl
                                                 have q12 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v StageSize.floorG) (Tropic.fork q4 2
                                                                                       (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0) (Tropic.fork q4 6 (fun h =>
                                                   Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 1 (Scale.v StageSize.floorG) 15 rfl rfl
                                                 have q14 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v (EjS 17)) q5)
                                                 have q16 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v StageSize.floorG) (Tropic.fork q4 2
                                                                                    (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0) (Tropic.fork q4 6 (fun h =>
                                                   Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                                 have q18 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                                                 have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 17) (Tropic.Step.one q4)) (@Iff.refl _) q18
                                                 have q20 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ _ q11 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q19) (@Tropic.Mag.leftMark q4 _ _ q5 q14)
                                                 have q22 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v StageSize.floorG) (Tropic.fork q4 2
                                                                                       (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0) (Tropic.fork q4 6 (fun h =>
                                                   Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 6 (Tropic.Op.sub q4 (Ej 0) q10) 15 rfl rfl
                                                 have q23 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v StageSize.floorG) (Tropic.fork q4 2
                                                                                       (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0) (Tropic.fork q4 6 (fun h =>
                                                   Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 7 q10 15 rfl rfl
                                                 have q24 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v StageSize.floorG) (Tropic.fork q4 2
                                                                                       (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0) (Tropic.fork q4 6 (fun h =>
                                                   Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 5 (Ej 0) 15 rfl rfl
                                                 have q25 := Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 (Tropic.Op.subRow q4 (Ej 0) q10)
                                                 have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 8 _ 15 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro q4 _ 2 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q10)
                                                 have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
                                                 have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ _
                                                   (@Tropic.spot_intro q4 _ 5 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ q27
                                                 have q29 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v StageSize.floorG) (Tropic.fork q4 2
                                                                                       (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0) (Tropic.fork q4 6 (fun h =>
                                                   Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 3 (Ej 17) 15 rfl rfl
                                                 have q31 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v StageSize.floorG) (Tropic.fork q4 2
                                                                                       (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0) (Tropic.fork q4 6 (fun h =>
                                                   Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 4 (Tropic.Op.sub q4 (Ej 0) (Ej 17)) 15 rfl rfl
                                                 have q32 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 17))) (Tropic.Op.leSub q4 (Ej 0) (Ej 17)) (@And.left _ _ (@Ej_trigger _))
                                                 have q33 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q10)) (Tropic.Op.eqSub q4 (Ej 0) q10) (And.left (And.right (Ej_trigger 0)))
                                                 have q34 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q22 (Tropic.Step.of_zero _ _ false q33)
                                                 have q35 := And.right (And.right (And.right (Slack_growth 0)))
                                                 have q36 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q9 q10)) (Tropic.Op.eqSub q4 q9 q10) q35
                                                 have q37 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v StageSize.floorG) (Tropic.fork q4 2
                                                                                       (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0) (Tropic.fork q4 6 (fun h =>
                                                   Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 8 (Tropic.Op.sub q4 q9 q10) 15 rfl rfl
                                                 have q38 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q37 (Tropic.Step.of_zero _ _ true q36)
                                                 have q39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q38
                                                 have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q31 q32) _ q39
                                                 have q42 := fun (q21 : ¬Tropic.Promo q4 true q9 (Ej 17)) => have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))
                                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q29 q21) :); (Tropic.Lin.finish q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h =>
                                                                                                                              Scale.v StageSize.floorG) (Tropic.fork q4 2 (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                                                                                      (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7
                                                                                                      (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) true q9 true (Tropic.Pack.spot (Nat.pow 15 2))
                                                                                                      (@Tropic.spot_intro q4 _ 2 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
                                                                                                      (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                      (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q40) 0
                                                                                                      (@Tropic.checked q4 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q9) (@And.left _ _ (Slack_growth 0))) :)
                                                 have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
                                                 have q44 := @Nat.le_of_ble_eq_true (Nat.succ 0) 600000000 rfl
                                                 have q45 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q9 (Tropic.Step.one q4)) (@Iff.refl _) (Slack_gap q44)
                                                 have q46 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v StageSize.floorG) (Tropic.fork q4 2
                                                                                       (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0) (Tropic.fork q4 6 (fun h =>
                                                   Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 2 q9 15 rfl rfl
                                                 have q47 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v (EjS 17)) q5)
                                                 have q48 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q46 _ _ q29 q43 (Tropic.Step.cmp_z _ _ _ _ q45) q47
                                                 have q49 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v StageSize.floorG) (Tropic.fork q4 2
                                                                                    (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0) (Tropic.fork q4 6 (fun h =>
                                                   Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                 have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q46 q45 q8 _ (Tropic.Mag.plus _ _ _ _ q20 _ q48) q49
                                                 have q52 := fun (q1 : ¬StageSize.floorG ≤ EjS 17) => have q13 := (Tropic.Step.cmp_z q4 (Scale.v (EjS 17)) (Scale.v StageSize.floorG) (Tropic.Step.one q4) q1 :);
                                                   have q15 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q11 (And.left (SlackS_cmp 600000000)) q13 (Tropic.Mag.rightMark _ _ _ _ q14) :);
                                                   have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q12 q1 q8 _ q15 q16 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q50) :)
                                                 exact Classical.byContradiction q52), by change StageSize.H < StageSize.floorG; (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                                  let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                                                  let q4 := Q 509999999
                                                                                                                                  let q5 := Slack 600000000
                                                                                                                                  let q6 := Tropic.Step.one q3
                                                                                                                                  have q7 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                                                                                                                    (@Slack_growth _)))
                                                                                                                                  let q9 := Tropic.Step.zero q3
                                                                                                                                  have q11 := fun (q8 : Tropic.Good q3 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q3 true true q5)
                                                                                                                                    (Tropic.Op.ltNot q3 q9 q5) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q3 q5 true q8)
                                                                                                                                  have q12 := Tropic.Step.cmp_link q3 (Scale.v StageSize.floorG) q5 q6 (@And.right _ _ (@SlackS_cmp _)) q11
                                                                                                                                  let q13 := Q 400000000
                                                                                                                                  let q14 := Tropic.Step.cost q3 (Scale.v StageSize.H)
                                                                                                                                  let q15 := Tropic.Step.cost q3 (Scale.v StageSize.floorG)
                                                                                                                                  have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                                  let q17 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q14) (Tropic.fork q3 1 (fun h => q6) fun h => Scale.v StageSize.H)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => Scale.v StageSize.floorG) fun h => q5))) (Tropic.fork q3 8
                                                                                                                                    (Tropic.fork q3 6 (fun h => q4) (Tropic.fork q3 7 (fun h => Tropic.Step.cost q3 q4) fun h => q13))
                                                                                                                                    (Tropic.fork q3 9 (fun h => 2) (Tropic.fork q3 10 (fun h => Tropic.Op.sub q3 2 (Scale.v StageSize.H))
                                                                                                                                    fun h => Tropic.Op.sub q3 2 (Scale.v StageSize.floorG)))) }
                                                                                                                                  have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl)
                                                                                                                                  have q19 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q3 q4 q13) _ (Tropic.Mag.negUnit _ _ _ q18)
                                                                                                                                  have q20 := Tropic.spot_intro q3 q17 4 (Scale.v StageSize.floorG) 11 rfl rfl
                                                                                                                                  have q24 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q3 q17 _ (@Tropic.Lin.rscale q3 q17 _ _
                                                                                                                                    (@Tropic.spot_intro q3 q17 9 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl) 1 2
                                                                                                                                    (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 q17 _ _
                                                                                                                                    (@Tropic.spot_intro q3 q17 11 _ 11 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q3 q17 9 _ 11 rfl rfl)
                                                                                                                                    (@Tropic.Op.subRow q3 _ _)))
                                                                                                                                  have q25 := Tropic.spot_intro q3 q17 11 (Tropic.Op.sub q3 2 (Scale.v StageSize.floorG)) 11 rfl rfl
                                                                                                                                  have q26 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v StageSize.floorG)))
                                                                                                                                    (Tropic.Op.leSub q3 2 (Scale.v StageSize.floorG)) (Scale.two_le (SlackS 600000000))
                                                                                                                                  have q29 := fun (q23 : ¬Tropic.Promo q3 true q6 (Scale.v StageSize.floorG)) =>
                                                                                                                                    have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                                                                                    (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11)))
                                                                                                                                    (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q25 q26) :);
                                                                                                                                    (Tropic.Lin.finish q3 q17 true q6 true (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                                                                       (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                                       (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 1
                                                                                                                                       (@Tropic.checked q3 q17 _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                                                                                  have q30 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29)
                                                                                                                                  let q31 := Tropic.Step.two q3
                                                                                                                                  have q32 := Tropic.spot_intro q3 q17 2 (Scale.v StageSize.H) 11 rfl rfl
                                                                                                                                  have q36 := fun (q34 : Tropic.Good q3 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q3 true true q13)
                                                                                                                                    (Tropic.Op.ltNot q3 q9 q13) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q13 true q34)
                                                                                                                                  have q37 := Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q18)
                                                                                                                                  have q40 := fun (q38 : Tropic.Good q3 false false q14) => Tropic.Step.cost_pos _ _
                                                                                                                                    (Tropic.Step.of_zero _ _ true q38)
                                                                                                                                  have q44 := @Iff.mp _ (¬Tropic.Cmp q3 q31 q13 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                                                                                  have q45 := Tropic.checked q3 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8))
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) 11 rfl rfl
                                                                                                                                  have q47 := fun (q33 : Tropic.Cmp q3 q31 q14 q6) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                                    (Tropic.spot_intro q3 q17 0 q14 11 rfl rfl) _ _ (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl) q33 q40
                                                                                                                                    (Tropic.Mag.rootMark q3 q31) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                                                                    (Tropic.spot_intro q3 q17 0 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q37 _ q41)
                                                                                                                                    (@Tropic.checked q3 q17 _ 11 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                                    (Tropic.spot_intro q3 q17 8 q13 11 rfl rfl) _ _ (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl) (@And.right _ _
                                                                                                                                    (@QS_cmp _)) q36 q42 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                    (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl) _ _
                                                                                                                                    (Tropic.spot_intro q3 q17 8 q13 11 rfl rfl) q44 q12 _ q43 q45 :); (Tropic.Mag.finish _ _ q46 :)
                                                                                                                                  have q48 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 q4 q13)
                                                                                                                                  have q49 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q3 q17 0 q14 11 rfl rfl) _ _ q32
                                                                                                                                    (Tropic.Step.cost_ub _ _ q47) q40 q48
                                                                                                                                  have q51 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q3 q17 _ (@Tropic.Lin.rscale q3 q17 _ _
                                                                                                                                    (@Tropic.spot_intro q3 q17 9 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl) 1 2
                                                                                                                                    (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 q17 _ _
                                                                                                                                    (@Tropic.spot_intro q3 q17 10 _ 11 rfl rfl) _ _ q32 _ _ (@Tropic.spot_intro q3 q17 9 _ 11 rfl rfl)
                                                                                                                                    (@Tropic.Op.subRow q3 _ _)))
                                                                                                                                  have q52 := Tropic.spot_intro q3 q17 10 (Tropic.Op.sub q3 2 (Scale.v StageSize.H)) 11 rfl rfl
                                                                                                                                  have q53 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v StageSize.H)))
                                                                                                                                    (Tropic.Op.leSub q3 2 (Scale.v StageSize.H)) (Scale.two_le (QS 400000000))
                                                                                                                                  have q56 := fun (q50 : ¬Tropic.Promo q3 true q6 (Scale.v StageSize.H)) => have q54 := (Tropic.Lin.plus _ _ _ _
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q50)
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q52 q53) :);
                                                                                                                                    (Tropic.Lin.finish q3 q17 true q6 true (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                                                                       (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                                       (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q54) 1
                                                                                                                                       (@Tropic.checked q3 q17 _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                                                                                  have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
                                                                                                                                  have q58 := Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl) (@And.left _ _
                                                                                                                                    (@QS_cmp _)) (Tropic.Step.cmp_link _ q31 _ _ q57 q12) (@Tropic.Mag.rightMark q3 _ q4 q13
                                                                                                                                    (@Tropic.Mag.rootMark q3 _))
                                                                                                                                  have q59 := Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q49 _ q58)
                                                                                                                                  have q60 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q17 0 q14 11 rfl rfl) _ q59
                                                                                                                                    (@Tropic.checked q3 q17 _ 11 rfl rfl)
                                                                                                                                  have q63 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q18)
                                                                                                                                  have q66 := fun (q64 : Tropic.Good q3 false false q15) => Tropic.Step.cost_pos _ _
                                                                                                                                    (Tropic.Step.of_zero _ _ true q64)
                                                                                                                                  have q71 := fun (q62 : Tropic.Cmp q3 q31 q15 q6) => have q67 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                                    (Tropic.spot_intro q3 q17 3 q15 11 rfl rfl) _ _ (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl) q62 q66
                                                                                                                                    (Tropic.Mag.twoMark q3 q4) :); have q68 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                                                                    (Tropic.spot_intro q3 q17 3 q15 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q63 _ q67)
                                                                                                                                    (@Tropic.checked q3 q17 _ 11 rfl rfl) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                                    (Tropic.spot_intro q3 q17 5 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl) (@And.right _ _
                                                                                                                                    (@SlackS_cmp _)) q11 q68 :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                    (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q17 5 q5 11 rfl rfl) q7 q12 _ q69
                                                                                                                                    (@Tropic.checked q3 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :)
                                                                                                                                  have q72 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q3 q17 3 q15 11 rfl rfl) _ _ q20
                                                                                                                                    (Tropic.Step.cost_ub _ _ q71) q66 q48
                                                                                                                                  have q77 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 509999999 rfl
                                                                                                                                  have q78 := @Iff.mp _ (¬Tropic.Cmp q3 q13 q4 q6) (@Iff.refl _) (Q_gap q77)
                                                                                                                                  have q79 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q3 q17 6 q4 11 rfl rfl) _ _
                                                                                                                                    (@Tropic.spot_intro q3 q17 7 _ 11 rfl rfl) (Tropic.Step.cost_lb q3 q4) (Tropic.Step.cmp_z _ _ _ _ q78) q48
                                                                                                                                  have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 q17 _ q4 _
                                                                                                                                    (@Tropic.spot_intro q3 q17 7 _ 11 rfl rfl) (@Tropic.Mag.leftMark q3 _ q4 q13
                                                                                                                                    (@Tropic.Mag.rootMark q3 _))) _ q79
                                                                                                                                  have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q17 _ _ q18) _ q80
                                                                                                                                  have q82 := Tropic.checked q3 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))))) 11 rfl rfl
                                                                                                                                  have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl) _ _
                                                                                                                                    (Tropic.spot_intro q3 q17 6 q4 11 rfl rfl) q78 q12 _ q81 q82
                                                                                                                                  have q85 := fun (q1 : ¬StageSize.H < StageSize.floorG) => have q22 := (fun (q21 : ¬Tropic.Cmp q3
                                                                                                                                    (Scale.v StageSize.H) (Scale.v StageSize.floorG) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :);
                                                                                                                                    have q61 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl)
                                                                                                                                    (Classical.byContradiction q22) (Tropic.Step.cmp_link _ q31 _ _ q30 q12) q60 :);
                                                                                                                                    have q73 := (Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q61 _ q72) :);
                                                                                                                                    have q74 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ q73
                                                                                                                                    (@Tropic.checked q3 q17 _ 11 rfl rfl) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                                    (Tropic.spot_intro q3 q17 5 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q17 1 q6 11 rfl rfl) (And.right
                                                                                                                                    (SlackS_cmp 600000000)) q11 q74 :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                    (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 11 rfl rfl) q7 q12 _ q75
                                                                                                                                    (@Tropic.checked q3 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q76 q83) :)
                                                                                                                                  exact Classical.byContradiction q85)⟩

variable (r : Rolling z.M)
abbrev cuts := (r.trial d.b).toPlates
abbrev axis : GridAction (d.cuts r).toSheets := r.grid d.b z.lit.grid d.grid

variable {r}

omit [Rooted z.M] in
lemma lower_radix : RadixSync z.lit.grid z.lit.W d.b.L := z.extend_radix d.lower
omit [Rooted z.M] in
lemma upper_radix : RadixSync z.lit.grid z.lit.W d.b.U := z.extend_radix d.upper

/-- Low rendering request with our menu of emissions. -/
def file (h : r.Sound) : Ask (d.cuts r) d.scope where
  grid := d.axis r
  pages := r.pages d.b
  total := r.total d.b
  W := z.lit.W
  mod := by change StageSize.floorG.Mod StageSize.rolls; (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 : (Hy ℝ) := hnatCast StageSize.rolls
                                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                          let q6 := Slack 600000000
                                                          let q7 := Tropic.Step.zero q5
                                                          have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Slack_growth _))
                                                            (Tropic.Step.of_zero q5 q6 true q3)
                                                          let q10 := Tropic.Step.one q5
                                                          have q11 := Tropic.Step.cmp_link q5 (Scale.v StageSize.floorG) q6 q10 (@And.right _ _ (@SlackS_cmp _)) q9
                                                          let q12 := Q 500000000
                                                          have q13 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                                Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999))
                                                            (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 2 (Tropic.Step.cost q5 q12) 9 rfl rfl
                                                          have q14 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v StageSize.floorG) q12) (Q 509999999))
                                                          have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                                          have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q10 9 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q13 q15)
                                                          have q19 := fun (q17 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q7 q12) (@And.left _ _ (@Q_large _))
                                                            (Tropic.Step.of_zero q5 q12 true q17)
                                                          let q20 := Tropic.Step.two q5
                                                          have q21 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                                Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999))
                                                            (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 3 q12 9 rfl rfl
                                                          have q22 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v StageSize.floorG) q12) (Q 509999999))
                                                          have q23 := Tropic.Mag.weak _ _ _ q20 _ _ q21 _ _ q13 (Tropic.Step.cost_lb q5 q12) q19 q22
                                                          have q25 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                                Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999))
                                                            (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 7 (Tropic.Op.sub q5 q2 q12) 9 rfl rfl
                                                          have q26 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q12) (@QN_cast _))
                                                          have q38 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                                Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999))
                                                            (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 0 q10 9 rfl rfl
                                                          have q39 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                                Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999))
                                                            (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 1 q2 9 rfl rfl
                                                          have q40 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                             Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999))
                                                            (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 9 1))))))) 9 rfl rfl
                                                          have q42 := @Nat.le_of_ble_eq_true (Nat.succ 500000000) 509999999 rfl
                                                          have q43 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Q 509999999) q10) (@Iff.refl _) (Q_gap q42)
                                                          have q44 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                                Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999))
                                                            (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 4 (Q 509999999) 9 rfl rfl
                                                          have q45 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                                Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999))
                                                            (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) 5 (Tropic.Step.cost q5 (Q 509999999)) 9 rfl rfl
                                                          have q46 := Tropic.Mag.weak _ _ _ q20 _ _ q44 _ _ q45 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q43) q22
                                                          have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q14)) _ q46
                                                          have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q38)) _ q47
                                                          have q49 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                             Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999))
                                                            (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q2 q12)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                                                          have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q44 q43 q11 _ q48 q49
                                                          have q51 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q6 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                          have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q5 _ 6 q6 9 rfl rfl) q51 q11 _ (@Tropic.Mag.weak q5 _ _ _ q6 _
                                                            (@Tropic.spot_intro q5 _ 6 q6 9 rfl rfl) q10 _ q38 (@And.right _ _ (@SlackS_cmp _)) q9 (@Tropic.Mag.leftMark q5 _ _ q12 (Tropic.Mag.leftMark _ _ _ _ q14)))
                                                            (@Tropic.checked q5 _ _ 9 rfl rfl)
                                                          have q54 := fun (q1 : ¬Scale.Mod StageSize.floorG q2) => have q32 := (fun (q29 : Tropic.Good q5 true true q2) => have q30 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast
                                                            (QN 500000000)) q29 :); (Tropic.Step.cmp_z q5 (Scale.v StageSize.floorG) q2 q10 q1 q30 :) :); have q34 := (fun (q24 : ¬Tropic.Cmp q5 q20 q2 q12) =>
                                                            have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q24) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 9 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q25 q26) :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _
                                                            (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl) q12 _ q21 q2 _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q12))) _ q27 :); (Tropic.Lin.finish q5
                                                            ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)) (Tropic.fork q5 6 (fun h => q6) fun h =>
                                                            Tropic.Op.sub q5 q2 q12)) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))))) q28 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q32 :) :); have q35 := (Tropic.Step.cmp_z q5
                                                            (Scale.v StageSize.floorG) q2 q10 q1 :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q21 (Classical.byContradiction q34) q35 q22 :);
                                                            have q37 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q23 _ q36) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q39 q1 q11 _ q37 q40 :);
                                                            have q53 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q50) q52 :); (Tropic.Mag.finish _ _ q53 :)
                                                          exact Classical.byContradiction q54)
  top := d.b.U
  bounded := h.bounded d.grid d.lower_radix d.upper_radix
  pos := d.mint.pos
  discount := z.discount
  strict := by change StageSize.floorG < EjS 17; (set_option backward.isDefEq.respectTransparency false in
                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                  let q5 := Slack 600000000
                                                  have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _))
                                                    (Tropic.Step.of_zero q4 q5 true q2)
                                                  let q8 := Tropic.Step.one q4
                                                  have q9 := Tropic.Step.cmp_link q4 (Scale.v StageSize.floorG) q5 q8 (@And.right _ _ (@SlackS_cmp _)) q7
                                                  let q10 := Ej 0
                                                  let q11 := Tropic.Step.cost q4 (Scale.v StageSize.floorG)
                                                  let q12 := Tropic.Step.cost q4 (Scale.v (EjS 17))
                                                  let q13 := Slack 0
                                                  let q14 := Tropic.Op.sub q4 q5 q13
                                                  have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q16 := Q 510000000
                                                  let q17 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q8) (Tropic.fork q4 2 (fun h =>
                                                                                     Scale.v StageSize.floorG) fun h => q12)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (EjS 17)) fun h => q13) (Tropic.fork q4 6 (fun h =>
                                                                                     Tropic.Step.cost q4 q10) (Tropic.fork q4 7 (fun h => q10) fun h => q14)))) (Tropic.fork q4 12 (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Ej 17)
                                                    fun h => q5) (Tropic.fork q4 11 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v StageSize.floorG))) (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17)))
                                                    fun h => Tropic.Op.sub q4 q13 q16) (Tropic.fork q4 15 (fun h => q16) (Tropic.fork q4 16 (fun h => Tropic.Op.sub q4 q10 q16) fun h => Tropic.Step.cost q4 q5)))) }
                                                  have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl)
                                                  have q19 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 q5 q10) _ q18
                                                  have q20 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q17 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q4 _ q5 q10 (@Tropic.Mag.rootMark q4 _))
                                                  have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q17 8 q14 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 5 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 10 q5 15 rfl rfl)
                                                    (Tropic.Op.subRow q4 q5 q13)
                                                  have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 14 _ 15 rfl rfl) q16 _ (@Tropic.spot_intro q4 q17 15 q16 15 rfl rfl) q13 _
                                                    (Tropic.spot_intro q4 q17 5 q13 15 rfl rfl) (@Tropic.Op.subRow q4 q13 q16)) _ (@Tropic.Lin.rzNeg q4 q17 _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 16 _ 15 rfl rfl) q16 _
                                                    (@Tropic.spot_intro q4 q17 15 q16 15 rfl rfl) q10 _ (Tropic.spot_intro q4 q17 7 q10 15 rfl rfl) (@Tropic.Op.subRow q4 q10 q16)))
                                                  have q24 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
                                                  have q27 := fun (q25 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _))
                                                    (Tropic.Step.sign_cover _ _ q25)
                                                  have q28 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q17 10 q5 15 rfl rfl) (Classical.byContradiction q27)
                                                  have q29 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.spot (Nat.pow 15 10)) q28
                                                  have q30 := And.right (And.right (And.right (Slack_growth 0)))
                                                  have q31 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q13 q16)) (Tropic.Op.eqSub q4 q13 q16) q30
                                                  have q32 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q17 14 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ true q31)
                                                  have q34 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q10 q16)) (Tropic.Op.eqSub q4 q10 q16) (And.left (And.right (Ej_trigger 0)))
                                                  have q35 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q17 16 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q34)
                                                  let q40 := Tropic.Step.two q4
                                                  have q42 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q17 17 _ 15 rfl rfl) (Tropic.Mag.rootMark q4 q5)
                                                  have q43 := Tropic.Mag.ofUnit _ _ q5 _ q18
                                                  have q44 := @Nat.le_of_ble_eq_true (Nat.succ 0) 600000000 rfl
                                                  have q45 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q13 q8) (@Iff.refl _) (Slack_gap q44)
                                                  have q49 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
                                                  have q51 := fun (q41 : Tropic.Cmp q4 q40 q13 q5) => have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 5 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 10 q5 15 rfl rfl) q41
                                                    (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.twoMark q4 q5) :); have q47 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q17 q5 q40 q5 _ (Tropic.spot_intro q4 q17 10 q5 15 rfl rfl) _ _
                                                    (@Tropic.spot_intro q4 q17 17 _ 15 rfl rfl) (@Tropic.Step.cost_lb q4 q5) q7 (@Tropic.Mag.twoMark q4 q5)) _ q46 :); have q48 := (Tropic.Mag.plus _ _ _ _
                                                    (Tropic.Mag.plus _ _ _ _ q43 _ q42) _ q47 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) _ _
                                                    (Tropic.spot_intro q4 q17 5 q13 15 rfl rfl) q45 q9 _ q48 q49 :); (Tropic.Mag.finish _ _ q50 :)
                                                  have q52 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q17 10 q5 15 rfl rfl) q51
                                                  have q57 := fun (q39 : ¬Tropic.Cmp q4 q40 q13 q14) => have q53 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q17 8 q14 15 rfl rfl) q39 :);
                                                    have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q52 (Tropic.Pack.spot (Nat.pow 15 8)) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _
                                                    (@Tropic.Lin.ofZero q4 q17 _ q13 _ (@Tropic.Lin.rzNeg q4 q17 _ q22)) _ q54 :);
                                                    (Tropic.Lin.finish q4 q17 true q13 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q4 q17 5 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.spot (Nat.pow 15 8)))) q55 0 (@Tropic.checked q4 q17 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q13) (@And.left _ _
                                                    (Slack_growth 0))) :)
                                                  have q58 := And.left (And.right (And.right (Slack_growth 600000000)))
                                                  have q59 := @Iff.mp _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 q5 q13) q58
                                                  have q61 := fun (q38 : Tropic.Good q4 true false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Step.sign_zero _ _ q38 q59)
                                                  have q63 := fun (q21 : ¬Tropic.Promo q4 true q14 q10) => have q33 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 7 q10 15 rfl rfl) q21 :);
                                                    have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q33 (Tropic.Pack.spot (Nat.pow 15 16)) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q32 _ q36 :); (Tropic.Lin.finish q4 q17 true q14 false (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q4 q17 8 q14 15 rfl rfl)
                                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                           (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))
                                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot
                                                                                                                           (Nat.pow 15 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Pack.swap
                                                                                                                           (Tropic.Pack.spot (Nat.pow 15 7))))))) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                           (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))
                                                                                                                           (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q37) 0
                                                                                                                           (@Tropic.checked q4 q17 _ 15 rfl rfl) q61 :)
                                                  have q64 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63)
                                                  have q65 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q45)
                                                  have q66 := Tropic.spot_intro q4 q17 6 (Tropic.Step.cost q4 q10) 15 rfl rfl
                                                  have q67 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 q10)
                                                  have q68 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q17 7 q10 15 rfl rfl) _ _ q66 (Tropic.Step.cost_lb q4 q10) (Tropic.Step.cmp_link _ q40 _ _ q64 q65) q67
                                                  have q69 := Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.plus q4 q17 _ _ (@Tropic.Mag.weak q4 q17 _ q40 q14 _ (Tropic.spot_intro q4 q17 8 q14 15 rfl rfl) q10 _
                                                    (Tropic.spot_intro q4 q17 7 q10 15 rfl rfl) q64 q65 q67) _ (@Tropic.Mag.weak q4 q17 _ q40 q13 _ (Tropic.spot_intro q4 q17 5 q13 15 rfl rfl) q14 _
                                                    (Tropic.spot_intro q4 q17 8 q14 15 rfl rfl) (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q45) q67))
                                                  have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q19 _ q20) _ q69
                                                  have q71 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))))) 15 rfl rfl
                                                  have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 5 q13 15 rfl rfl) q45 q9 _ q70 q71
                                                  have q73 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                                                  have q74 := @Iff.mp _ (¬Tropic.Cmp q4 q10 (Ej 17) q8) (@Iff.refl _) q73
                                                  have q75 := Tropic.spot_intro q4 q17 4 (Scale.v (EjS 17)) 15 rfl rfl
                                                  have q79 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 q17 _ (@Tropic.Lin.rscale q4 q17 _ _ (@Tropic.spot_intro q4 q17 11 _ 15 rfl rfl) q8 _
                                                    (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 13 _ 15 rfl rfl) _ _ q75 _ _
                                                    (@Tropic.spot_intro q4 q17 11 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                  have q80 := Tropic.spot_intro q4 q17 13 (Tropic.Op.sub q4 2 (Scale.v (EjS 17))) 15 rfl rfl
                                                  have q81 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
                                                  have q84 := fun (q78 : ¬Tropic.Promo q4 true q8 (Scale.v (EjS 17))) => have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))
                                                    (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q75 q78) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q80 q81) :);
                                                    (Tropic.Lin.finish q4 q17 true q8 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                       (Tropic.Pack.spot (Nat.pow 15 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13))
                                                       (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q82) 1 (@Tropic.checked q4 q17 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                  have q85 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84)
                                                  have q86 := Tropic.spot_intro q4 q17 2 (Scale.v StageSize.floorG) 15 rfl rfl
                                                  have q88 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ q18)
                                                  have q91 := fun (q89 : Tropic.Good q4 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q89)
                                                  have q96 := fun (q87 : Tropic.Cmp q4 q40 q11 q8) => have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q11 15 rfl rfl) _ _
                                                    (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) q87 q91 (Tropic.Mag.twoMark q4 (Q 509999999)) :); have q93 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q11 15 rfl rfl) _
                                                    (Tropic.Mag.plus _ _ _ _ q88 _ q92) (@Tropic.checked q4 q17 _ 15 rfl rfl) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 10 q5 15 rfl rfl) _ _
                                                    (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q7 q93 :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) _ _
                                                    (Tropic.spot_intro q4 q17 10 q5 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (And.right (Slack_growth 600000000)))) q9 _ q94 (@Tropic.checked q4 q17 _ 15 rfl rfl) :);
                                                    (Tropic.Mag.finish _ _ q95 :)
                                                  have q97 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q17 0 q11 15 rfl rfl) _ _ q86 (Tropic.Step.cost_ub _ _ q96) q91 q67
                                                  have q99 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 q17 _ (@Tropic.Lin.rscale q4 q17 _ _ (@Tropic.spot_intro q4 q17 11 _ 15 rfl rfl) q8 _
                                                    (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q17 _ _ (@Tropic.spot_intro q4 q17 12 _ 15 rfl rfl) _ _ q86 _ _
                                                    (@Tropic.spot_intro q4 q17 11 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                  have q100 := Tropic.spot_intro q4 q17 12 (Tropic.Op.sub q4 2 (Scale.v StageSize.floorG)) 15 rfl rfl
                                                  have q101 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v StageSize.floorG))) (Tropic.Op.leSub q4 2 (Scale.v StageSize.floorG)) (Scale.two_le (SlackS 600000000))
                                                  have q104 := fun (q98 : ¬Tropic.Promo q4 true q8 (Scale.v StageSize.floorG)) => have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                                    (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q86 q98) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q100 q101) :);
                                                    (Tropic.Lin.finish q4 q17 true q8 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                       (Tropic.Pack.spot (Nat.pow 15 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12))
                                                       (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 15 12))))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q102) 1 (@Tropic.checked q4 q17 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                  have q105 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q104)
                                                  have q106 := Tropic.Mag.weak _ _ _ _ _ _ q86 _ _ (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q40 _ _ q105 q9)
                                                    (@Tropic.Mag.leftMark q4 _ q5 q10 (@Tropic.Mag.rootMark q4 _))
                                                  have q107 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q17 _ _ (@Tropic.Mag.negUnit q4 q17 _ q18)) _ (Tropic.Mag.plus _ _ _ _ q97 _ q106)
                                                  have q108 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q11 15 rfl rfl) _ q107 (@Tropic.checked q4 q17 _ 15 rfl rfl)
                                                  have q111 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q18)
                                                  have q114 := fun (q112 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q112)
                                                  have q119 := fun (q110 : Tropic.Cmp q4 q40 q12 q8) => have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 3 q12 15 rfl rfl) _ _
                                                    (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) q110 q114 (Tropic.Mag.twoMark q4 q10) :); have q116 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q17 3 q12 15 rfl rfl) _
                                                    (Tropic.Mag.plus _ _ _ _ q111 _ q115) (@Tropic.checked q4 q17 _ 15 rfl rfl) :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 9 (Ej 17) 15 rfl rfl) _ _
                                                    (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q74) q116 :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 9 (Ej 17) 15 rfl rfl) q74 q9 _ q117 (@Tropic.checked q4 q17 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :)
                                                  have q120 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q17 3 q12 15 rfl rfl) _ _ q75 (Tropic.Step.cost_ub _ _ q119) q114 q67
                                                  have q124 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) 15 rfl rfl
                                                  have q127 := fun (q1 : ¬StageSize.floorG < EjS 17) => have q77 := (fun (q76 : ¬Tropic.Cmp q4 (Scale.v StageSize.floorG) (Scale.v (EjS 17)) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q76) :);
                                                    have q109 := (Tropic.Mag.weak _ _ _ _ _ _ q75 _ _ (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) (Classical.byContradiction q77) (Tropic.Step.cmp_link _ q40 _ _ q85 q9) q108 :);
                                                    have q121 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q17 _ _ (@Tropic.Mag.negUnit q4 q17 _ q18)) _ (Tropic.Mag.plus _ _ _ _ q109 _ q120) :);
                                                    have q122 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q17 3 q12 15 rfl rfl) _ q121 (@Tropic.checked q4 q17 _ 15 rfl rfl) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _
                                                    (Tropic.spot_intro q4 q17 9 (Ej 17) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q74) q122 :);
                                                    have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q17 9 (Ej 17) 15 rfl rfl) q74 q9 _ q123 q124 :);
                                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q125) :)
                                                  exact Classical.byContradiction q127)
  thin := by change Oracle.Thin (EjS 17).v; (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := Scale.v (EjS 17)
                                             have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                             let q6 := Tropic.Step.one q5
                                             have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 17) q6) (@Iff.refl _) q3
                                             have q8 := Tropic.Step.cmp_link q5 q2 (Ej 17) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                             let q9 := Cloud 1
                                             have q10 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 510000001) (Q 1000000000000)) q9) (Ej 17))
                                             have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                             let q12 := Tropic.Step.cost q5 q2
                                             have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have q14 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 3
                                                                                   (fun h => Q 1000000000000) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                               Tropic.Step.cost q5 q9) (Tropic.fork q5 7 (fun h => Oracle.ceiling) fun h => Q 510000001)) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 510000001)) (Tropic.fork q5 10 (fun h => 2)
                                               fun h => Tropic.Op.sub q5 2 q2))) }) 4 (Tropic.Step.cost q5 (Q 1000000000000)) 11 rfl rfl
                                             have q15 := Tropic.Mag.marked _ _ _ _ _ q14 (Tropic.Mag.rightMark _ _ _ _ q11)
                                             have q16 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 1000000000000 rfl
                                             have q17 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 510000001) (Q 1000000000000) q6) (@Iff.refl _) (Q_gap q16)
                                             let q18 := Tropic.Step.two q5
                                             have q19 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 3
                                                                                   (fun h => Q 1000000000000) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                               Tropic.Step.cost q5 q9) (Tropic.fork q5 7 (fun h => Oracle.ceiling) fun h => Q 510000001)) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 510000001)) (Tropic.fork q5 10 (fun h => 2)
                                               fun h => Tropic.Op.sub q5 2 q2))) }) 3 (Q 1000000000000) 11 rfl rfl
                                             have q20 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 510000001) (Q 1000000000000)) q9) (Ej 17))
                                             have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q14 (Tropic.Step.cost_lb q5 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q17) q20
                                             have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q15 _ q21)
                                             have q23 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 3
                                                                                   (fun h => Q 1000000000000) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                               Tropic.Step.cost q5 q9) (Tropic.fork q5 7 (fun h => Oracle.ceiling) fun h => Q 510000001)) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 510000001)) (Tropic.fork q5 10 (fun h => 2)
                                               fun h => Tropic.Op.sub q5 2 q2))) }) 1 q6 11 rfl rfl
                                             have q24 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 3 (fun h =>
                                                                                Q 1000000000000) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                               Tropic.Step.cost q5 q9) (Tropic.fork q5 7 (fun h => Oracle.ceiling) fun h => Q 510000001)) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 510000001)) (Tropic.fork q5 10 (fun h => 2)
                                               fun h => Tropic.Op.sub q5 2 q2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 11 3))))))) 11 rfl rfl
                                             have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q19 q17 q8 _ q22 q24
                                             have q26 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 1000000000000) q9 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Cloud_growth _)))
                                             have q29 := fun (q27 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q9) (@And.left _ _ (@Cloud_growth _))
                                               (Tropic.Step.of_zero q5 q9 true q27)
                                             have q30 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 3
                                                                                   (fun h => Q 1000000000000) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                               Tropic.Step.cost q5 q9) (Tropic.fork q5 7 (fun h => Oracle.ceiling) fun h => Q 510000001)) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 510000001)) (Tropic.fork q5 10 (fun h => 2)
                                               fun h => Tropic.Op.sub q5 2 q2))) }) 5 q9 11 rfl rfl
                                             have q31 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 3
                                                                                   (fun h => Q 1000000000000) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                               Tropic.Step.cost q5 q9) (Tropic.fork q5 7 (fun h => Oracle.ceiling) fun h => Q 510000001)) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 510000001)) (Tropic.fork q5 10 (fun h => 2)
                                               fun h => Tropic.Op.sub q5 2 q2))) }) 6 (Tropic.Step.cost q5 q9) 11 rfl rfl
                                             have q32 := Tropic.Mag.weak _ _ _ q18 _ _ q30 _ _ q31 (Tropic.Step.cost_lb q5 q9) q29 q20
                                             have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q9 _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q9 (Tropic.Mag.leftMark _ _ _ _ q10))) _ q32
                                             have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q23)) _ q33
                                             have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (@Tropic.spot_intro q5 _ 5 q9 11 rfl rfl) q26 q8 _ q34 (@Tropic.checked q5 _ _ 11 rfl rfl)
                                             have q38 := @Iff.mp _ (¬Tropic.Cmp q5 q9 Oracle.ceiling q6) (@Iff.refl _) cloud_thin
                                             have q42 := fun (q40 : Tropic.Cmp q5 q18 Oracle.ceiling q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 _ q9 q9 q6 _ q23 _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) q38 q8 _
                                               (@Tropic.Mag.weak q5 _ q9 q18 _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) q6 _ q23 q40 (Tropic.Step.cmp_z _ _ _ _ q38) (@Tropic.Mag.twoMark q5 q9)) (@Tropic.checked q5 _ _ 11 rfl rfl))
                                             have q45 := fun (q43 : Tropic.Good q5 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q43)
                                             have q52 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 3
                                                                                   (fun h => Q 1000000000000) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                               Tropic.Step.cost q5 q9) (Tropic.fork q5 7 (fun h => Oracle.ceiling) fun h => Q 510000001)) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 510000001)) (Tropic.fork q5 10 (fun h => 2)
                                               fun h => Tropic.Op.sub q5 2 q2))) }) 0 q12 11 rfl rfl
                                             have q53 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 3
                                                                                   (fun h => Q 1000000000000) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                               Tropic.Step.cost q5 q9) (Tropic.fork q5 7 (fun h => Oracle.ceiling) fun h => Q 510000001)) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 510000001)) (Tropic.fork q5 10 (fun h => 2)
                                               fun h => Tropic.Op.sub q5 2 q2))) }) 2 q2 11 rfl rfl
                                             have q56 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 10 _ 11 rfl rfl) q6 _ q23 1 2 (@Tropic.Op.castRow q5 2)) _
                                               (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 11 _ 11 rfl rfl) q2 _ q53 _ _ (@Tropic.spot_intro q5 _ 10 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                             have q57 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 3
                                                                                   (fun h => Q 1000000000000) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                               Tropic.Step.cost q5 q9) (Tropic.fork q5 7 (fun h => Oracle.ceiling) fun h => Q 510000001)) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 510000001)) (Tropic.fork q5 10 (fun h => 2)
                                               fun h => Tropic.Op.sub q5 2 q2))) }) 11 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
                                             have q58 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (EjS 17))
                                             have q61 := fun (q55 : ¬Tropic.Promo q5 true q6 q2) => have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q53 q55)
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q57 q58) :);
                                               (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 3 (fun h =>
                                                                          Q 1000000000000) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                                  Tropic.Step.cost q5 q9) (Tropic.fork q5 7 (fun h => Oracle.ceiling) fun h => Q 510000001)) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 510000001)) (Tropic.fork q5 10 (fun h => 2)
                                                  fun h => Tropic.Op.sub q5 2 q2))) }) true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 11 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot
                                                  (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11 11))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q59) 1 (@Tropic.checked q5 _ _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                             have q62 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61)
                                             have q63 := Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ q23 (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q18 _ _ q62 q8) (@Tropic.Mag.rightMark q5 _ _ _ q10)
                                             have q69 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 17) (Q 510000001) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
                                             have q70 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
                                             have q71 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 510000000) (Q 510000001) q6) (@Iff.refl _) (Q_gap q70)
                                             have q72 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 3
                                                                                   (fun h => Q 1000000000000) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                               Tropic.Step.cost q5 q9) (Tropic.fork q5 7 (fun h => Oracle.ceiling) fun h => Q 510000001)) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 510000001)) (Tropic.fork q5 10 (fun h => 2)
                                               fun h => Tropic.Op.sub q5 2 q2))) }) 8 (Q 510000001) 11 rfl rfl
                                             have q73 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 3
                                                                                   (fun h => Q 1000000000000) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                               Tropic.Step.cost q5 q9) (Tropic.fork q5 7 (fun h => Oracle.ceiling) fun h => Q 510000001)) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 510000001)) (Tropic.fork q5 10 (fun h => 2)
                                               fun h => Tropic.Op.sub q5 2 q2))) }) 9 (Tropic.Step.cost q5 (Q 510000001)) 11 rfl rfl
                                             have q74 := Tropic.Mag.weak _ _ _ q18 _ _ q72 _ _ q73 (Tropic.Step.cost_lb q5 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q71) q20
                                             have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ q11)) _ q74
                                             have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q23)) _ q75
                                             have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) q69 q8 _ q76 (@Tropic.checked q5 _ _ 11 rfl rfl)
                                             have q79 := fun (q1 : ¬Oracle.Thin q2) => have q37 := (fun (q36 : ¬Tropic.Cmp q5 q2 Oracle.ceiling q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q51 := (fun
                                               (q39 : Tropic.Cmp q5 q18 q12 q6) => have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q12 11 rfl rfl) _ _ q23 q39 q45 (Tropic.Mag.rootMark q5 q18) :);
                                               have q47 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q18 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q23))) _ q46 :); have q48 := (Tropic.Mag.forceMark _ _ _ _ _
                                               (@Tropic.spot_intro q5 _ 0 q12 11 rfl rfl) _ q47 (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) _ _ q23
                                               (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) q48 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) q42 q8 _ q49
                                               (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q54 := (Tropic.Mag.weak _ _ _ q18 _ _ q52 _ _ q53 (Tropic.Step.cost_ub _ _ q51) q45 q20 :);
                                               have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q23))) _ (Tropic.Mag.plus _ _ _ _ q54 _ q63) :);
                                               have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q12 11 rfl rfl) _ q64 (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) _ _ q23 (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) q65 :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _
                                               (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) cloud_thin) q8 _ q66 (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q68 := (Tropic.Mag.joinOut _ _ _ _
                                               (Tropic.Mag.joinOut _ _ _ _ q25 q35) q67 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q77) :)
                                             exact Classical.byContradiction q79)
  low := low_slack (by decide)
  compiler := z.pairing .mid
  room := z.room
  S := d.t.N
  menu := d.menu
  legal_menu := d.legal_menu
  range _ := ⟨d.low _,d.high _⟩

/-- Good cuts in rebased system. -/
lemma good_menu (h : r.Sound) (i) : GoodCut (d.cuts r) (d.axis r) (d.menu i) :=
  h.cuts d.grid (z.extend_radix (d.sync i)) (d.low _) (d.high _)

/-- Price guarantee of rebasing. -/
lemma meshSale (h : r.Sound) : MeshSale (d.cuts r) z.sheet :=
  h.price z.ready.watered d.mint

end Hit
end Roost
end OAI.NumberTheory.EllipticRank.Desk
