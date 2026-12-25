-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Souvenirs
public import OAI.NumberTheory.EllipticRank.Flux.Request

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA HX ScaleSeq Growth
open FQ Flux Performance
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  Performance.padWire Performance.rawWire

namespace Playhouse
variable (z : Playhouse)

instance regime : Regime (z.input .high) where
  high := le_rfl
  discount := (z.coin .high).1.ge
  lip_bound := by rw [(z.coin .high).2]; (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := fun (q1 : ¬Scale.Mod (EjS 16) (Ej 16)) => q1 (@And.right _ _ (@EjS_cmp _))
                                          exact Classical.byContradiction q2)
  roll := by
    rw [EjN,← z.bits]
    (suffices q0 : ∀ (P : Production), @Eq ℕ (Nat.card (Production.frame P).roll.Ω) (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@HAdd.hAdd ℕ ℕ ℕ _ P.bits (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := Input.Ω (input z View.high)
        let q13 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p
        have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → Production) (q16 : Rep q14 z.p q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q15
          (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.bits) _ (fixed ℕ) _ q17 (@Transfer.tr_std q14 Type ℕ) :); (Transfer.doneBase q14 _ q18 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Production) q19 :)
        have q22 := Transfer.doneClose _ _ q21
        let q23 := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => ρ.2.bits) q13 (fixed ℕ) q22
        let q24 := q23 + 1
        have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q35 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((showing z View.high).p) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((showing z View.high).p)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z View.high).f) _ (fun i => Production.frame (q2
          (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _
          (fun i => (Production.frame (q2 (q4.run i))).roll.Ω) (@Transfer.Prog.models_empty q4.stage) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q6) _ q11 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℕ (Nat.cast 2)) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
          (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i => (q2 (q4.run i)).bits) (@Transfer.Prog.models_empty q4.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q26) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q27 (@Transfer.tr_std q4.stage ℕ 1) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat q23 1) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => (q2 (q4.run i)).bits + 1) q25 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q24) _ q30 :); have q33 := (fun (q32 : ShelfModel.Sample) => q0 (q2 (q4.run q32)) :); have q34 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hcard q6) _ _ _ q12 q31) q33 :);
          (Transfer.doneBase q4.stage _ q34 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q37 :)
        exact Transfer.doneClose _ _ q39); intro P)
    rw [Nat.card_eq_fintype_card]
    exact Inv.Roll.card_dyadic _
  age := by
    change _ ≼ logHorizonCore
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Hy ℝ) := hnatCast (SlackN 680000000)
     have q4 := of_decide_eq_true (@id (decide (0 < 680000000) = true) rfl)
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Slack 680000000
     let q8 := Tropic.Step.one q6
     have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 logHorizonCore q8) (@Iff.refl _) (Slack_horizon_gap q4)
     have q12 := fun (q10 : Tropic.Good q6 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
     have q13 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => logHorizonCore) fun h => q3)) (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 4
       (fun h => q7) fun h => Tropic.Op.sub q6 q3 q7)) }) 0 q8 11 rfl rfl
     have q14 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.ofOne _ _ _ q13)
     let q15 := Tropic.Step.two q6
     have q16 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => logHorizonCore) fun h => q3)) (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 4
       (fun h => q7) fun h => Tropic.Op.sub q6 q3 q7)) }) 1 logHorizonCore 11 rfl rfl
     have q17 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => logHorizonCore) fun h => q3)) (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 4
       (fun h => q7) fun h => Tropic.Op.sub q6 q3 q7)) }) 2 q3 11 rfl rfl
     have q21 := fun (q19 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q6 q7 true q19)
     have q22 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => logHorizonCore) fun h => q3)) (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 4
       (fun h => q7) fun h => Tropic.Op.sub q6 q3 q7)) }) 4 q7 11 rfl rfl
     have q23 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => logHorizonCore) fun h => q3)) (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 4
       (fun h => q7) fun h => Tropic.Op.sub q6 q3 q7)) }) 3 (Tropic.Step.cost q6 q7) 11 rfl rfl
     have q24 := Tropic.Mag.weak _ _ _ q15 _ _ q22 _ _ q23 (Tropic.Step.cost_lb q6 q7) q21 (Tropic.Mag.twoMark q6 q7)
     have q26 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => logHorizonCore) fun h => q3)) (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 4
       (fun h => q7) fun h => Tropic.Op.sub q6 q3 q7)) }) 5 (Tropic.Op.sub q6 q3 q7) 11 rfl rfl
     have q27 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 q7) (@SlackN_cast _))
     have q39 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => logHorizonCore) fun h => q3)) (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 4
       (fun h => q7) fun h => Tropic.Op.sub q6 q3 q7)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))))) 11 rfl rfl
     have q41 := fun (q1 : ¬Grow 2 q3 logHorizonCore) => have q18 := (Tropic.Mag.strong _ _ q7 q15 _ _ q16 _ _ q17 q1 (Tropic.Step.cmp_z _ _ _ _ q9) :); have q33 := (fun (q30 : Tropic.Good q6 true true q3) =>
       have q31 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (SlackN 680000000)) q30 :); (Tropic.Step.cmp_z q6 q15 q3 logHorizonCore q1 q31 :) :); have q35 := (fun (q25 : ¬Tropic.Cmp q6 q15 q3 q7) => have q28 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q26 q27) :);
       have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) q7 _ q22 q3 _ q17 (@Tropic.Op.subRow q6 q3 q7))) _ q28 :); (Tropic.Lin.finish q6
       ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => logHorizonCore) fun h => q3)) (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 4 (fun h => q7) fun h =>
       Tropic.Op.sub q6 q3 q7)) }) true q3 true (Tropic.Pack.spot (Nat.pow 11 2)) q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q29 0 (@Tropic.checked q6 _ _ 11 rfl rfl) q33 :) :);
       have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q22 (Classical.byContradiction q35) (Tropic.Step.cmp_z q6 q15 q3 logHorizonCore q1) (Tropic.Mag.twoMark q6 q7) :); have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q7 q7 _
       (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) (@Tropic.Mag.rootMark q6 q7)) _ (Tropic.Mag.plus _ _ _ _ q24 _ q36) :); have q38 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q14 _ q18) _ q37 :);
       have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q16 q9 q12 _ q38 q39 :); (Tropic.Mag.finish _ _ q40 :)
     exact Classical.byContradiction q41)

instance rollSmall : (z.input .high).G.Small (z.input .high).Ω where
  finite := by (suffices q0 : ∀ (P : Production), Finite (Production.frame P).roll.Ω from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q16 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
                     have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((showing z View.high).p) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                     have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((showing z View.high).p)) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z View.high).f) _ (fun i =>
                     Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                     (GermKit.U.standard Type) _ (Input.Ω (input z View.high)) _ (fun i => (Production.frame (q2 (q4.run i))).roll.Ω) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                     Finite ρ.2) _ _ q10 :); have q12 := (Transfer.tr_fact (IsHFinite (Input.Ω (input z View.high))) _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2 (q4.run q13)) :); (Transfer.doneBase q4.stage _
                     (Transfer.finish _ _ q12 q14) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q18 :)
                   exact Transfer.doneClose _ _ q20); intro P); exact inferInstance
  mod := by rw [Regime.roll]; (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (Hy ℝ) := hnatCast (EjN 30)
                               have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 30) 50 rfl)
                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                               let q6 := Tropic.Step.one q5
                               have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 30) (Ej 50) q6) (@Iff.refl _) q3
                               let q8 := Scale.v (EjS 50)
                               have q9 := Tropic.Step.cmp_link q5 q8 (Ej 50) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                               let q10 := Scale.v (input z View.high).G
                               let q12 := Tropic.Step.cost q5 q8
                               have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q14 := Tropic.Op.sub q5 2 q10
                               let q15 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => Tropic.Step.cost q5 q10) fun h => q10)) (Tropic.fork q5 4
                                                                  (Tropic.fork q5 3 (fun h => q8) fun h => q14) (Tropic.fork q5 5 (fun h => q6) fun h => Ej 50))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q2) (Tropic.fork q5 8 (fun h =>
                                 Tropic.Step.cost q5 (Ej 30)) fun h => Ej 30)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => 2) fun h => Tropic.Op.sub q5 q10 q8) (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 2 q8) fun h =>
                                 Tropic.Op.sub q5 q2 (Ej 30)))) }
                               have q16 := Tropic.spot_intro q5 q15 11 (Tropic.Op.sub q5 q10 q8) 15 rfl rfl
                               have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) (Tropic.Op.subRow q5 q10 q8)
                               have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q15 12 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) (Tropic.Op.subRow q5 2 q8)
                               have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                               have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 10 _ 15 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 5 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ q19
                               have q23 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q10 q8) rfl)
                               have q24 := Tropic.spot_intro q5 q15 12 (Tropic.Op.sub q5 2 q8) 15 rfl rfl
                               have q25 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q8)) (Tropic.Op.leSub q5 2 q8) (Scale.two_le (EjS 50))
                               have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q16 q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))
                                 (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q24 q25)
                               have q28 := fun (q11 : ¬Tropic.Promo q5 true q6 q10) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) q11 :); have q22 := (Tropic.Lin.plus _ _ _ _ _
                                 (Tropic.Lin.ofZero _ _ true q6 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q21 :);
                                 (Tropic.Lin.finish q5 q15 true q6 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro q5 _ 5 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot
                                    (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 15 12))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q26) 1 (@Tropic.checked q5 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                               have q29 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q28)
                               let q30 := Tropic.Step.two q5
                               have q31 := Tropic.spot_intro q5 q15 1 (Tropic.Step.cost q5 q10) 15 rfl rfl
                               have q32 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Ej 30) q10)
                               have q33 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_link _ q30 _ _ q29 q9) q32
                               have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 1 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q33
                               have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl)
                               have q37 := Tropic.Mag.ofUnit _ _ (Ej 30) _ (Tropic.Mag.negUnit _ _ _ q36)
                               have q40 := fun (q38 : Tropic.Good q5 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
                               have q45 := fun (q35 : Tropic.Cmp q5 q30 q12 q6) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) q35 q40
                                 (Tropic.Mag.twoMark q5 (Ej 30)) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q37 _ q41) (@Tropic.checked q5 q15 _ 15 rfl rfl) :);
                                 have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7) q42 :);
                                 have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 (Ej 50) 15 rfl rfl) q7 q9 _ q43 (@Tropic.checked q5 q15 _ 15 rfl rfl) :);
                                 (Tropic.Mag.finish _ _ q44 :)
                               have q46 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) (Tropic.Step.cost_ub _ _ q45) q40 q32
                               have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) _ _
                                 (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) (@Tropic.Op.subRow q5 _ q10))) _ (Tropic.Lin.rzNeg _ _ _ q17)
                               have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) 1 2
                                 (@Tropic.Op.castRow q5 2))) _ q48
                               have q51 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) (Tropic.Step.cost_ub _ _ q45) q40 (Tropic.Mag.twoMark q5 (Ej 30))
                               have q53 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) 1 2
                                 (@Tropic.Op.castRow q5 2)) _ q18)
                               have q57 := fun (q52 : ¬Tropic.Promo q5 true q6 q8) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) q52 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 15 3))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q24 q25) :);
                                 (Tropic.Lin.finish q5 q15 true q6 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))))
                                    (Tropic.Lin.plus _ _ _ _ _ q53 _ q55) 1 (@Tropic.checked q5 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                               have q58 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
                               have q64 := fun (q50 : Tropic.Cmp q5 q30 q8 q6) => have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) q50
                                 (Tropic.Step.cmp_link _ q30 _ _ q58 q9) (Tropic.Mag.twoMark q5 (Ej 30)) :); have q60 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q51 _ q59) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _
                                 (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ q60 (@Tropic.checked q5 q15 _ 15 rfl rfl) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 (Ej 50) 15 rfl rfl) _ _
                                 (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7) q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) _ _
                                 (Tropic.spot_intro q5 q15 6 (Ej 50) 15 rfl rfl) q7 q9 _ q62 (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
                               have q65 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) q64
                               have q66 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q65 2
                               have q67 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q49) _ q66
                               have q70 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q57)
                               have q72 := fun (q47 : ¬Tropic.Cmp q5 q30 q8 q14) => have q68 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) q47 :); have q69 := (Tropic.Lin.plus _ _ _ _
                                 (Tropic.Pack.spot (Nat.pow 15 4)) q68 (Tropic.Pack.spot (Nat.pow 15 11)) (@Tropic.Lin.ofGood q5 q15 _ q8 _ _ _ q16 q23) :);
                                 (Tropic.Lin.finish q5 q15 true q8 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) 2))
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q69) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q70 :)
                               have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_link _ q30 _ _ q58 q9) q32
                               have q75 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) 1 2
                                 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl)
                                 (@Tropic.Op.subRow q5 _ q10)))
                               have q78 := fun (q76 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q76)
                               have q79 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (Classical.byContradiction q78)
                               have q80 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q79 2
                               have q86 := fun (q83 : Tropic.Good q5 true false q14) => have q84 := (Tropic.Step.sign_zero _ _ q83 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q10) (@Scale.two_le _)) :);
                                 (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_link _ q30 _ _ q58 q9) q84 :)
                               have q88 := fun (q74 : ¬Tropic.Cmp q5 q30 q14 q10) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) q74 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ q80
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q81 :); (Tropic.Lin.finish q5 q15 true q14 false (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2)
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q82) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q86 :)
                               have q89 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_link _ q30 _ _ q58 q9)
                               have q90 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) (Classical.byContradiction q88) q89 q32
                               have q91 := Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q73 _ q90)
                               have q92 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q34 _ q91) (@Tropic.checked q5 q15 _ 15 rfl rfl)
                               have q93 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q7) q92
                               have q94 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) 15 rfl rfl
                               have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 (Ej 50) 15 rfl rfl) q7 q9 _ q93 q94
                               have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ q36) _ (@Tropic.Mag.marked q5 q15 _ _ _ (@Tropic.spot_intro q5 q15 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q10
                                 (@Tropic.Mag.rootMark q5 _)))
                               have q97 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 30 rfl)
                               have q98 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 30) q6) (@Iff.refl _) q97
                               have q99 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 9 (Ej 30) 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 (Ej 30)) (Tropic.Step.cmp_z _ _ _ _ q98) q32
                               have q102 := Tropic.spot_intro q5 q15 13 (Tropic.Op.sub q5 q2 (Ej 30)) 15 rfl rfl
                               have q103 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@EjN_cast _))
                               have q116 := fun (q1 : ¬Scale.Mod (input z View.high).G q2) => have q108 := (fun (q106 : Tropic.Good q5 true true q2) => have q107 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 30)) q106 :);
                                 (Tropic.Step.cmp_z q5 q10 q2 q6 q1 q107 :) :); have q110 := (fun (q100 : ¬Tropic.Promo q5 true q2 (Ej 30)) => have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 9
                                 (Ej 30) 15 rfl rfl) q100 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))
                                 (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q102 q103) :); have q105 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q2 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 13 _ 15 rfl rfl) _ _
                                 (Tropic.spot_intro q5 q15 9 (Ej 30) 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 7 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q104 :); (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot
                                 (Nat.pow 15 7)) (Tropic.spot_intro q5 q15 7 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) q105 0
                                 (@Tropic.checked q5 q15 _ 15 rfl rfl) q108 :) :); have q111 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q110) :); have q112 := (Tropic.Mag.weak _ _ _ q30 _ _
                                 (Tropic.spot_intro q5 q15 7 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 9 (Ej 30) 15 rfl rfl) q111 (Tropic.Step.cmp_z q5 q10 q2 q6 q1) q32 :); have q113 := (Tropic.Mag.plus _ _ _ _ q96 _
                                 (Tropic.Mag.plus _ _ _ _ q99 _ q112) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 q2 15 rfl rfl) q1 q9 _ q113
                                 (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q95 q114) :)
                               exact Classical.byContradiction q116)

abbrev pool : Pool (z.input .high) where
  book := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => (Production.frame (delta% ρ.2)).C.Key → Prop) (fun ρ => Production.eligible (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
    (fixed Production) Transfer.Prog.empty (delta% z.1)) (Flux.Book (input z View.high)) (by
              (set_option backward.isDefEq.respectTransparency false in
               have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((showing z View.high).p) _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                 have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((showing z View.high).p)) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z View.high).f) _ (fun i =>
                 Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.C.Key → Prop) _ _ q7 :); have q9 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Production) (fun ρ =>
                 (Production.frame ρ.2).C.Key → Prop) (fun ρ => Production.eligible ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Flux.Book (input z View.high)) (fun i =>
                 ⟨PUnit.unit, q2 i⟩) q4 q8 :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q10 :)
               exact Transfer.doneClose _ _ q12))
  rich := by (suffices q0 : ∀ (P : Production), Inv.Palette.Rich (Production.frame P).extra (Production.eligible P) from (by
                 set_option backward.isDefEq.respectTransparency false in
                 let q4 := fixed Production
                 let q18 := Flux.Book (input z View.high)
                 let q19 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
                 have q23 := fun (q10 : ShelfModel.Stage) => have q21 := (fun (q11 : ShelfModel.Sample → Production) (q12 : Rep q10 z.p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q11
                   (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((showing z View.high).p) _ q11 (@Transfer.Prog.models_empty q10) q12 :);
                   have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((showing z View.high).p)) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z View.high).f) _ (fun i =>
                   Production.frame (q11 i)) (@Transfer.Prog.models_empty q10) q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.C.Key → Prop) _ _ q16 :); have q20 := (@Transfer.Prog.fits q10 ((_ : PUnit.{1}) × Production)
                   (fun ρ => (Production.frame ρ.2).C.Key → Prop) (fun ρ => Production.eligible ρ.2) q19 q18 (fun i => ⟨PUnit.unit, q11 i⟩) q13 q17 :); (Transfer.doneBase q10 _ q20 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 2) Production) q21 :)
                 have q26 := Transfer.doneClose _ _ q23
                 have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q32 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
                   have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((showing z View.high).p) _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
                   have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((showing z View.high).p)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z View.high).f) _ (fun i =>
                   Production.frame (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q8 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
                   (Rep.reidx q3 q5) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.C.Key → Prop) q18 _ (Transfer.Prog.read
                   ((_ : PUnit.{1}) × Production) (fun ρ => (Production.frame ρ.2).C.Key → Prop) (fun ρ => Production.eligible ρ.2) q19 q18 q26) _ (fun i => Production.eligible (q2 (q5.run i))) q9 q25 :);
                   have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.Rich ρ.1.2.extra ρ.2) _ _ q27 :); have q30 := (fun (q29 : ShelfModel.Sample) => q0 (q2 (q5.run q29)) :); (Transfer.doneBase q5.stage _
                   (Transfer.finish _ _ q28 q30) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q34 :)
                 exact Transfer.doneClose _ _ q36); intro P); exact P.rich
  small := z.rollSmall

def paint (k : (z.showing .high).U) :
    z.pool.Paint (@Knobs.prod (z.input .high).knobs (z.rawWire .high) (z.rawWire .high)) where
  src := (z.showing .high).pairWire
  batch := (z.showing .high).note ((z.showing .high).mask k)
  trap := (z.showing .high).pairWire
  out := ((z.showing .high).pick 0).prod ((z.showing .high).pick 0)
  lock := 0
  fine := (z.showing .high).fine_note _
  allowed := by (suffices q0 : ∀ (P : Production) (k : P.U) (i : (Gate.Script.note (Program.script P.toProgram) (Production.shard P) (Gate.Script.Mark.mask (some k))).l.I), Production.eligible P ((Gate.Script.note
                   (Program.script P.toProgram) (Production.shard P) (Gate.Script.Mark.mask (some k))).l.slot i) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q4 := fixed Production
                    let q10 := showing z View.high
                    let q13 := input z View.high
                    let q15 := Performance.input q10
                    have q16 := instAiryShowingHigh z
                    let q17 := (padWire q10).val
                    let q25 := mask q10 k
                    have q42 := fun (q31 : ShelfModel.Stage) => have q40 := (fun (q32 : ShelfModel.Sample → Production) (q33 : Rep q31 z.p q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q32
                      (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q10.p _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                      (frameOf._proof_1 q10.p) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ q13.f _ (fun i => Production.frame (q32 i)) (@Transfer.Prog.models_empty q31) q36 :);
                      have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.C.Key → Prop) _ _ q37 :); have q39 := (@Transfer.Prog.fits q31 ((_ : PUnit.{1}) × Production) (fun ρ => (Production.frame ρ.2).C.Key → Prop) (fun ρ =>
                      Production.eligible ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (Flux.Book q13) (fun i => ⟨PUnit.unit, q32 i⟩) q34 q38 :); (Transfer.doneBase q31 _ q39 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 2) Production) q40 :)
                    have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q52 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2
                      (q5.run i)) => have q50 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → (q2 (q5.run (q7.run i))).U) (q9 : Rep q7.stage k q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q10.p _
                      (fun i => q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q10.p) _ q11 :);
                      have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ q13.f _ (fun i => Production.frame (q2 (q5.run (q7.run i)))) (@Transfer.Prog.models_empty q7.stage) q12 :);
                      have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q10.p _ (fun i => q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :);
                      have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 q10) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ q15.f _ (fun i => Production.frame (q2 (q5.run (q7.run i))))
                      (@Transfer.Prog.models_empty q7.stage) q12 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Gems.Shape ρ.2.g) (Input.shapes q15) _ q17 _ (fun i => Scenery.Stereo (q2 (q5.run (q7.run i))).toScenery
                      (Production.shard (q2 (q5.run (q7.run i))))) q20 q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Gems.Shape ρ.1.2.g) (Input.shapes q15) _ q17 _ (fun i => Scenery.Stereo (q2 (q5.run (q7.run i))).toScenery
                      (Production.shard (q2 (q5.run (q7.run i))))) q21 q19 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 q15 q17 q17) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                      Gems.Shape ρ.2.g) (Input.shapes q13) _ ((pairWire q10).val) _ (fun i => Gems.Shape.prod (Scenery.Stereo (q2 (q5.run (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i))))) (Scenery.Stereo (q2 (q5.run
                      (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i)))))) q14 q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.U) (U q10) _ k _ q8 q18 q9 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                      (mask._proof_1 q10 k) _ q26 :); have q28 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Script.Mark (Program.script ρ.2.toProgram)) (Mark q10)
                      (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q10.p) q25 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run i))⟩) (fun i => Gate.Script.Mark.mask (some (q8 i))) q18 q27 :);
                      have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@note._proof_1 _ q16 q25) _ q28 :); have q30 := (@Transfer.Prog.models_push q7.stage ((ρ : (_ : PUnit.{1}) × Frame) × Gems.Shape ρ.2.g) (fun ρ => Gems.Bundle ρ.1.2.C ρ.2)
                      (Input.Ore q13 (pairWire q10)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Gems.Shape ρ.2.g) (Input.shapes q13) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty q13.f)
                      (pairWire q10).val) (note q10 q25) (fun i => ⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q7.run i)))⟩, Gems.Shape.prod (Scenery.Stereo (q2 (q5.run (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i)))))
                      (Scenery.Stereo (q2 (q5.run (q7.run i))).toScenery (Production.shard (q2 (q5.run (q7.run i)))))⟩) (fun i => Gate.Script.note (Program.script (q2 (q5.run (q7.run i))).toProgram) (Production.shard (q2 (q5.run
                      (q7.run i)))) (Gate.Script.Mark.mask (some (q8 i)))) q24 q29 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage)
                      (Rep.reidx (Rep.reidx q3 q5) q7) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.C.Key → Prop) (Flux.Book q13) _
                      ((pool z).book) _ (fun i => Production.eligible (q2 (q5.run (q7.run i)))) q30 q44 :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : ρ.1.2.l.I), ρ.2 (ρ.1.2.l.slot i)) _ _ q45 :); have q48 := (fun
                      (q47 : ShelfModel.Sample) => q0 (q2 (q5.run (q7.run q47))) (q8 q47) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q46 q48) :) :); (Transfer.discharge _ _ (U q10) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) q50 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q52 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q54 :)
                    exact Transfer.doneClose _ _ q56); clear k; intro P k); intro; exact ⟨_,rfl⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_paint : Legal z.paint := by
  unfold paint; (set_option backward.isDefEq.respectTransparency false in
                 let q5 := showing z View.high
                 let q6 := U q5
                 let q8 := input z View.high
                 let q9 := Input.shapes q8
                 have q10 := @instAllLegalSubtype _ _ _ (instAllLegalEl q9) (fun a => Input.Active q8 a)
                 let q11 : (Input.Reg q8) := @Knobs.prod (Input.knobs q8) (rawWire z View.high) (rawWire z View.high)
                 have q13 := instAiryShowingHigh z
                 let q14 := pairWire q5
                 let q18 := fun (ρ : PUnit.{1}) => Production
                 let q19 := fixed Production
                 let q20 := q5.p
                 let q25 := fun (ρ : Sigma q18) => Gate.Script.Mark (Program.script ρ.2.toProgram)
                 let q28 := Knobs.Arr.prod (pick q5 0) (pick q5 0)
                 let q47 := Input.shapes (Performance.input q5)
                 let q48 := (padWire q5).val
                 have q49 := Input.pairShape._proof_1 (Performance.input q5) q48 q48
                 let q52 := fun (ρ : (_ : PUnit.{1}) × Frame) => Gems.Shape ρ.2.g
                 let q63 := fun (ρ : Sigma q52) => Gems.Bundle ρ.1.2.C ρ.2
                 let q64 := Input.Ore q8 q14
                 let q72 := Flux.Book q8
                 have q76 := fun (q66 : ShelfModel.Stage) => have q74 := (fun (q67 : ShelfModel.Sample → Production) (q68 : Rep q66 z.p q67) => have q69 := (Transfer.Prog.models_push _ q18 q19 _ z.p _ q67
                   (@Transfer.Prog.models_empty q66) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ q8.f _ (fun i => Production.frame (q67 i)) (@Transfer.Prog.models_empty q66)
                   (@Transfer.Prog.rep_read q66 _ _ _ _ _ (frameOf._proof_1 q20) _ (@Transfer.Prog.models_push q66 (PUnit.{1}) q18 q19 _ q20 _ q67 (@Transfer.Prog.models_empty q66) q68)) :); have q71 := (Transfer.Prog.rep_readType _
                   (fun ρ => ρ.2.C.Key → Prop) _ _ q70 :); have q73 := (@Transfer.Prog.fits q66 (Sigma q18) (fun ρ => (Production.frame ρ.2).C.Key → Prop) (fun ρ => Production.eligible ρ.2)
                   (Transfer.Prog.push PUnit.{1} q18 q19 Transfer.Prog.empty z.p) q72 (fun i => ⟨PUnit.unit, q67 i⟩) q69 q71 :); (Transfer.doneBase q66 _ q73 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 (Type 2) Production) q74 :)
                 let q79 := fun (ρ : Sigma q63) => ρ.1.1.2.C.Key → Prop
                 let q81 := fun (ρ : Sigma q79) => ∀ (i : ρ.1.2.l.I), ρ.2 (ρ.1.2.l.slot i)
                 have q100 := fun (q99 : NSA.Obj.El q6) => @fine_note _ q13 (mask q5 q99)
                 have q141 : (∀ (q101 : NSA.Obj.El q6), Transfer.Prog.readProp (Sigma q79) q81 (Transfer.Prog.push (Sigma q63) q79 q72 (Transfer.Prog.push (Sigma q52) q63 q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) q52 q9
                   (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty q8.f) q14.val) (note q5 (mask q5 q101))) (pool z).book)) := fun (q101 : NSA.Obj.El q6) => let q120 := (mask q5 q101 :); have q140 := (fun
                   (q102 : ShelfModel.Stage) => have q138 := (fun (q103 : ShelfModel.Sample → Production) (q104 : Rep q102 z.p q103) => have q136 := (fun (q105 : Reidx q102) (q106 : ∀ (i : ShelfModel.Sample), q103 (q105.run i) = q103
                   (q105.run i)) => have q134 : (∀ (q107 : Reidx q105.stage) (q108 : (i : ShelfModel.Sample) → ((fun i => q103 (q105.run i)) (q107.run i)).U), Rep q107.stage q101 q108 → Transfer.Need q107.stage ShelfModel.Stage.first
                                      (Transfer.Prog.readProp (Sigma q79) q81 (Transfer.Prog.push (Sigma q63) q79 q72 (Transfer.Prog.push (Sigma q52) q63 q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) q52 q9
                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty q8.f) q14.val) (note q5 q120)) (pool z).book))) := (fun (q107 : Reidx q105.stage)
                   (q108 : (i : ShelfModel.Sample) → ((fun i => q103 (q105.run i)) (q107.run i)).U) (q109 : Rep q107.stage q101 q108) => let q110 := (fun i => (fun i => q103 (q105.run i)) (q107.run i) :);
                   have q111 := (Transfer.Prog.models_push _ q18 q19 _ q20 _ q110 (@Transfer.Prog.models_empty q107.stage) (Rep.reidx (Rep.reidx q104 q105) q107) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
                   (frameOf._proof_1 q20) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ q8.f _ (fun i => Production.frame ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i))
                   (@Transfer.Prog.models_empty q107.stage) q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Performance.input q5).f) _ (fun i => Production.frame ((fun i => (fun i => q103 (q105.run i))
                   (q107.run i)) i)) (@Transfer.Prog.models_empty q107.stage) q112 :); have q115 := (Transfer.Prog.models_push _ q18 q19 _ q5.p _ q110 (@Transfer.Prog.models_empty q107.stage) (Rep.reidx (Rep.reidx q104 q105) q107) :);
                   have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 q5) _ q115 :); have q117 := (Transfer.Prog.models_push _ q52 q47 _ q48 _ (fun i => Scenery.Stereo ((fun i => (fun i => q103 (q105.run i))
                   (q107.run i)) i).toScenery (Production.shard ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i))) q114 q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Gems.Shape ρ.1.2.g) q47 _ q48 _ (fun i =>
                   Scenery.Stereo ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i).toScenery (Production.shard ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i))) q117 q116 :);
                   have q119 := (Transfer.Prog.models_push _ q52 q9 _ q14.val _ (fun i => Gems.Shape.prod (Scenery.Stereo ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i).toScenery (Production.shard ((fun i => (fun i => q103
                   (q105.run i)) (q107.run i)) i))) (Scenery.Stereo ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i).toScenery (Production.shard ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i)))) q113
                   (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q118) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.U) q6 _ q101 _ q108 q115 q109 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (mask._proof_1 q5 q101) _ q121 :);
                   have q123 := (@Transfer.Prog.models_push q107.stage (Sigma q18) q25 (Mark q5) (Transfer.Prog.push PUnit.{1} q18 q19 Transfer.Prog.empty q20) q120 (fun i => ⟨PUnit.unit, (fun i => (fun i => q103 (q105.run i))
                   (q107.run i)) i⟩) (fun i => Gate.Script.Mark.mask (some (q108 i))) q115 q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@note._proof_1 _ q13 q120) _ q123 :); have q125 := (@Transfer.Prog.models_push q107.stage
                   (Sigma q52) q63 q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) q52 q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty q8.f) q14.val) (note q5 q120) (fun i =>
                   ⟨⟨PUnit.unit, Production.frame ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i)⟩, Gems.Shape.prod (Scenery.Stereo ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i).toScenery (Production.shard ((fun i =>
                   (fun i => q103 (q105.run i)) (q107.run i)) i))) (Scenery.Stereo ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i).toScenery (Production.shard ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i)))⟩) (fun i =>
                   Gate.Script.note (Program.script ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i).toProgram) (Production.shard ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i)) (Gate.Script.Mark.mask (some
                   (q108 i)))) q119 q124 :); have q126 := (Transfer.Prog.models_push _ q79 q72 _ ((pool z).book) _ (fun i => Production.eligible ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) i)) q125
                   (@Transfer.Prog.rep_read _ _ _ _ _ q72 (Transfer.doneClose _ _ q76) _ (@Transfer.Prog.models_push _ (PUnit.{1}) q18 q19 _ z.p _ q110 (@Transfer.Prog.models_empty q107.stage) (Rep.reidx (Rep.reidx q104 q105) q107))) :);
                   have q132 : (∀ (q127 : ShelfModel.Sample) (q128 : (Gate.Script.note (Program.script ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) q127).toProgram) (Production.shard ((fun i => (fun i => q103 (q105.run i))
                     (q107.run i)) q127)) (Gate.Script.Mark.mask (some (q108 q127)))).l.I), ∃ u, (Gate.Script.note (Program.script ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) q127).toProgram) (Production.shard ((fun i => (fun i =>
                     q103 (q105.run i)) (q107.run i)) q127)) (Gate.Script.Mark.mask (some (q108 q127)))).l.slot q128 = Gate.Script.Key.mark (Gate.Script.Mark.mask u)) := (fun (q127 : ShelfModel.Sample) => let q129 := (Program.script
                   ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) q127).toProgram :); let q130 := ((Gate.Script.note q129 (Production.shard ((fun i => (fun i => q103 (q105.run i)) (q107.run i)) q127)) (Gate.Script.Mark.mask (some
                   (q108 q127)))).l :); fun (q128 : q130.I) => @Exists.intro (Option q129.U) (fun u => q130.slot q128 = Gate.Script.Key.mark (Gate.Script.Mark.mask u)) (some (q108 q127)) (@rfl _ _) :); have q133 := (Transfer.finish _ _
                   (Transfer.Prog.tr_readProp _ q81 _ _ q126) q132 :); (Transfer.doneBase q107.stage _ q133 :) :); (Transfer.discharge _ _ q6 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                   (PUnit.{1}) q18 q19 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q102 q19 _ z.p q103 q104 q105))) q134 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q104 q104) q136 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102 (Type 2) Production) q138 :) :); (Transfer.doneClose _ _ q140 :)
                 exact fun (q1 : Probe) => have q98 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q6) (q7 : Plot q4) => have q12 := (Plot.app (@Pool.Paint.legal_mk q8 (pool z) q2)
                   (@legal_auto _ _ _ q10 q11 q2) :); have q15 := (@legal_auto _ _ _ (@instAllLegalSubtype _ _ _ (@instAllLegalEl _) _) q14 q2 :); have q17 := (fun (q16 : NSA.Obj.El q2.obj) => @note._proof_1 _ q13 (mask q5 (q4 q16)) :);
                   have q21 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q18)))) (Transfer.Prog.push PUnit.{1} q18 q19 Transfer.Prog.empty q20) q2 :); have q23 := (fun (q22 : NSA.Obj.El q2.obj) => mask._proof_1 q5
                   (q4 q22) :); have q24 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 (@Transfer.Prog.plot_push q2 _ _ _ _ q4 q21 q7) :); have q26 := (@Transfer.Prog.plot_push _ _ q25 _ _ (fun i => mask q5 (q4 i)) q21 q24 :);
                   have q27 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q12 q15) (fun i => note q5 (mask q5 (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q26) :); have q29 := (Plot.app (Plot.app q27 q15) (@legal_auto _ _ _
                   (@instAllLegalEl _) q28 q2) :); have q30 := (@legal_auto _ _ _ (instAllLegalEl (Input.Map q8 q14 q14)) 0 q2 :); have q32 := (fun (q31 : NSA.Obj.El q2.obj) => @fine_note _ q13 (mask q5 (q4 q31)) :);
                   have q33 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q29 q30) q32 (@plot_proof q2 _ q32) :);
                   have q96 : (∀ (q34 : NSA.Obj.El q2.obj), Transfer.Prog.readProp (Sigma q79) q81 (Transfer.Prog.push (Sigma q63) q79 q72 (Transfer.Prog.push (Sigma q52) q63 q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) q52 q9
                     (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty q8.f) q14.val) (note q5 (mask q5 (q4 q34)))) (pool z).book)) := (fun (q34 : NSA.Obj.El q2.obj) => let q58 := (mask q5 (q4 q34) :);
                   have q95 := (fun (q35 : ShelfModel.Stage) => have q93 := (fun (q36 : ShelfModel.Sample → Production) (q37 : Rep q35 z.p q36) => have q91 := (fun (q38 : Reidx q35) (q39 : ∀ (i : ShelfModel.Sample), q36 (q38.run i) = q36
                   (q38.run i)) => have q89 : (∀ (q40 : Reidx q38.stage) (q41 : (i : ShelfModel.Sample) → ((fun i => q36 (q38.run i)) (q40.run i)).U), Rep q40.stage (q4 q34) q41 → Transfer.Need q40.stage ShelfModel.Stage.first
                                     (Transfer.Prog.readProp (Sigma q79) q81 (Transfer.Prog.push (Sigma q63) q79 q72 (Transfer.Prog.push (Sigma q52) q63 q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) q52 q9
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty q8.f) q14.val) (note q5 q58)) (pool z).book))) := (fun (q40 : Reidx q38.stage) (q41 : (i : ShelfModel.Sample) → ((fun i =>
                   q36 (q38.run i)) (q40.run i)).U) (q42 : Rep q40.stage (q4 q34) q41) => let q43 := (fun i => (fun i => q36 (q38.run i)) (q40.run i) :); have q44 := (Transfer.Prog.models_push _ q18 q19 _ q20 _ q43
                   (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q37 q38) q40) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q20) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                   (fixed Frame) _ q8.f _ (fun i => Production.frame ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) i)) (@Transfer.Prog.models_empty q40.stage) q45 :); have q50 := (Transfer.Prog.models_push _ q18 q19 _ q5.p _ q43
                   (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q37 q38) q40) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 q5) _ q50 :); let q53 := (fun i => Scenery.Stereo ((fun i => (fun i => q36
                   (q38.run i)) (q40.run i)) i).toScenery (Production.shard ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) i)) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Performance.input q5).f) _
                   (fun i => Production.frame ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) i)) (@Transfer.Prog.models_empty q40.stage) q45 :); have q55 := (Transfer.Prog.models_push _ q52 q47 _ q48 _ q53 q54 q51 :);
                   have q56 := (Transfer.Prog.models_push _ (fun ρ => Gems.Shape ρ.1.2.g) q47 _ q48 _ q53 q55 q51 :); have q57 := (Transfer.Prog.models_push _ q52 q9 _ q14.val _ (fun i => Gems.Shape.prod (Scenery.Stereo ((fun i => (fun i =>
                   q36 (q38.run i)) (q40.run i)) i).toScenery (Production.shard ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) i))) (Scenery.Stereo ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) i).toScenery (Production.shard
                   ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) i)))) q46 (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q56) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.U) q6 _ (q4 q34) _ q41 q50 q42 :);
                   have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (mask._proof_1 q5 (q4 q34)) _ q59 :); have q61 := (@Transfer.Prog.models_push q40.stage (Sigma q18) q25 (Mark q5)
                   (Transfer.Prog.push PUnit.{1} q18 q19 Transfer.Prog.empty q20) q58 (fun i => ⟨PUnit.unit, (fun i => (fun i => q36 (q38.run i)) (q40.run i)) i⟩) (fun i => Gate.Script.Mark.mask (some (q41 i))) q50 q60 :);
                   have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@note._proof_1 _ q13 q58) _ q61 :); have q65 := (@Transfer.Prog.models_push q40.stage (Sigma q52) q63 q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) q52 q9
                   (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty q8.f) q14.val) (note q5 q58) (fun i => ⟨⟨PUnit.unit, Production.frame ((fun i => (fun i => q36 (q38.run i))
                   (q40.run i)) i)⟩, Gems.Shape.prod (Scenery.Stereo ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) i).toScenery (Production.shard ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) i))) (Scenery.Stereo ((fun i =>
                   (fun i => q36 (q38.run i)) (q40.run i)) i).toScenery (Production.shard ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) i)))⟩) (fun i => Gate.Script.note (Program.script ((fun i => (fun i => q36 (q38.run i))
                   (q40.run i)) i).toProgram) (Production.shard ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) i)) (Gate.Script.Mark.mask (some (q41 i)))) q57 q62 :); have q77 := (Transfer.Prog.models_push _ q18 q19 _ z.p _ q43
                   (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q37 q38) q40) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q76) _ q77 :); have q80 := (Transfer.Prog.models_push _ q79 q72 _
                   ((pool z).book) _ (fun i => Production.eligible ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) i)) q65 q78 :);
                   have q87 : (∀ (q82 : ShelfModel.Sample) (q83 : (Gate.Script.note (Program.script ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) q82).toProgram) (Production.shard ((fun i => (fun i => q36 (q38.run i))
                     (q40.run i)) q82)) (Gate.Script.Mark.mask (some (q41 q82)))).l.I), ∃ u, (Gate.Script.note (Program.script ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) q82).toProgram) (Production.shard ((fun i => (fun i => q36
                     (q38.run i)) (q40.run i)) q82)) (Gate.Script.Mark.mask (some (q41 q82)))).l.slot q83 = Gate.Script.Key.mark (Gate.Script.Mark.mask u)) := (fun (q82 : ShelfModel.Sample) => let q84 := (Program.script ((fun i => (fun i =>
                   q36 (q38.run i)) (q40.run i)) q82).toProgram :); let q85 := ((Gate.Script.note q84 (Production.shard ((fun i => (fun i => q36 (q38.run i)) (q40.run i)) q82)) (Gate.Script.Mark.mask (some (q41 q82)))).l :); fun
                   (q83 : q85.I) => @Exists.intro (Option q84.U) (fun u => q85.slot q83 = Gate.Script.Key.mark (Gate.Script.Mark.mask u)) (some (q41 q82)) (@rfl _ _) :); have q88 := (Transfer.finish _ _
                   (Transfer.Prog.tr_readProp _ q81 _ _ q80) q87 :); (Transfer.doneBase q40.stage _ q88 :) :); (Transfer.discharge _ _ q6 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q18 q19 _ _ _ _
                   (@Transfer.Prog.models_empty _) (@Rep.reidx q35 q19 _ z.p q36 q37 q38))) q89 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q37 q37) q91 :) :); (Transfer.dischargeFixed _ _ _ _ _
                   (@Transfer.tr_std q35 (Type 2) Production) q93 :) :); (Transfer.doneClose _ _ q95 :) :); (@Plot.app _ _ _ _ _ _ _ _ q33 q96 (@plot_proof q2 _ q96) :) :);
                   (@plot_fun q1 (fun i => NSA.Obj.El q6) (fun i x => Pool.Paint (pool z) q11) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                      (Space.prod.{2, 1} (internalSpace.{2} Dyn.{1}) (Space.prod.{1, 1} (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0}))))) (fun i => instLawElInternalSpaceDyn q6) (fun i x => Pool.Paint.instLawProdInternalSpaceDyn)
                      (fun i k => { src := q14, batch := note q5 (mask q5 k), trap := q14, out := q28, lock := 0, fine := q100 k, allowed := q141 k }) q98 :))

theorem read_paint (k) :
    (z.paint k).read (z.fuel .high).toMill = z.pins .high k := by
  let t := z.traceMask .high k
  have e : t.ker (0 : (z.input .high).knobs.Arr _ (z.showing .high).pairWire) = t := by
    ext; simp
  exact congrArg (fun m => m.image (((z.showing .high).pick 0).prod ((z.showing .high).pick 0))) e

end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
