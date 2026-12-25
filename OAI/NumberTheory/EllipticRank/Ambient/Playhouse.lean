-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Snapshot
public import OAI.NumberTheory.EllipticRank.Ambient.Performance
public import OAI.NumberTheory.EllipticRank.FQ.Delivery
public import OAI.NumberTheory.EllipticRank.Arrow.Screen

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

def sceneOf (p : Hy Production) : Hy Scenery := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Scenery) (fun ρ => (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
  (fixed Production) Transfer.Prog.empty p) (fixed Scenery) (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                       (fixed Production) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Scenery) (fun ρ => ρ.2.toScenery) _ (fixed Scenery) _ q4
                                                       (@Transfer.tr_std q1 (Type 2) Scenery) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                                                     exact Transfer.doneClose _ _ q8))

structure Playhouse where
  p : Hy Production
  size : StageLimits (snapshot (sceneOf p))
  runs (v : View) : Runnable (frameOf p) v.level logHorizonCore
  width : (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Gate.Dial.width (delta% ρ.2).dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p) (fixed ℝ) (by
              (set_option backward.isDefEq.respectTransparency false in
               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Gate.Dial.width ρ.2.dial) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
               exact Transfer.doneClose _ _ q8))) ≤ StageSize.rolls
  pad : (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p) (fixed ℕ) (by
            (set_option backward.isDefEq.respectTransparency false in
             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.pad) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
             exact Transfer.doneClose _ _ q8))) = EjN 14
  bits : (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).bits) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p) (fixed ℕ) (by
             (set_option backward.isDefEq.respectTransparency false in
              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.bits) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
              exact Transfer.doneClose _ _ q8)))+1 = Ejbits 30
  l : (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).dial.I.l) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p) (fixed ℕ) (by
          (set_option backward.isDefEq.respectTransparency false in
           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.dial.I.l) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
           exact Transfer.doneClose _ _ q8))) = EjN 15
  L : (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).dial.I.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p) (fixed ℝ) (by
          (set_option backward.isDefEq.respectTransparency false in
           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ q2
             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.dial.I.L) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
           exact Transfer.doneClose _ _ q8))) = Ej 16
  mill : FQ.Delivery

namespace Playhouse
variable (z : Playhouse) (v : View)

abbrev sound : Soundstage :=
  ⟨snapshot (sceneOf z.p), z.size⟩

abbrev raw := z.sound.raw v
abbrev finish := z.sound.finish

abbrev showing : Performance :=
  ⟨z.p, v.level, logHorizonCore, z.runs v⟩

abbrev input : FQ.Input := (z.showing v).input

abbrev zoom : FQ.Zoom (z.input .mid) :=
  ⟨View.high.level, by change View.mid.level ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   let q5 := Tropic.Step.one q4
                                                   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 17) q5) (@Iff.refl _) q2
                                                   have q7 := Tropic.Step.cmp_link q4 (Scale.v (EjS 17)) (Ej 17) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                   have q8 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
                                                   have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 17) (Ej 50) q5) (@Iff.refl _) q8
                                                   let q10 := Scale.v (View.level View.high)
                                                   let q12 := Scale.v (EjS 50)
                                                   let q13 := Tropic.Step.cost q4 q12
                                                   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q15 := Tropic.Op.sub q4 2 q10
                                                   let q16 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q13) (Tropic.fork q4 1 (fun h => Tropic.Step.cost q4 q10) fun h => q10))
                                                                                      (Tropic.fork q4 3 (fun h => q12) (Tropic.fork q4 4 (fun h => q15) fun h => q5))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Ej 50) (Tropic.fork q4 7
                                                     (fun h => Scale.v (View.level View.mid)) fun h => Scale.v (EjS 17))) (Tropic.fork q4 9 (fun h => 2) (Tropic.fork q4 10 (fun h => Tropic.Op.sub q4 q10 q12) fun h => Tropic.Op.sub q4
                                                     (Scale.v (View.level View.mid)) (Scale.v (EjS 17))))) }
                                                   have q17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q16 9 2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
                                                   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 4 q15 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 9 2 15 rfl rfl)
                                                     (Tropic.Op.subRow q4 2 q10)
                                                   have q19 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
                                                   have q21 := @Iff.mp _ (Tropic.Good q4 true true q15) (Tropic.Op.leSub q4 2 q10) (Scale.two_le (View.level View.high))
                                                   have q22 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q16 4 q15 15 rfl rfl) q21
                                                   have q25 := fun (q11 : ¬Tropic.Promo q4 true q5 q10) => have q20 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q10 15 rfl rfl) q11 :);
                                                     have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q22 :);
                                                     (Tropic.Lin.finish q4 q16 true q5 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro q4 _ 5 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                        (Tropic.Pack.spot (Nat.pow 15 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                                                        (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q23) 1 (@Tropic.checked q4 q16 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                   have q26 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25)
                                                   let q27 := Tropic.Step.two q4
                                                   have q28 := Tropic.spot_intro q4 q16 1 (Tropic.Step.cost q4 q10) 15 rfl rfl
                                                   have q29 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Ej 17) q10)
                                                   have q30 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q16 2 q10 15 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q4 q10) (Tropic.Step.cmp_link _ q27 _ _ q26 q7) q29
                                                   have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q30
                                                   have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl)
                                                   have q34 := Tropic.Mag.ofUnit _ _ (Ej 17) _ (Tropic.Mag.negUnit _ _ _ q33)
                                                   have q37 := fun (q35 : Tropic.Good q4 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q35)
                                                   have q42 := fun (q32 : Tropic.Cmp q4 q27 q13 q5) => have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q13 15 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) q32 q37 (Tropic.Mag.twoMark q4 (Ej 17)) :); have q39 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q13 15 rfl rfl) _
                                                     (Tropic.Mag.plus _ _ _ _ q34 _ q38) (@Tropic.checked q4 q16 _ 15 rfl rfl) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 6 (Ej 50) 15 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q39 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 (Ej 50) 15 rfl rfl) q9 q7 _ q40 (@Tropic.checked q4 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :)
                                                   have q43 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q16 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q12 15 rfl rfl) (Tropic.Step.cost_ub _ _ q42) q37 q29
                                                   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ q18) _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 10 _ 15 rfl rfl) q12 _
                                                     (Tropic.spot_intro q4 q16 3 q12 15 rfl rfl) q10 _ (Tropic.spot_intro q4 q16 2 q10 15 rfl rfl) (@Tropic.Op.subRow q4 q10 q12)))
                                                   have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ q17) _ q45
                                                   have q48 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q16 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q12 15 rfl rfl) (Tropic.Step.cost_ub _ _ q42) q37
                                                     (Tropic.Mag.twoMark q4 (Ej 17))
                                                   have q50 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzPlus q4 q16 _ q18 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 10 _ 15 rfl rfl) q12 _
                                                     (Tropic.spot_intro q4 q16 3 q12 15 rfl rfl) q10 _ (Tropic.spot_intro q4 q16 2 q10 15 rfl rfl) (@Tropic.Op.subRow q4 q10 q12)))
                                                   have q51 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q22
                                                   have q53 := Tropic.spot_intro q4 q16 10 (Tropic.Op.sub q4 q10 q12) 15 rfl rfl
                                                   have q54 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q10 q12) rfl)
                                                   have q57 := fun (q49 : ¬Tropic.Promo q4 true q5 q12) => have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q12 15 rfl rfl) q49 :);
                                                     have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))
                                                     (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q53 q54) :); (Tropic.Lin.finish q4 q16 true q5 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 9)) 1) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q55) 1
                                                                                                       (@Tropic.checked q4 q16 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                   have q58 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
                                                   have q64 := fun (q47 : Tropic.Cmp q4 q27 q12 q5) => have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) q47
                                                     (Tropic.Step.cmp_link _ q27 _ _ q58 q7) (Tropic.Mag.twoMark q4 (Ej 17)) :); have q60 := (Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q48 _ q59) :);
                                                     have q61 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q13 15 rfl rfl) _ q60 (@Tropic.checked q4 q16 _ 15 rfl rfl) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q16 6 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q61 :);
                                                     have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 (Ej 50) 15 rfl rfl) q9 q7 _ q62
                                                     (@Tropic.checked q4 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
                                                   have q65 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) q64
                                                   have q66 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q65 2
                                                   have q67 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q46) _ q66
                                                   have q69 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q10 q12) rfl)
                                                   have q71 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q57)
                                                   have q73 := fun (q44 : ¬Tropic.Cmp q4 q27 q12 q15) => have q68 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q16 4 q15 15 rfl rfl) q44 :);
                                                     have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q68 (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q53 q69) :);
                                                     (Tropic.Lin.finish q4 q16 true q12 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q4 q16 3 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))))
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 15 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 15 2))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot
                                                        (Nat.pow 15 10)))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q70) 0 (@Tropic.checked q4 q16 _ 15 rfl rfl) q71 :)
                                                   have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 4 q15 15 rfl rfl) (Classical.byContradiction q73)
                                                     (Tropic.Step.cmp_link _ q27 _ _ q58 q7) q29
                                                   have q78 := fun (q76 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q76)
                                                   have q79 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) (Classical.byContradiction q78)
                                                   have q80 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q79 2
                                                   have q86 := fun (q84 : Tropic.Good q4 true false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) (Tropic.Step.cmp_link _ q27 _ _ q58 q7)
                                                     (Tropic.Step.sign_zero _ _ q84 q21)
                                                   have q88 := fun (q75 : ¬Tropic.Cmp q4 q27 q15 q10) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q16 2 q10 15 rfl rfl) q75 :);
                                                     have q82 := (Tropic.Lin.plus _ _ _ _ _ q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ q15 _
                                                     (Tropic.Lin.rzPlus _ _ _ q17 _ q18)) _ q82 :); (Tropic.Lin.finish q4 q16 true q15 false (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q4 q16 4 q15 15 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                       (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) q83 0 (@Tropic.checked q4 q16 _ 15 rfl rfl) q86 :)
                                                   have q89 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) (Tropic.Step.cmp_link _ q27 _ _ q58 q7)
                                                   have q90 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 4 q15 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q10 15 rfl rfl) (Classical.byContradiction q88) q89 q29
                                                   have q91 := Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q74 _ q90)
                                                   have q92 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q31 _ q91) (@Tropic.checked q4 q16 _ 15 rfl rfl)
                                                   have q93 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 6 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) (And.right (EjS_cmp 50))
                                                     (Tropic.Step.cmp_z _ _ _ _ q9) q92
                                                   have q94 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) 15 rfl rfl
                                                   have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 (Ej 50) 15 rfl rfl) q9 q7 _ q93 q94
                                                   have q96 := Tropic.spot_intro q4 q16 7 (Scale.v (View.level View.mid)) 15 rfl rfl
                                                   have q97 := Tropic.spot_intro q4 q16 8 (Scale.v (EjS 17)) 15 rfl rfl
                                                   have q99 := Tropic.Lin.ofGood _ _ false (Scale.v (View.level View.mid)) true _ _ (@Tropic.spot_intro q4 q16 11 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) rfl)
                                                   have q110 := fun (q1 : ¬View.level View.mid ≤ View.level View.high) => have q102 := (Tropic.Step.cmp_z q4 q10 (Scale.v (View.level View.mid)) q5 q1 :); have q104 := (fun
                                                     (q98 : ¬Tropic.Cmp q4 q27 (Scale.v (View.level View.mid)) (Scale.v (EjS 17))) => have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))
                                                     (Tropic.Lin.ofSmall _ _ false _ true _ _ q97 q98) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ _ _
                                                     (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 11 _ 15 rfl rfl) _ _ q97 _ _ q96 (@Tropic.Op.subRow q4 _ _))) _ q100 :); (Tropic.Lin.finish q4 q16 false (Scale.v
                                                     (View.level View.mid)) true (Tropic.Pack.spot (Nat.pow 15 7)) q96 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot
                                                     (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 15 11))))) q101 0 (@Tropic.checked q4 q16 _ 15 rfl rfl) q102 :) :); have q105 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q102 :);
                                                     have q106 := (Tropic.Mag.weak _ _ _ _ _ _ q97 _ _ (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q105 (@Tropic.Mag.leftMark q4 _ _ q10
                                                     (@Tropic.Mag.rootMark q4 _)) :); have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.weak q4 q16 _ q27 _ _ q96 _ _ q97 (Classical.byContradiction q104) q102 q29) :);
                                                     have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 5 q5 15 rfl rfl) _ _ q96 q1 q7 _ q107 (@Tropic.checked q4 q16 _ 15 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q95 q108) :)
                                                   exact Classical.byContradiction q110), (z.input .high).g_large⟩

abbrev fuel : FQ.Yield (z.input v) :=
  z.mill.gives _

abbrev chute :
    FQ.Chute z.zoom (z.fuel .mid).toMill (z.fuel .high).toMill :=
  z.mill.chute _

theorem bounds :
    (z.showing v).pad = EjN 14 ∧ (z.showing v).width ≤ StageSize.rolls :=
  ⟨z.pad,z.width⟩

instance airy : (z.showing v).Airy := by
  constructor
  obtain ⟨a,b⟩ := z.bounds v
  have c : 1 ≤ (z.showing v).width := by (suffices q0 : ∀ (P : Production), 1 ≤ Gate.Dial.width P.dial from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q14 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2
                                               (q4.run i) = q2 (q4.run i)) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 1) :);
                                               have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((showing z v).p) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                               have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (Performance.width._proof_1 (showing z v)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Performance.width
                                               (showing z v)) _ (fun i => Gate.Dial.width (q2 (q4.run i)).dial) q6 q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q12 := (fun
                                               (q11 : ShelfModel.Sample) => q0 (q2 (q4.run q11)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q10 q12) :) :); (Transfer.dischargeProof _ _ _ rfl _
                                               (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q16 :)
                                             exact Transfer.doneClose _ _ q18); intro P); exact P.dial.width_ge
  rw [Performance.volume_eq, a]
  change v.level.Mod _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (EjN 14)
   let q3 := Performance.width (showing z v)
   let q4 := q2 * q3
   have q5 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 17) (Ej 50) q8) (@Iff.refl _) q5
   have q10 := Tropic.Step.cmp_link q7 (Scale.v (EjS 50)) (Ej 50) q8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
   let q11 := Ej 14
   let q12 := Q 500000000
   let q13 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v (View.level v)) q11) q12
   let q14 := Tropic.Step.cost q7 (Scale.v (EjS 17))
   let q15 := Q 510000000
   have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q17 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q14) fun h => q8) (Tropic.fork q7 2 (fun h => Scale.v (EjS 17)) (Tropic.fork q7 3 (fun h => q4)
                                      fun h => q2))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q3) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q11) fun h => q11)) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q12)
                                      (Tropic.fork q7 9 (fun h => q12) fun h => Ej 17)))) (Tropic.fork q7 16 (Tropic.fork q7 13 (Tropic.fork q7 11 (fun h => q15) (Tropic.fork q7 12 (fun h => 2) fun h => Tropic.Op.sub q7 2 (Scale.v
     (EjS 17)))) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7 (Ej 17)) (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 q2 q11) fun h => Tropic.Op.sub q7 q3 (hnatCast StageSize.rolls)))) (Tropic.fork q7 19 (Tropic.fork q7 17 (fun h =>
     hnatCast StageSize.rolls) (Tropic.fork q7 18 (fun h => Tropic.Op.sub q7 (hnatCast StageSize.rolls) q12) fun h => Tropic.Op.sub q7 q8 q3)) (Tropic.fork q7 20 (fun h => Tropic.Op.sub q7 (Ej 0) q11) (Tropic.fork q7 21 (fun h => Ej 0)
     fun h => Tropic.Op.sub q7 (Ej 0) q15)))) }
   have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl)
   have q22 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q13 _ q12 (@Tropic.Mag.rootMark q7 q13))
   have q23 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 6 _ 17 rfl rfl) q22
   have q24 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   have q25 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) q11 q8) (@Iff.refl _) q24
   let q26 := Tropic.Step.two q7
   have q27 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q7 q17 7 q11 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 6 _ 17 rfl rfl) (Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q7 q13)
   have q29 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 8 _ 17 rfl rfl) (@Tropic.Mag.rightMark q7 q13 _ q12 (@Tropic.Mag.rootMark q7 q13))
   have q32 := fun (q30 : Tropic.Good q7 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q12 true q30)
   have q33 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q7 q17 9 q12 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 8 _ 17 rfl rfl) (Tropic.Step.cost_lb q7 q12) q32 (Tropic.Mag.twoMark q7 q13)
   have q36 := Tropic.spot_intro q7 q17 15 (Tropic.Op.sub q7 q2 q11) 17 rfl rfl
   have q37 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 q11) (@EjN_cast _))
   have q52 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzPlus q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 16 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 17 _ 17 rfl rfl) q3 _
     (Tropic.spot_intro q7 q17 5 q3 17 rfl rfl) (@Tropic.Op.subRow q7 q3 _)) _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 18 _ 17 rfl rfl) q12 _ (Tropic.spot_intro q7 q17 9 q12 17 rfl rfl) _ _
     (@Tropic.spot_intro q7 q17 17 _ 17 rfl rfl) (@Tropic.Op.subRow q7 _ q12)))
   have q53 := Tropic.spot_intro q7 q17 16 (Tropic.Op.sub q7 q3 (hnatCast StageSize.rolls)) 17 rfl rfl
   have q54 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q3 (hnatCast StageSize.rolls))) (Tropic.Op.leSub q7 q3 (hnatCast StageSize.rolls)) b
   have q55 := Tropic.Lin.plus _ _ _ _ _ q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q53 q54)
   have q57 := Tropic.spot_intro q7 q17 18 (Tropic.Op.sub q7 (hnatCast StageSize.rolls) q12) 17 rfl rfl
   have q58 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q12) (@QN_cast _))
   have q62 := Tropic.spot_intro q7 q17 19 (Tropic.Op.sub q7 q8 q3) 17 rfl rfl
   have q63 := @Iff.mp (1 ≤ q3) (Tropic.Good q7 true true (Tropic.Op.sub q7 q8 q3)) (Tropic.Op.leSub q7 q8 q3) c
   have q67 := fun (q60 : ¬Tropic.Promo q7 true q8 q3) => have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q17 5 q3 17 rfl rfl) q60 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 5))) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 19))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q62 q63) :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q17 _ q8 _ (@Tropic.Lin.radd q7 q17 _ _
     (@Tropic.spot_intro q7 q17 19 _ 17 rfl rfl) q3 _ (Tropic.spot_intro q7 q17 5 q3 17 rfl rfl) q8 _ (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) (@Tropic.Op.subRow q7 q8 q3))) _ q64 :);
     (Tropic.Lin.finish q7 q17 true q8 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 19)) (Tropic.Pack.spot
        (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 19))))) q65 0
        (@Tropic.checked q7 q17 _ 17 rfl rfl) (Tropic.Step.pos_one q7) :)
   have q68 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q67)
   have q70 := fun (q51 : ¬Tropic.Cmp q7 q26 q3 q12) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q17 9 q12 17 rfl rfl) q51 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 9))) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q57 q58) :);
     (Tropic.Lin.finish q7 q17 true q3 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q7 q17 5 q3 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 18)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 17 17))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18)))))
        (Tropic.Lin.plus _ _ _ _ _ q55 _ q59) 0 (@Tropic.checked q7 q17 _ 17 rfl rfl) q68 :)
   have q76 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 1)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))))) 17 rfl rfl
   have q78 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 17 rfl)
   have q79 := @Iff.mp _ (¬Tropic.Cmp q7 q11 (Ej 17) q8) (@Iff.refl _) q78
   have q80 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q18)
   have q81 := Tropic.spot_intro q7 q17 2 (Scale.v (EjS 17)) 17 rfl rfl
   have q83 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q17 _ (@Tropic.Lin.rscale q7 q17 _ _ (@Tropic.spot_intro q7 q17 12 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
     (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 13 _ 17 rfl rfl) _ _ q81 _ _ (@Tropic.spot_intro q7 q17 12 _ 17 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q84 := Tropic.spot_intro q7 q17 13 (Tropic.Op.sub q7 2 (Scale.v (EjS 17))) 17 rfl rfl
   have q85 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q7 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
   have q88 := fun (q82 : ¬Tropic.Promo q7 true q8 (Scale.v (EjS 17))) => have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q81 q82) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q84 q85) :); (Tropic.Lin.finish q7 q17 true q8 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                           (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 17 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 17 13))))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q86) 1 (@Tropic.checked q7 q17 _ 17 rfl rfl) (Tropic.Step.pos_one q7) :)
   have q89 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88)
   have q90 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q13 _ q12 (@Tropic.Mag.rootMark q7 q13))
   have q91 := Tropic.Mag.weak _ _ _ _ _ _ q81 _ _ (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) (And.left (View.range v)) (Tropic.Step.cmp_link _ q26 _ _ q89 q10) q90
   have q94 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q18)
   have q99 := Tropic.Mag.ofUnit _ _ q11 _ q18
   have q101 := fun (q93 : Tropic.Cmp q7 q26 (Tropic.Step.cost q7 (Ej 17)) q8) => have q95 := (Tropic.Mag.plus _ _ _ _ q94 _ (@Tropic.Mag.weak q7 q17 q11 q26 _ _ (@Tropic.spot_intro q7 q17 14 _ 17 rfl rfl) q8 _
     (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) q93 (@Tropic.Step.cmp_link q7 q26 _ _ (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q79)) (@Tropic.Mag.twoMark q7 q11)) :); have q96 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q7 q17 14 _ 17 rfl rfl) _ q95 (@Tropic.checked q7 q17 _ 17 rfl rfl) :); have q97 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 14 _ 17 rfl rfl) q96 :); have q98 := (Tropic.Mag.plus _ _ _ _ q97 _
     (@Tropic.Mag.weak q7 q17 q11 q26 _ _ (Tropic.spot_intro q7 q17 10 (Ej 17) 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 14 _ 17 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q79) (@Tropic.Mag.twoMark q7 q11)) :);
     have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 10 (Ej 17) 17 rfl rfl) q79 q10 _ (Tropic.Mag.plus _ _ _ _ q99 _ q98) (@Tropic.checked q7 q17 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q100 :)
   have q102 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q18)
   have q105 := fun (q103 : Tropic.Good q7 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q103)
   have q114 := fun (q92 : Tropic.Cmp q7 q26 q14 q8) => have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q14 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) q92 q105 (Tropic.Mag.rootMark q7 q26) :);
     have q107 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q14 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q102 _ q106) (@Tropic.checked q7 q17 _ 17 rfl rfl) :); have q108 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q17 10 (Ej 17) 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q79) q107 :); have q109 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q7 q17 q26 q26 _ _ (@Tropic.spot_intro q7 q17 14 _ 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 10 (Ej 17) 17 rfl rfl) (@Tropic.Step.cost_ub q7 _ q101) (@Tropic.Step.cmp_link q7 q26 _ _ (@Tropic.Step.cost_lb q7 _)
     (Tropic.Step.cmp_z _ _ _ _ q79)) (@Tropic.Mag.rootMark q7 q26)) _ q108 :); have q110 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 q17 14 _ 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q102 _ q109)
     (@Tropic.checked q7 q17 _ 17 rfl rfl) :); have q111 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 14 _ 17 rfl rfl) q110 :); have q112 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q18) _ q111 :);
     have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 14 _ 17 rfl rfl) q101 q10 _ q112 (@Tropic.checked q7 q17 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q113 :)
   have q115 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q7 q17 0 q14 17 rfl rfl) _ _ q81 (Tropic.Step.cost_ub _ _ q114) q105 (Tropic.Mag.twoMark q7 q13)
   have q116 := Tropic.Mag.plus _ _ _ _ q80 _ (Tropic.Mag.plus _ _ _ _ q91 _ q115)
   have q117 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q14 17 rfl rfl) _ q116 (@Tropic.checked q7 q17 _ 17 rfl rfl)
   have q118 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 10 (Ej 17) 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q79) q117
   have q119 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 10))))) 17 rfl rfl
   have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 10 (Ej 17) 17 rfl rfl) q79 q10 _ q118 q119
   have q122 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 6 _ 17 rfl rfl) (Tropic.Mag.rootMark q7 q11)
   have q124 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 20 _ 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q17 7 q11 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 21 _ 17 rfl rfl)
     (@Tropic.Op.subRow q7 _ q11)) _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 22 _ 17 rfl rfl) q15 _ (Tropic.spot_intro q7 q17 11 q15 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 21 _ 17 rfl rfl)
     (@Tropic.Op.subRow q7 _ q15)))
   have q127 := Tropic.spot_intro q7 q17 20 (Tropic.Op.sub q7 (Ej 0) q11) 17 rfl rfl
   have q128 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Ej 0) q11)) (Tropic.Op.leSub q7 (Ej 0) q11) (@And.left _ _ (@Ej_trigger _))
   have q129 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (Ej 0) q15)) (Tropic.Op.eqSub q7 (Ej 0) q15) (And.left (And.right (Ej_trigger 0)))
   have q130 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q7 q17 22 _ 17 rfl rfl) (Tropic.Step.of_zero _ _ false q129)
   have q131 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 20))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q127 q128) (Tropic.Pack.spot (Nat.pow 17 22)) q130
   have q133 := fun (q123 : ¬Tropic.Cmp q7 q26 q15 q11) => have q125 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q17 7 q11 17 rfl rfl) q123 :); have q126 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q15 _ q124) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q125 :);
     (Tropic.Lin.finish q7 q17 true q15 true (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.spot_intro q7 q17 11 q15 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 17 20)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 22)) (Tropic.Pack.spot (Nat.pow 17 11)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 20))) (Tropic.Pack.spot (Nat.pow 17 22))))
        (Tropic.Lin.plus _ _ _ _ _ q126 _ q131) 0 (@Tropic.checked q7 q17 _ 17 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q15) (@And.left _ _ (@Q_large _))) :)
   have q134 := @Nat.le_of_ble_eq_true (Nat.succ 500000000) 510000000 rfl
   have q135 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q15 q8) (@Iff.refl _) (Q_gap q134)
   have q136 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 11 q15 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 7 q11 17 rfl rfl) (Classical.byContradiction q133) (Tropic.Step.cmp_z _ _ _ _ q135) (Tropic.Mag.twoMark q7 q11)
   have q141 := fun (q121 : Tropic.Cmp q7 q26 (Ej 17) q15) => have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 10 (Ej 17) 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 11 q15 17 rfl rfl) q121 (Tropic.Step.cmp_z _ _ _ _ q79)
     (Tropic.Mag.twoMark q7 q11) :); have q138 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q17 q11 q26 q11 _ (Tropic.spot_intro q7 q17 7 q11 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 6 _ 17 rfl rfl) (Tropic.Step.cost_lb q7 q11)
     (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.twoMark q7 q11)) _ (Tropic.Mag.plus _ _ _ _ q136 _ q137) :); have q139 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q99 _ q122) _ q138 :);
     have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 10 (Ej 17) 17 rfl rfl) q79 q10 _ q139 (@Tropic.checked q7 q17 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q140 :)
   have q142 := Tropic.Mag.strong _ _ q13 _ _ _ (Tropic.spot_intro q7 q17 11 q15 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 10 (Ej 17) 17 rfl rfl) q141 (Tropic.Step.cmp_z _ _ _ _ q135)
   have q143 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11)))))) 17 rfl rfl
   have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 11 q15 17 rfl rfl) q135 q10 _ (Tropic.Mag.plus _ _ _ _ q118 _ q142) q143
   have q146 := fun (q1 : ¬Scale.Mod (View.level v) q4) => have q19 := (Tropic.Step.cmp_z q7 (Scale.v (View.level v)) q4 q8 q1 :); have q20 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q17 4 q2 17 rfl rfl) _ _
     (Tropic.spot_intro q7 q17 5 q3 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 3 q4 17 rfl rfl) rfl q19 :); have q21 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q18) _ (Tropic.Mag.ofUnit _ _ q13 _ q20) :);
     have q28 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q23 _ q27) :); have q43 := (fun (q40 : Tropic.Good q7 true true q2) => have q41 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast (EjN 14)) q40 :); (Tropic.Step.cmp_z q7
     (Scale.v (View.level v)) q4 q8 q1 (Tropic.Step.prod_left q7 q2 q3 q4 rfl q41) :) :); have q45 := (fun (q34 : ¬Tropic.Promo q7 true q2 q11) => have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q17 7 q11 17 rfl rfl) q34 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q36 q37) :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q17 _ q2 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 15 _ 17 rfl rfl) q11 _
     (Tropic.spot_intro q7 q17 7 q11 17 rfl rfl) q2 _ (Tropic.spot_intro q7 q17 4 q2 17 rfl rfl) (@Tropic.Op.subRow q7 q2 q11))) _ q38 :); (Tropic.Lin.finish q7 q17 true q2 true (Tropic.Pack.spot (Nat.pow 17 4))
     (Tropic.spot_intro q7 q17 4 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))))) q39 0 (@Tropic.checked q7 q17 _ 17 rfl rfl) q43 :) :); have q46 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q45) :); have q49 := (fun (q47 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_z q7 (Scale.v (View.level v)) q4 q8 q1 (Tropic.Step.prod_left q7 q2 q3 q4 rfl q47) :);
     have q50 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q7 q17 4 q2 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 7 q11 17 rfl rfl) q46 q49 (Tropic.Mag.twoMark q7 q13) :); have q73 := (fun (q71 : Tropic.Good q7 false false q3) =>
     Tropic.Step.cmp_z q7 (Scale.v (View.level v)) q4 q8 q1 (Tropic.Step.prod_right q7 q2 q3 q4 rfl q71) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 5 q3 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 9 q12 17 rfl rfl)
     (Classical.byContradiction q70) q73 (Tropic.Mag.twoMark q7 q13) :); have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q33) _ (Tropic.Mag.plus _ _ _ _ q50 _ q74) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q17 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q17 3 q4 17 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q28 _ q75) q76 :); have q145 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q77 q120) q144 :);
     (Tropic.Mag.finish _ _ q145 :)
   exact Classical.byContradiction q146)

theorem coin :
    (z.input v).l = Ej 15 ∧ (z.input v).L = Ej 16 := by
  rw [← EjN_cast 15, ← z.l, ← z.L]
  (suffices q0 : ∀ (P : Production), Eq (α := ℝ) (Nat.cast (Production.frame P).s.l) (Nat.cast P.dial.I.l) ∧ (Production.frame P).s.L = P.dial.I.L from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q11 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
      have q19 := fun (q12 : ShelfModel.Stage) => have q17 := (fun (q13 : ShelfModel.Sample → Production) (q14 : Rep q12 z.p q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q13
        (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.dial.I.l) _ (fixed ℕ) _ q15 (@Transfer.tr_std q12 Type ℕ) :); (Transfer.doneBase q12 _ q16 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 2) Production) q17 :)
      have q20 := Transfer.doneClose _ _ q19
      let q21 := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => ρ.2.dial.I.l) q11 (fixed ℕ) q20
      have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → Production) (q27 : Rep q25 z.p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q26
        (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.dial.I.L) _ (fixed ℝ) _ q28 (@Transfer.tr_std q25 Type ℝ) :); (Transfer.doneBase q25 _ q29 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Production) q30 :)
      have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q39 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((showing z v).p) _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 ((showing z v).p)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z v).f) _ (fun i => Production.frame (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q8 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.l._proof_1 (input z v)) _ q9 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q21) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q21 _ _ (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_read _ _ _ _ q11 _ q20 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5)))) :);
        have q23 := (Transfer.tr_eq _ _ (FQ.Input.l (input z v)) (hnatCast q21) _ _ q10 q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.L._proof_1 (input z v)) _ q9 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q33 :); have q35 := (Transfer.tr_eq _ _
        (FQ.Input.L (input z v)) _ _ _ q24 q34 :); have q37 := (fun (q36 : ShelfModel.Sample) => q0 (q2 (q5.run q36)) :); have q38 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q23 q35) q37 :); (Transfer.doneBase q5.stage _ q38 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q41 :)
      exact Transfer.doneClose _ _ q43); intro P); exact ⟨rfl,rfl⟩

end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
