-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Cutout
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Reservations

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Playhouse

variable (z : Playhouse) [z.OffBook]

lemma curtain : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Curtained (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))) := by
  have a : z.high.overhead ≤ z.fader := by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                            let q5 := Tropic.Step.one q4
                                            have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 50) q5) (@Iff.refl _) q2
                                            have q7 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                            let q9 := Q 510000000
                                            have q10 := Tropic.Op.subRow q4 (Params.overhead (high z)) (fader z)
                                            have q11 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z)))
                                                                                  (Tropic.fork q4 3 (fun h => (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))))
                                                                                  (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9
                                              (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9))) }) 5 (Tropic.Op.sub q4 (Params.overhead (high z)) (fader z)) 19 rfl rfl
                                            have q12 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z)))
                                                                                  (Tropic.fork q4 3 (fun h => (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))))
                                                                                  (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9
                                              (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9))) }) 6 (fader z) 19 rfl rfl
                                            have q13 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z)))
                                                                                  (Tropic.fork q4 3 (fun h => (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))))
                                                                                  (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9
                                              (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9))) }) 2 (Params.overhead (high z)) 19 rfl rfl
                                            have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q10)
                                            have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 8 _ 19 rfl rfl) _ _ q12 (@Tropic.Op.subRow q4 _ _))
                                            have q16 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z)))
                                                                                  (Tropic.fork q4 3 (fun h => (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))))
                                                                                  (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9
                                              (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9))) }) 9 (Tropic.Op.sub q4 (Ej 0) (Ej 75)) 19 rfl rfl
                                            have q17 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z)))
                                                                                  (Tropic.fork q4 3 (fun h => (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))))
                                                                                  (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9
                                              (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9))) }) 8 (Ej 75) 19 rfl rfl
                                            have q18 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z)))
                                                                                  (Tropic.fork q4 3 (fun h => (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))))
                                                                                  (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9
                                              (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9))) }) 10 (Ej 0) 19 rfl rfl
                                            have q19 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 (Tropic.Op.subRow q4 (Ej 0) (Ej 75))
                                            have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 11 _ 19 rfl rfl) q9 _ (@Tropic.spot_intro q4 _ 1 q9 19 rfl rfl) _ _ q18 (@Tropic.Op.subRow q4 _ q9))
                                            have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
                                            have q28 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z)))
                                                                                  (Tropic.fork q4 3 (fun h => (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))))
                                                                                  (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9
                                              (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9))) }) 7 (Tropic.Op.sub q4 (fader z) (Ej 75)) 19 rfl rfl
                                            have q29 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) (@fader_eq z qi1))
                                            have q30 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 75))) (Tropic.Op.leSub q4 (Ej 0) (Ej 75)) (@And.left _ _ (@Ej_trigger _))
                                            have q31 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q9)) (Tropic.Op.eqSub q4 (Ej 0) q9) (And.left (And.right (Ej_trigger 0)))
                                            have q32 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z)))
                                                                                  (Tropic.fork q4 3 (fun h => (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))))
                                                                                  (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9
                                              (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9))) }) 11 (Tropic.Op.sub q4 (Ej 0) q9) 19 rfl rfl
                                            have q33 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q32 (Tropic.Step.of_zero _ _ false q31)
                                            have q34 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q16 q30) (Tropic.Pack.spot (Nat.pow 19 11)) q33
                                            have q35 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q28 q29) _ q34
                                            have q38 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
                                            have q39 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 400000000) q9 q5) (@Iff.refl _) (Q_gap q38)
                                            have q41 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z)))
                                                                                  (Tropic.fork q4 3 (fun h => (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))))
                                                                                  (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9
                                              (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9))) }) 0 q5 19 rfl rfl
                                            have q42 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 400000000) (Scale.v (high z).u)) (Scale.v (high z).r))
                                            have q43 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q42)
                                            have q46 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z)))
                                                                                  (Tropic.fork q4 3 (fun h => (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))))
                                                                                  (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9
                                              (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9))) }) 1 q9 19 rfl rfl
                                            have q47 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z)))
                                                                               (Tropic.fork q4 3 (fun h => (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))))
                                                                               (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9
                                              (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                                            have q49 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (high z).u) (high z).bar q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps _)))
                                            have q50 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z)))
                                                                                  (Tropic.fork q4 3 (fun h => (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))))
                                                                                  (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9
                                              (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9))) }) 3 ((high z).bar) 19 rfl rfl
                                            have q51 := Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ q41 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.rightMark q4 _ _ _ q42)
                                            have q52 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z)))
                                                                               (Tropic.fork q4 3 (fun h => (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))))
                                                                               (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9
                                              (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) 19 rfl rfl
                                            have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q50 q49 q7 _ q51 q52
                                            have q54 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (high z).r) (Scale.v (high z).h) q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                                            have q55 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 19 rfl rfl) _ _ q41 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q54) (@Tropic.Mag.leftMark q4 _ _ _
                                              (Tropic.Mag.leftMark _ _ _ _ q42))
                                            have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ (@Tropic.spot_intro q4 _ 4 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q7 _ q55
                                              (@Tropic.checked q4 _ _ 19 rfl rfl)
                                            have q58 := fun (q1 : ¬Params.overhead (high z) ≤ fader z) => have q24 := (fun (q22 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Params.overhead (high z)) (fader z))) => q1 (@Iff.mpr _ _
                                              (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q22)) :); have q25 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q11 (Classical.byContradiction q24) :); have q37 := (fun (q8 : ¬Tropic.Cmp q4
                                              (Tropic.Step.two q4) q9 (Params.overhead (high z))) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q8)
                                              (Tropic.Pack.spot (Nat.pow 19 5)) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q21) _ q26 :); (Tropic.Lin.finish q4
                                              ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Params.overhead (high z))) (Tropic.fork q4 3 (fun h =>
                                                   (high z).bar) (Tropic.fork q4 4 (fun h => Scale.v (high z).h) fun h => Tropic.Op.sub q4 (Params.overhead (high z)) (fader z)))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => fader z)
                                              (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (fader z) (Ej 75)) fun h => Ej 75)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 75)) (Tropic.fork q4 10 (fun h => Ej 0) fun h =>
                                              Tropic.Op.sub q4 (Ej 0) q9))) }) true q9 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q4 _ 1 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))))
                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q35) 0 (@Tropic.checked q4 _ _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q9)
                                              (@And.left _ _ (@Q_large _))) :) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39) :);
                                              have q44 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q41 (And.right (Params.overhead_mod (high z))) q40 q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.weak q4 _ _ _ q9 _
                                              (@Tropic.spot_intro q4 _ 1 q9 19 rfl rfl) _ _ q13 (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q39) (@Tropic.Mag.twoMark q4 _)) :);
                                              have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q46 q39 q7 _ q45 q47 :); have q57 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q53) q56 :); (Tropic.Mag.finish _ _ q57 :)
                                            exact Classical.byContradiction q58)
  have b := z.fold_covers
  have c := z.trim_covers.le
  (suffices q0 : ∀ (P : Production), (@LE.le ℝ _ (@Kit.surcharge P.K _ (Params.overhead._proof_2 ⟨⟨PUnit.unit, P.toStationField⟩, P.kit⟩) P.kit) (Nat.cast (Scenery.N P.toScenery))) → (Scenery.tix P.toScenery + Nat.cast
     (Scenery.N P.toScenery) ^ 10 ≤ Nat.cast P.dial.n * Scenery.fold P.toScenery) → (@LE.le ℝ Real.instPreorder.toLE (Scenery.tix P.toScenery + P.dial.s ^ 5) (Scenery.trim P.toScenery)) → Scenery.Curtained P.toScenery from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q7 := sceneOf z.p
      let q16 := fixed ℝ
      let q24 := fader z ^ 10
      have q28 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 10 (fader z)
      have q33 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (n z)) (fold z)
      let q44 := frost z ^ 5
      have q48 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 5 (frost z)
      have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q70 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 z.p) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q7 _ (fun i => (q2 (q5.run i)).toScenery) (@Transfer.Prog.models_empty q5.stage) q9 :);
        have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q7) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((high z).k) _ (fun i => (q2 (q5.run i)).toStationField)
        (@Transfer.Prog.models_empty q5.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_3 q7) _ q10 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (NF.kits (high z).k) _ ((high z).kit) _
        (fun i => (q2 (q5.run i)).kit) q12 q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.overhead._proof_3 (high z)) _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Params.overhead (high z)) _
        (fun i => Kit.surcharge (q2 (q5.run i)).kit) (@Transfer.Prog.models_empty q5.stage) q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
        (Rep.reidx q3 q5) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (fader._proof_1 z) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (fader z) _ (fun i => Nat.cast (Scenery.N (q2
        (q5.run i)).toScenery)) q17 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q69 := (fun (q22 : Reidx q5.stage) (q23 : ∀ (i : ShelfModel.Sample), Kit.surcharge (q2 (q5.run
        (q22.run i))).kit ≤ Nat.cast (Scenery.N (q2 (q5.run (q22.run i))).toScenery)) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage)
        (Rep.reidx (Rep.reidx q3 q5) q22) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (tix._proof_1 z) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (tix z) _ (fun i => Scenery.tix (q2 (q5.run
        (q22.run i))).toScenery) (@Transfer.Prog.models_empty q22.stage) q26 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ q28 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q16 _ _ _ _ (@Transfer.Prog.models_empty q22.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q16 (fader._proof_1 z) _ q25)) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q24 _ ((fun i => Nat.cast (Scenery.N (q2 (q5.run
        (q22.run i))).toScenery) ^ 10 : (ShelfModel.Sample → ℝ)) :) q27 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (tix z) q24) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q16 _ (tix z + q24) _ (fun i => Scenery.tix (q2 (q5.run (q22.run i))).toScenery + Nat.cast (Scenery.N (q2 (q5.run (q22.run i))).toScenery) ^ 10 :) (@Transfer.Prog.models_empty q22.stage) q31 :);
        have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q7 _ _ (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q5) q22)))) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n z) _ (fun i => (q2 (q5.run
        (q22.run i))).dial.n) (@Transfer.Prog.models_empty q22.stage) q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (n z)) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _
        (hnatCast (n z)) _ (fun i => Nat.cast (q2 (q5.run (q22.run i))).dial.n) (@Transfer.Prog.models_empty q22.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (fold._proof_1 z) _ q25 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (fold z) _ (fun i => Scenery.fold (q2 (q5.run (q22.run i))).toScenery) q37 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (hnatCast (n z) * fold z) _
        (fun i => Nat.cast (q2 (q5.run (q22.run i))).dial.n * Scenery.fold (q2 (q5.run (q22.run i))).toScenery) q32 (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q39) :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q40 :);
        have q68 := (fun (q42 : Reidx q22.stage) (q43 : (∀ (i : ShelfModel.Sample), Scenery.tix (q2 (q5.run (q22.run (q42.run i)))).toScenery + Nat.cast (Scenery.N (q2 (q5.run (q22.run (q42.run i)))).toScenery) ^ 10 ≤ Nat.cast (q2 (q5.run
        (q22.run (q42.run i)))).dial.n * Scenery.fold (q2 (q5.run (q22.run (q42.run i)))).toScenery :)) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q22.run (q42.run i))))
        (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q22) q42) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (tix._proof_1 z) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _
        (tix z) _ (fun i => Scenery.tix (q2 (q5.run (q22.run (q42.run i)))).toScenery) (@Transfer.Prog.models_empty q42.stage) q46 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (frost._proof_1 z) _ q45 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (frost z) _ (fun i => (q2 (q5.run (q22.run (q42.run i)))).dial.s) (@Transfer.Prog.models_empty q42.stage) q49 :);
        have q51 := (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q44 _ (fun i => (q2 (q5.run (q22.run (q42.run i)))).dial.s ^ 5 :) q47 q51 :);
        have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (tix z) q44) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (tix z + q44) _ (fun i => Scenery.tix (q2 (q5.run (q22.run
        (q42.run i)))).toScenery + (q2 (q5.run (q22.run (q42.run i)))).dial.s ^ 5 :) (@Transfer.Prog.models_empty q42.stage) q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (trim._proof_1 z) _ q45 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (trim z) _ (fun i => Scenery.trim (q2 (q5.run (q22.run (q42.run i)))).toScenery) q54 q55 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :);
        have q67 := (fun (q58 : Reidx q42.stage) (q59 : (∀ (i : ShelfModel.Sample), Scenery.tix (q2 (q5.run (q22.run (q42.run (q58.run i))))).toScenery + (q2 (q5.run (q22.run (q42.run (q58.run i))))).dial.s ^ 5 ≤ Scenery.trim (q2 (q5.run
        (q22.run (q42.run (q58.run i))))).toScenery :)) => have q62 := (fun (q60 : ShelfModel.Sample) => q0 _ (q23 (q42.run (q58.run q60))) (q43 (q58.run q60)) (q59 q60) :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q22) q42) q58 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q22.run (q42.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q63 :);
        have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => Scenery.Curtained ρ.2.toScenery) _ _ q64 :); (Transfer.doneBase q58.stage _ (Transfer.finish _ _ q65 q62) :) :); (Transfer.dischargeProof _ _ _ c _ q57 q67 :) :);
        (Transfer.dischargeProof _ _ _ b _ q41 q68 :) :); (Transfer.dischargeProof _ _ _ a _ q21 q69 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q70 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q72 :)
      exact Transfer.doneClose _ _ q74); clear a b c; intro P a b c)
  exact ⟨a,b,c⟩

lemma master_mem : z.master ≤ z.fader := by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1
                                             have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                             let q5 := Tropic.Step.one q4
                                             have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 50) q5) (@Iff.refl _) q2
                                             have q7 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                             let q8 := Ej 75
                                             let q9 := Q 510000000
                                             let q10 := Tropic.Op.sub q4 (Ej 0) q8
                                             let q11 := (high z).bar
                                             let q12 := Scale.v (high z).h
                                             let q13 := Scale.v (high z).G
                                             let q14 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 10 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h =>
                                                                                Tropic.Step.cost q4 (Ej 50)) (Tropic.fork q4 3 (fun h => Ej 50) fun h => q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Ej 0) q9)
                                                                                (Tropic.fork q4 6 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) (Ej 50))) (Tropic.fork q4 8 (fun h => q10) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4
                                                                                (bar z ^ 2) (fader z)) fun h => fader z)))) (Tropic.fork q4 15 (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => bar z ^ 2) fun h => Tropic.Op.sub q4
                                               (fader z) q8) (Tropic.fork q4 13 (fun h => q11) (Tropic.fork q4 14 (fun h => Tropic.Step.cost q4 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R))) (Tropic.fork q4 18 (Tropic.fork q4 16
                                               (fun h => q12) (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q12) fun h => q13)) (Tropic.fork q4 19 (fun h => Scale.v (EjS 50)) (Tropic.fork q4 20 (fun h => Tropic.Op.sub q4 q11
                                               (Scale.v StageSize.R)) fun h => Tropic.Op.sub q4 q13 (Scale.v (EjS 50)))))) }
                                             have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q14 0 q5 21 rfl rfl)
                                             have q16 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q14 2 _ 21 rfl rfl) (Tropic.Mag.rootMark q4 (Ej 50))
                                             have q17 := Tropic.Mag.ofUnit q4 q14 (Ej 50) (Tropic.Pack.spot (Nat.pow 21 0)) q15
                                             have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 5 _ 21 rfl rfl) q9 _ (Tropic.spot_intro q4 q14 4 q9 21 rfl rfl) _ _
                                               (@Tropic.spot_intro q4 q14 6 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ q9))) _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 7 _ 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3
                                               (Ej 50) 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 6 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                             have q20 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q9)) (Tropic.Op.eqSub q4 (Ej 0) q9) (And.left (And.right (Ej_trigger 50)))
                                             have q21 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q4 q14 5 _ 21 rfl rfl) (Tropic.Step.of_zero _ _ false q20)
                                             have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q19) (Tropic.Pack.spot (Nat.pow 21 5)) q21
                                             have q24 := Tropic.spot_intro q4 q14 7 (Tropic.Op.sub q4 (Ej 0) (Ej 50)) 21 rfl rfl
                                             have q25 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 50))) (Tropic.Op.leSub q4 (Ej 0) (Ej 50)) (@And.left _ _ (Ej_trigger 50))
                                             have q28 := fun (q18 : ¬Tropic.Promo q4 true q9 (Ej 50)) => have q23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 3 (Ej 50) 21 rfl rfl) q18 :);
                                               have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 q25) :);
                                               (Tropic.Lin.finish q4 q14 true q9 true (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q4 q14 4 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.spot (Nat.pow 21 5)))
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q26) 0
                                                  (@Tropic.checked q4 q14 _ 21 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q9) (@And.left _ _ (@Q_large _))) :)
                                             have q29 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q28)
                                             have q30 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
                                             have q31 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 400000000) q9 q5) (@Iff.refl _) (Q_gap q30)
                                             let q32 := Tropic.Step.two q4
                                             have q33 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q4 q14 4 q9 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 (Ej 50) 21 rfl rfl) q29 (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.twoMark q4
                                               (Ej 50))
                                             have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q10 _ (@Tropic.spot_intro q4 q14 8 q10 21 rfl rfl) q8 _ (Tropic.spot_intro q4 q14 1 q8 21 rfl rfl) _ _
                                               (@Tropic.spot_intro q4 q14 6 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ q8))) _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 5 _ 21 rfl rfl) q9 _
                                               (Tropic.spot_intro q4 q14 4 q9 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 6 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ q9))
                                             have q37 := Tropic.spot_intro q4 q14 11 (bar z ^ 2 :) 21 rfl rfl
                                             have q38 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (high z).u) q11 q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
                                             have q39 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q14 13 q11 21 rfl rfl) _ _ q37 _ rfl (Tropic.Step.cmp_z _ _ _ _ q38)
                                             have q40 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 50) (Scale.v StageSize.R)) q12) _ q39
                                             have q41 := Tropic.spot_intro q4 q14 14 (Tropic.Step.cost q4 (Scale.v StageSize.R)) 21 rfl rfl
                                             have q42 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 50) (Scale.v StageSize.R)) q12)
                                             have q43 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q42)
                                             have q44 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q41 q43) 2
                                             have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q14 _ _ q15) _ (Tropic.Mag.plus _ _ _ _ q40 _ q44)
                                             have q46 := Tropic.spot_intro q4 q14 15 (Scale.v StageSize.R) 21 rfl rfl
                                             have q48 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q11 _) (@And.left _ _ (@facts z)))
                                             have q49 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q4 q14 20 _ 21 rfl rfl) q48
                                             let q52 := Tropic.Step.zero q4
                                             have q53 := And.right (And.right (Settings.gaps ((high z).toSettings)))
                                             have q54 := @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 q52 q11) (And.left q53)
                                             have q56 := fun (q47 : ¬Tropic.Promo q4 true q11 (Scale.v StageSize.R)) => have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))
                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q46 q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ q11 _
                                               (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 20 _ 21 rfl rfl) _ _ q46 q11 _ (Tropic.spot_intro q4 q14 13 q11 21 rfl rfl) (@Tropic.Op.subRow q4 q11 _))) _ q50 :);
                                               (Tropic.Lin.finish q4 q14 true q11 true (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.spot_intro q4 q14 13 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 21 20)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20))))) q51 0 (@Tropic.checked q4 q14 _ 21 rfl rfl) q54 :)
                                             have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
                                             have q58 := Tropic.Step.cmp_link _ q32 _ _ q57 (Tropic.Step.cmp_z _ _ _ _ q38)
                                             have q59 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 50) (Scale.v StageSize.R)) q12)
                                             have q60 := Tropic.Mag.weak _ _ _ q32 _ _ q46 _ _ q41 (Tropic.Step.cost_lb q4 (Scale.v StageSize.R)) q58 q59
                                             have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q60 2) _ (@Tropic.Mag.times q4 q14 _ _ (@Tropic.Mag.weak q4 q14 _ q32 q11 _ (Tropic.spot_intro q4 q14 13 q11 21 rfl rfl) _ _ q46 q57
                                               (Tropic.Step.cmp_z _ _ _ _ q38) q59) 2)
                                             have q62 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 75 rfl)
                                             have q63 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 50) q8 q5) (@Iff.refl _) q62
                                             have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 9 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 10 _ 21 rfl rfl) _ _ q37
                                               (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 12 _ 21 rfl rfl) q8 _ (Tropic.spot_intro q4 q14 1 q8 21 rfl rfl) _ _
                                               (@Tropic.spot_intro q4 q14 10 _ 21 rfl rfl) (@Tropic.Op.subRow q4 _ q8)))
                                             have q67 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 8 q10 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 6 (Ej 0) 21 rfl rfl)
                                               (Tropic.Op.subRow q4 (Ej 0) q8)
                                             have q68 := Tropic.Lin.rzPlus _ _ _ q67 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 5 _ 21 rfl rfl) q9 _ (Tropic.spot_intro q4 q14 4 q9 21 rfl rfl) _ _
                                               (Tropic.spot_intro q4 q14 6 (Ej 0) 21 rfl rfl) (@Tropic.Op.subRow q4 _ q9)))
                                             have q69 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q68)
                                             have q75 := Tropic.spot_intro q4 q14 12 (Tropic.Op.sub q4 (fader z) q8) 21 rfl rfl
                                             have q76 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q8) (@fader_eq z qi1))
                                             have q79 := fun (q77 : ¬Tropic.Good q4 true false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q52 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q77)
                                             have q80 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q14 4 q9 21 rfl rfl) (Classical.byContradiction q79)
                                             have q81 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 4)) q80 (Tropic.Pack.spot (Nat.pow 21 5)) (@Tropic.Lin.ofGood q4 q14 _ q10 _ _ _ (@Tropic.spot_intro q4 q14 5 _ 21 rfl rfl)
                                               (Tropic.Step.of_zero _ _ false q20))
                                             have q82 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q75 q76) _ q81
                                             have q93 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 13)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))
                                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) 2))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))))) 21 rfl rfl
                                             have q95 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v StageSize.R) q12 q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                                             have q96 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q4 q14 16 q12 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 17 _ 21 rfl rfl) (Tropic.Step.cost_lb q4 q12)
                                               (Tropic.Step.cmp_z _ _ _ _ q95) q59
                                             have q97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q14 _ q12 _ (@Tropic.spot_intro q4 q14 17 _ 21 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q12 q42)) _ q96
                                             have q98 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q14 _ _ q15) _ q97
                                             have q99 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 16 q12 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                               (@Settings.on_h _))) q7 _ q98 (@Tropic.checked q4 q14 _ 21 rfl rfl)
                                             have q100 := @Iff.mp _ (¬Tropic.Cmp q4 q12 q13 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G _)))
                                             have q101 := Tropic.spot_intro q4 q14 19 (Scale.v (EjS 50)) 21 rfl rfl
                                             have q104 := Tropic.Lin.ofGood _ _ false q13 true _ _ (@Tropic.spot_intro q4 q14 21 _ 21 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q13 _) rfl)
                                             have q107 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have q108 := And.left (Settings.on_sharp ((high z).toSettings))
                                             have q109 := @Iff.mp _ (¬Tropic.Cmp q4 q32 q13 q5) (Iff.refl (¬Grow 2 (Scale.v (high z).sharp) 1)) q108
                                             have q111 := fun (q102 : ¬Tropic.Cmp q4 q32 q13 (Scale.v (EjS 50))) => have q103 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q101 q102 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 21 19))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 21))) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ q13 _
                                               (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 21 _ 21 rfl rfl) _ _ q101 q13 _ (Tropic.spot_intro q4 q14 18 q13 21 rfl rfl) (@Tropic.Op.subRow q4 q13 _))) _ q105 :);
                                               (Tropic.Lin.finish q4 q14 false q13 true (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.spot_intro q4 q14 18 q13 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 21 21)) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 21))))) q106 0 (@Tropic.checked q4 q14 _ 21 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q109) :)
                                             have q112 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) (Tropic.Step.cmp_z _ _ _ _ q109)
                                             have q113 := Tropic.Mag.weak _ _ _ _ _ _ q101 _ _ (Tropic.spot_intro q4 q14 0 q5 21 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q112 (@Tropic.Mag.leftMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q42))
                                             have q114 := Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.weak q4 q14 _ q32 q13 _ (Tropic.spot_intro q4 q14 18 q13 21 rfl rfl) _ _ q101 (Classical.byContradiction q111)
                                               (Tropic.Step.cmp_z _ _ _ _ q109) q59)
                                             have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 18 q13 21 rfl rfl) q100 q7 _ q114 (@Tropic.checked q4 q14 _ 21 rfl rfl)
                                             have q121 := Tropic.spot_intro q4 q14 5 (Tropic.Op.sub q4 (Ej 0) q9) 21 rfl rfl
                                             have q122 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q121 (Tropic.Step.of_zero _ _ true q20)
                                             have q125 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 (Ej 0) q8) (@And.left _ _ (@Ej_trigger _))
                                             have q126 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q14 8 q10 21 rfl rfl) q125
                                             have q127 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q126 (Tropic.Pack.spot (Nat.pow 21 5)) q21
                                             have q131 := fun (q124 : ¬Tropic.Promo q4 true q9 q8) => have q128 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q8 21 rfl rfl) q124 :);
                                               have q129 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ q9 _ q68) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) q128 :);
                                               (Tropic.Lin.finish q4 q14 true q9 true (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q4 q14 4 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Lin.plus _ _ _ _ _ q129 _ q127) 0
                                                  (@Tropic.checked q4 q14 _ 21 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q52 q9) (@And.left _ _ (@Q_large _))) :)
                                             have q132 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q131)
                                             have q138 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))))) 21 rfl rfl
                                             have q140 := fun (q1 : ¬master z ≤ fader z) => have q72 := (fun (q70 : (¬Tropic.Good q4 true false (Tropic.Op.sub q4 (bar z ^ 2) (fader z)) :)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _)
                                               (@Tropic.Step.sign_cover q4 _ q70)) :); have q73 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q14 9 _ 21 rfl rfl) (Classical.byContradiction q72) :); have q117 := (fun
                                               (q36 : Tropic.Cmp q4 q32 q8 q10) => have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 8 q10 21 rfl rfl) q36
                                               (Tropic.Step.cmp_z _ _ _ _ q63) q59 :); have q87 := (fun (q84 : Tropic.Good q4 true false q10) => have q85 := (Tropic.Step.sign_zero _ _ q84 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ q8)
                                               (@And.left _ _ (@Ej_trigger _))) :); (Tropic.Step.cmp_link _ _ _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q63) q85 :) :); have q89 := (fun (q65 : (¬Tropic.Cmp q4 q32 q10 (bar z ^ 2) :)) =>
                                               have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q37 q65) (Tropic.Pack.spot (Nat.pow 21 9)) q73 :);
                                               have q83 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q69 _ q74) _ q82 :); (Tropic.Lin.finish q4 q14 true q10 false (Tropic.Pack.spot (Nat.pow 21 8))
                                               (Tropic.spot_intro q4 q14 8 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5))
                                               (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.spot
                                               (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))))) q83 0
                                               (@Tropic.checked q4 q14 _ 21 rfl rfl) q87 :) :); have q90 := (Tropic.Step.cmp_link _ _ _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q63) :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q4 q14 8 q10 21 rfl rfl) _ _ q37 (Classical.byContradiction q89) q90 q59 :); have q92 := (Tropic.Mag.plus _ _ _ _ q61 _ (Tropic.Mag.plus _ _ _ _ q64 _ q91) :);
                                               have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q8 21 rfl rfl) q63 q7 _ (Tropic.Mag.plus _ _ _ _ q45 _ q92) q93 :);
                                               have q116 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q94 q99) q115 :); (Tropic.Mag.finish _ _ q116 :) :); have q118 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                               (Tropic.spot_intro q4 q14 8 q10 21 rfl rfl) q117 :); have q119 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q35) (Tropic.Pack.spot (Nat.pow 21 8)) q118 :); have q134 := (fun
                                               (q34 : ¬Tropic.Cmp q4 q32 q8 q9) => have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q14 4 q9 21 rfl rfl) q34 :); have q123 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q120 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q122 :); (Tropic.Lin.finish q4 q14 true q8 true (Tropic.Pack.spot (Nat.pow 21 1))
                                               (Tropic.spot_intro q4 q14 1 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
                                               (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot
                                               (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Lin.plus _ _ _ _ _ q119 _ q123) 0 (@Tropic.checked q4 q14 _ 21 rfl rfl) q132 :) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q4 q14 1 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 4 q9 21 rfl rfl) (Classical.byContradiction q134) (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.twoMark q4 (Ej 50)) :);
                                               have q136 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q14 _ _ _ _ (@Tropic.spot_intro q4 q14 3 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 2 _ 21 rfl rfl) (@Tropic.Step.cost_lb q4 _)
                                               (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.twoMark q4 _)) _ (Tropic.Mag.plus _ _ _ _ q33 _ q135) :); have q137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q17 _ q16) _ q136 :);
                                               have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q8 21 rfl rfl) q63 q7 _ q137 q138 :); (Tropic.Mag.finish _ _ q139 :)
                                             exact Classical.byContradiction q140)

end Playhouse

variable [PrismAPI] [Spectrum.WAPI]

namespace Advert
variable {z : Playhouse} [z.OffBook] {v : View}
  {f : Advert z} {k : z.Ticket} {e h : ℝˢ}

theorem Keeps.sharp (s : f.Keeps v k e h) (fit : f.Fit)
    (y : f.y ≤ f.s.mu) (l : f.total ≤ e) :
    (z.showing v).Sharp k := by
  refine ⟨f.total + hcard z.Pod * (2/(z.n : ℝˢ)) + 1/z.n, ?_, ?_⟩
  · have t := fit.span.2.2.1.trans z.master_mem
    have nn j := (fit.range j).1
    have c := z.curtain
    have d := z.score
    have p := s.stamp
    (suffices q0 : ∀ (P : Production), ∀ {x20 : Flyer P.toScenery}, (@LE.le ℝ Real.instPreorder.toLE x20.s.t (Nat.cast (Scenery.N P.toScenery))) → (∀ (j : Scenery.Pad P.toScenery), OfNat.ofNat
       (nat_lit 0) ≤ x20.x j) → Scenery.Curtained P.toScenery → Score (Gate.Theater.P (Scenery.theater P.toScenery)) P.K0 → ∀ {k : P.U}, Flyer.Print x20 (P.item k).sku
       (Scenery.tix P.toScenery) → x20.y ≤ x20.s.t * Band.ell x20.s.toBand → Gate.Theater.Limit (Program.script P.toProgram).toTheater (Production.shard P) ((Program.script P.toProgram).item k)
       (∑ j : Scenery.Pad P.toScenery, x20.x j + Nat.cast (Nat.card (Scenery.Pad P.toScenery)) * (Nat.cast (nat_lit 2) / Nat.cast P.dial.n) + OfNat.ofNat (nat_lit 1) / Nat.cast P.dial.n) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Production
        let q10 := Playhouse.Adverts z
        have q11 := @_root_.OAI.NumberTheory.EllipticRank.Casting.Advert.s._proof_1 z f
        let q16 := fixed ℝ
        let q24 := Playhouse.Pod z
        have q63 := @_root_.OAI.NumberTheory.EllipticRank.Casting.Advert.y._proof_1 z f
        have q66 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t (Advert.s f)) (Slot.ell (Advert.s f))
        let q81 : (Hy ℝ) := hnatCast (hcard q24)
        have q82 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q83 : (Hy ℝ) := hnatCast (Playhouse.n z)
        let q84 := 2 / q83
        let q85 := q81 * q84
        let q86 := total f + q85
        let q87 := 1 / q83
        have q93 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard q24)
        have q100 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 2 q83
        have q102 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n z)
        have q113 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q83
        let q117 := q86 + q87
        have q141 := fun (q1 : ShelfModel.Stage) => have q139 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q137 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q135 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Flyer (q2 (q5.run (q7.run i))).toScenery) (q9 : Rep q7.stage f q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2
          (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ q8 q12 q9 :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (Advert.s f) _ (fun i => (q8 i).s) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q13) :);
          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (Advert.s f)) _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Slot.t (Advert.s f)) _ (fun i => (q8 i).s.t)
          (@Transfer.Prog.models_empty q7.stage) q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fader._proof_1 z) _ q12 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Playhouse.fader z) _ (fun i =>
          Nat.cast (Scenery.N (q2 (q5.run (q7.run i))).toScenery)) q17 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q134 := (fun (q21 : Reidx q7.stage) (q22 : ∀ (i : ShelfModel.Sample), (q8
          (q21.run i)).s.t ≤ Nat.cast (Scenery.N (q2 (q5.run (q7.run (q21.run i)))).toScenery)) => have q40 := (fun (q23 : Obj.El q24) (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run (q7.run (q21.run
          (q25.run i))))).toScenery) (q27 : Rep q25.stage q23 q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℝ 0) :);
          have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q21) q25 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing z View.high).p) _ (fun i => q2 (q5.run (q7.run (q21.run
          (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q24 _ (fun i => Scenery.Pad (q2 (q5.run (q7.run (q21.run (q25.run i))))).toScenery) (@Transfer.Prog.models_empty q25.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q16 _ (fun i => ℝ) q32 (@Transfer.tr_std q25.stage Type ℝ) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@x._proof_1 z f) _ (@Transfer.Prog.models_push _ _ _ q10 _ f _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q25.stage) q29) (@Rep.reidx _ q10 _ f _ (@Rep.reidx _ q10 _ f q8 q9 q21) q25)) :); have q35 := (@Transfer.Prog.models_push q25.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q24 q16) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty q24) q16) (x f) (fun i => ⟨⟨PUnit.unit, Scenery.Pad (q2 (q5.run (q7.run (q21.run (q25.run i))))).toScenery⟩, ℝ⟩) (fun i => (q8 (q21.run (q25.run i))).x) q33 q34 :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q24 _ q23 _ q26 q35 q27 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q24 q16 (x f) q23) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q16 _ (ieval (x f) q23) _ (fun i => (q8 (q21.run (q25.run i))).x (q26 i)) q28 q37 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :) :); have q41 := (@Transfer.tr_all q21.stage q24 (fun i => Scenery.Pad (q2
          (q5.run (q7.run (q21.run i)))).toScenery) (fun j => 0 ≤ ieval (x f) j) (fun i j => 0 ≤ (q8 (q21.run i)).x j) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx q3 q5) q7) q21))) q40 :); have q133 := (fun (q42 : Reidx q21.stage) (q43 : ∀ (i : ShelfModel.Sample) (j : Scenery.Pad (q2 (q5.run (q7.run (q21.run
          (q42.run i))))).toScenery), 0 ≤ (q8 (q21.run (q42.run i))).x j) => have q131 := (fun (q44 : Reidx q42.stage) (q45 : ∀ (i : ShelfModel.Sample), Scenery.Curtained (q2 (q5.run (q7.run (q21.run (q42.run (q44.run i)))))).toScenery) =>
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q21.run (q42.run (q44.run i)))))) (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q21) q42) q44) :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => Score (Gate.Theater.P (Scenery.theater ρ.2.toScenery)) ρ.2.K0) _ _ q46 :); have q130 := (fun (q48 : Reidx q44.stage)
          (q49 : ∀ (i : ShelfModel.Sample), Score (Gate.Theater.P (Scenery.theater (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run i))))))).toScenery)) (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run i))))))).K0) =>
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run i))))))) (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ q4 _ z.p _
          (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q21) q42) q44) q48) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.U) _ _ q50 :); have q57 := (Rep.reidx
          (@Rep.reidx _ q10 _ f _ (@Rep.reidx _ q10 _ f _ (@Rep.reidx _ q10 _ f q8 q9 q21) q42) q44) q48 :); have q128 := (fun (q52 : Reidx q48.stage) (q53 : (i : ShelfModel.Sample) → (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run
          (q52.run i)))))))).U) (q54 : Rep q52.stage k q53) => have q55 := (Rep.reidx (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q21) q42) q44) q48) q52 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run i)))))))) (@Transfer.Prog.models_empty q52.stage) q55 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ (fun i => q8 (q21.run (q42.run (q44.run (q48.run (q52.run i)))))) q56 (Rep.reidx q57 q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2.U) (Playhouse.Tickets z) _ k _ q53 q58 q54 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.Print ρ.1.2 (ρ.1.1.2.item ρ.2).sku (Scenery.tix ρ.1.1.2.toScenery)) _ _ q59 :); have q127 := (fun
          (q61 : Reidx q52.stage) (q62 : ∀ (i : ShelfModel.Sample), Flyer.Print (q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run i))))))) ((q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run i))))))))).item
          (q53 (q61.run i))).sku (Scenery.tix (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run i))))))))).toScenery)) => have q64 := (Transfer.Prog.rep_read _ _ _ _ _ q63 _
          (@Transfer.Prog.models_push _ _ _ q10 _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ q4 _ z.p _ q55 q61)) (@Rep.reidx _ q10 _ f _
          (Rep.reidx q57 q52) q61)) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Advert.y f) _ (fun i => (q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run i))))))).y)
          (@Transfer.Prog.models_empty q61.stage) q64 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ q11 _ (@Transfer.Prog.models_push _ _ _ q10 _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _
          (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ q4 _ z.p _ q55 q61)) (@Rep.reidx _ q10 _ f _ (Rep.reidx q57 q52) q61)) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (Advert.s f) _ (fun i =>
          (q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run i))))))).s) (@Transfer.Prog.models_empty q61.stage) q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (Advert.s f)) _ q68 :);
          have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Slot.t (Advert.s f)) _ (fun i => (q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run i))))))).s.t) (@Transfer.Prog.models_empty q61.stage) q69 :);
          have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (Advert.s f)) _ q68 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (Advert.s f)) _ (fun i => (q8 (q21.run (q42.run (q44.run
          (q48.run (q52.run (q61.run i))))))).s.toBand) (@Transfer.Prog.models_empty q61.stage) q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I (Advert.s f))) _ q72 :); have q74 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q16 _ (Slot.ell (Advert.s f)) _ (fun i => Band.ell (q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run i))))))).s.toBand) q70 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Slot.mu
          (Advert.s f)) _ (fun i => (q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run i))))))).s.t * Band.ell (q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run i))))))).s.toBand) q65
          (Transfer.Prog.rep_read _ _ _ _ _ q66 _ q74) :); have q76 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q75 :); have q126 := (fun (q77 : Reidx q61.stage) (q78 : ∀ (i : ShelfModel.Sample), (q8 (q21.run (q42.run
          (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))).y ≤ (q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))).s.t * Band.ell (q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run
          (q77.run i)))))))).s.toBand) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing z v).p) _ (fun i => q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run
          (q77.run i)))))))))) (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q55 q61) q77) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.U) (Performance.U
          (Playhouse.showing z v)) _ k _ (fun i => q53 (q61.run (q77.run i))) q79 (Rep.reidx (@Rep.reidx _ _ _ k q53 q54 q61) q77) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run
          (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))))) (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q55 q61) q77) :); have q89 := (Rep.reidx (@Rep.reidx _ q10 _ f _
          (Rep.reidx q57 q52) q61) q77 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ (fun i => q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))) q88 q89 :);
          have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@total._proof_1 z f) _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (total f) _ (fun i => ∑ j, (q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run
          (q77.run i)))))))).x j) (@Transfer.Prog.models_empty q77.stage) q91 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing z View.high).p) _ (fun i => q2 (q5.run (q7.run (q21.run (q42.run
          (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))))) (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q55 q61) q77) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Scenery.Pad ρ.2.toScenery) _ _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q24 _ (fun i => Scenery.Pad (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run
          (q77.run i)))))))))).toScenery) (@Transfer.Prog.models_empty q77.stage) q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q24) _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (hcard q24) _ (fun i => Nat.card (Scenery.Pad (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))))).toScenery)) (@Transfer.Prog.models_empty q77.stage) q97 :);
          have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q81 _ (fun i => Nat.cast (Nat.card (Scenery.Pad (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))))).toScenery)))
          (@Transfer.Prog.models_empty q77.stage) (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q98) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q77.stage)
          (@Transfer.tr_std q77.stage ℝ (Nat.cast 2)) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q77.stage)
          (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q55 q61) q77)) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run
          (q52.run (q61.run (q77.run i)))))))))).toScenery) (@Transfer.Prog.models_empty q77.stage) q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q104 :);
          have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n z) _ (fun i => (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))))).dial.n)
          (@Transfer.Prog.models_empty q77.stage) q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q83 _ (fun i => Nat.cast (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run
          (q77.run i)))))))))).dial.n) q101 (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q106) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q84 _ (fun i => Nat.cast 2 / Nat.cast (q2 (q5.run (q7.run (q21.run (q42.run (q44.run
          (q48.run (q52.run (q61.run (q77.run i)))))))))).dial.n) q99 (Transfer.Prog.rep_read _ _ _ _ _ q100 _ q107) :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q81 q84) _ q108 :);
          have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q85 _ (fun i => Nat.cast (Nat.card (Scenery.Pad (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run
          (q77.run i)))))))))).toScenery)) * (Nat.cast 2 / Nat.cast (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))))).dial.n)) q92 q109 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd (total f) q85) _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q86 _ (fun i => ∑ j, (q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run
          (q77.run i)))))))).x j + Nat.cast (Nat.card (Scenery.Pad (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))))).toScenery)) * (Nat.cast 2 / Nat.cast (q2 (q5.run (q7.run (q21.run (q42.run
          (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))))).dial.n)) (@Transfer.Prog.models_empty q77.stage) q111 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ q113 _ (@Transfer.Prog.models_push _ _ _ q16 _ q83 _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q16 _ _ _ _ (@Transfer.Prog.models_empty q77.stage) (@Transfer.tr_std _ ℝ _)) (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q106)) :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q16 _ q87 _ (fun i => 1 / Nat.cast (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))))).dial.n) q112 q114 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q86 q87) _ q115 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q117 _ (fun i => ∑ j, (q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))).x j + Nat.cast
          (Nat.card (Scenery.Pad (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))))).toScenery)) * (Nat.cast 2 / Nat.cast (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run
          (q77.run i)))))))))).dial.n) + 1 / Nat.cast (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run i)))))))))).dial.n) q80 q116 :); have q119 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate.Theater.Limit
          (Program.script ρ.1.1.2.toProgram).toTheater (Production.shard ρ.1.1.2) ((Program.script ρ.1.1.2.toProgram).item ρ.1.2) ρ.2) _ _ q118 :);
          have q124 : (∀ (q120 : ShelfModel.Sample), Gate.Theater.Limit (Program.script (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run q120)))))))))).toProgram).toTheater (Production.shard (q2 (q5.run
            (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run q120))))))))))) ((Program.script (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run q120)))))))))).toProgram).item (q53
            (q61.run (q77.run q120)))) (∑ j, (q8 (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run q120)))))))).x j + Nat.cast (Nat.card (Scenery.Pad (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run
            (q77.run q120)))))))))).toScenery)) * (Nat.cast 2 / Nat.cast (q2 (q5.run (q7.run (q21.run (q42.run (q44.run (q48.run (q52.run (q61.run (q77.run q120)))))))))).dial.n) + 1 / Nat.cast (q2 (q5.run (q7.run (q21.run (q42.run (q44.run
            (q48.run (q52.run (q61.run (q77.run q120)))))))))).dial.n)) := (fun (q120 : ShelfModel.Sample) => let q121 := (q52.run (q61.run (q77.run q120)) :); let q122 := (q44.run (q48.run q121) :); (q0 _ (q22 (q42.run q122)) (q43 q122)
          (q45 (q48.run q121)) (q49 q121) (q62 (q77.run q120)) (q78 q120) :) :); have q125 := (Transfer.finish (Performance.Limit (Playhouse.showing z v) k q117) _ q119 q124 :); (Transfer.doneBase q77.stage _ q125 :) :);
          (Transfer.dischargeProof _ _ _ y _ q76 q126 :) :); (Transfer.dischargeProof _ _ _ p _ q60 q127 :) :); (Transfer.discharge _ _ (Playhouse.Tickets z) _ _ q51 q128 :) :); (Transfer.dischargeProof _ _ _ d _ q47 q130 :) :);
          (Transfer.dischargeProof _ _ _ c _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q7) q21) q42))) q131 :) :); (Transfer.dischargeProof _ _ _ nn _ q41 q133 :) :); (Transfer.dischargeProof _ _ _ t _ q20 q134 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) q135 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q137 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q139 :)
        exact Transfer.doneClose _ _ q141); clear f k sharp s fit y l t nn c d p; intro P f t nn c d k p y)
    let := d.laws
    rw [Nat.card_fin]
    exact fun _ a => (Flyer.release c p a).peak c t y nn
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.v (Playhouse.showing z v).G
     let q3 : (Hy ℝ) := hnatCast (hcard (Playhouse.Pod z))
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 : (Hy ℝ) := hnatCast (Playhouse.n z)
     let q6 := 2 / q5
     let q7 := q3 * q6
     let q8 := total f + q7 + 1 / q5
     let q9 := Performance.rate (Playhouse.showing z v) (Performance.mask (Playhouse.showing z v) k)
     have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q11 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
     let q12 := (Playhouse.high z).toSettings
     let q13 := Tropic.Step.one q11
     have q14 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q12.r) (Scale.v q12.h) q13) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
     have q15 := Tropic.Step.cmp_link q11 (Q 400000000) (Scale.v q12.h) q13 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
     let q16 := Ej 0
     let q18 := Q 510000000
     let q19 := Ej 14
     let q20 := Tropic.Op.sub q11 q16 q19
     let q21 := Tropic.Step.cost q11 q2
     let q22 := Q 1000000000
     let q23 := Tropic.Op.inv q11 q5
     let q24 := q8 - q9
     let q25 := max q24 0
     let q26 := Q 510000001
     let q27 := Q 700000000
     let q28 := Tropic.Step.cost q11 (Scale.v (EjS 50))
     let q29 := Scale.v q12.sharp
     let q30 := Tropic.Step.zero q11
     let q31 := Tropic.Op.sub q11 q25 q30
     let q32 : (Tropic.Basis q11) := { base := 47, env := Tropic.fork q11 22 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q13) fun h => q19) (Tropic.fork q11 2 (fun h => Tropic.Step.cost q11 q16)
                                         (Tropic.fork q11 3 (fun h => q16) fun h => q3))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q18) (Tropic.fork q11 6 (fun h => Tropic.Op.sub q11 q16 q18) fun h => Tropic.Op.sub q11 q3 q19))
                                         (Tropic.fork q11 8 (fun h => q20) (Tropic.fork q11 9 (fun h => q21) fun h => q22)))) (Tropic.fork q11 16 (Tropic.fork q11 13 (Tropic.fork q11 11 (fun h => q5) (Tropic.fork q11 12 (fun h => q23)
                                         fun h => q6)) (Tropic.fork q11 14 (fun h => q7) (Tropic.fork q11 15 (fun h => q25) fun h => Tropic.Step.cost q11 q19))) (Tropic.fork q11 19 (Tropic.fork q11 17 (fun h => q26) (Tropic.fork q11 18
                                         (fun h => Tropic.Step.cost q11 q26) fun h => q27)) (Tropic.fork q11 20 (fun h => Tropic.Step.cost q11 q27) (Tropic.fork q11 21 (fun h => total f) fun h => total f + q7))))) (Tropic.fork q11 33
       (Tropic.fork q11 27 (Tropic.fork q11 24 (Tropic.fork q11 23 (fun h => 1 / q5) fun h => q8) (Tropic.fork q11 25 (fun h => q24) (Tropic.fork q11 26 (fun h => q9) fun h => Tropic.Op.sub q11 q25 q24))) (Tropic.fork q11 30
       (Tropic.fork q11 28 (fun h => e - q9) (Tropic.fork q11 29 (fun h => e) fun h => Tropic.Op.sub q11 (max (e - q9) 0) (e - q9))) (Tropic.fork q11 31 (fun h => max (e - q9) 0) (Tropic.fork q11 32 (fun h => Tropic.Op.sub q11 (total f) e)
       fun h => hnatCast q12.T ^ 4)))) (Tropic.fork q11 39 (Tropic.fork q11 36 (Tropic.fork q11 34 (fun h => hnatCast q12.T) (Tropic.fork q11 35 (fun h => q28) fun h => Scale.v (EjS 50))) (Tropic.fork q11 37 (fun h => q2)
       (Tropic.fork q11 38 (fun h => q29) fun h => Tropic.Op.sub q11 q29 (Scale.v (EjS 50))))) (Tropic.fork q11 42 (Tropic.fork q11 40 (fun h => 2) (Tropic.fork q11 41 (fun h => Tropic.Op.sub q11 2 q2) fun h => Tropic.Op.sub q11 q5 q22))
       (Tropic.fork q11 43 (fun h => q31) (Tropic.fork q11 44 (fun h => q30) fun h => Tropic.Op.sub q11 (hnatCast q12.T) q27))))) }
     have q33 := Tropic.spot_intro q11 q32 6 (Tropic.Op.sub q11 q16 q18) 47 rfl rfl
     have q34 := Tropic.Lin.radd _ _ _ _ q33 _ _ (Tropic.spot_intro q11 q32 5 q18 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 3 q16 47 rfl rfl) (Tropic.Op.subRow q11 q16 q18)
     have q35 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzNeg _ _ _ q34)
     have q37 := @Iff.mp _ (Tropic.Good q11 false false (Tropic.Op.sub q11 q16 q18)) (Tropic.Op.eqSub q11 q16 q18) (And.left (And.right (Ej_trigger 50)))
     have q38 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ q33 (Tropic.Step.of_zero _ _ false q37)
     have q41 := fun (q17 : ¬Tropic.Promo q11 true q18 q16) => have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q32 3 q16 47 rfl rfl) q17 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 3))) q36 (Tropic.Pack.spot (Nat.pow 47 6)) q38 :); (Tropic.Lin.finish q11 q32 true q18 true (Tropic.Pack.spot (Nat.pow 47 5)) (@Tropic.spot_intro q11 _ 5 q18 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.spot (Nat.pow 47 6)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q39) 0
                                                                         (@Tropic.checked q11 q32 _ 47 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q11 q30 q18) (@And.left _ _ (@Q_large _))) :)
     have q42 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41)
     have q43 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
     have q44 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 400000000) q18 q13) (@Iff.refl _) (Q_gap q43)
     let q45 := Tropic.Step.two q11
     have q46 := Tropic.Step.cmp_link _ q45 _ _ q42 (Tropic.Step.cmp_z _ _ _ _ q44)
     have q47 := Tropic.spot_intro q11 q32 2 (Tropic.Step.cost q11 q16) 47 rfl rfl
     have q48 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q11 q32 3 q16 47 rfl rfl) _ _ q47 (Tropic.Step.cost_lb q11 q16) q46 (Tropic.Mag.twoMark q11 q16)
     have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 _ _ _ _ (@Tropic.spot_intro q11 _ 2 _ 47 rfl rfl) (@Tropic.Mag.rootMark q11 _)) _ q48
     have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 0 q13 47 rfl rfl))) _ q49
     have q52 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q11 q32 _ (@Tropic.Lin.radd q11 q32 _ _ (@Tropic.spot_intro q11 q32 7 _ 47 rfl rfl) q19 _ (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) q3 _
       (Tropic.spot_intro q11 q32 4 q3 47 rfl rfl) (@Tropic.Op.subRow q11 q3 q19)))
     have q54 := Tropic.spot_intro q11 q32 7 (Tropic.Op.sub q11 q3 q19) 47 rfl rfl
     have q55 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q3 q19) (@Playhouse.pods z))
     have q58 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzPlus q11 q32 _ (@Tropic.Lin.radd q11 q32 q20 _ (@Tropic.spot_intro q11 q32 8 q20 47 rfl rfl) q19 _ (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) q16 _
       (Tropic.spot_intro q11 q32 3 q16 47 rfl rfl) (@Tropic.Op.subRow q11 q16 q19)) _ (Tropic.Lin.rzNeg _ _ _ q34))
     have q61 := @Iff.mp _ (Tropic.Good q11 true true q20) (Tropic.Op.leSub q11 q16 q19) (@And.left _ _ (@Ej_trigger _))
     have q62 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q11 q32 8 q20 47 rfl rfl) q61
     have q63 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))) q62 (Tropic.Pack.spot (Nat.pow 47 6)) q38
     have q65 := fun (q57 : ¬Tropic.Promo q11 true q18 q19) => have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) q57 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ q58 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 1))) q59 :); (Tropic.Lin.finish q11 q32 true q18 true (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.spot_intro q11 q32 5 q18 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))) (Tropic.Pack.spot (Nat.pow 47 6)))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q63) 0
                                                     (@Tropic.checked q11 q32 _ 47 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q11 q30 q18) (@And.left _ _ (@Q_large _))) :)
     have q66 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q65)
     have q68 := fun (q51 : ¬Tropic.Cmp q11 q45 q19 q3) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q32 4 q3 47 rfl rfl) q51 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 4))) q53 (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q54 q55) :);
       (Tropic.Lin.finish q11 q32 true q19 true (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7))
          (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))) (Tropic.Pack.spot (Nat.pow 47 7))))
          (Tropic.Lin.plus _ _ _ _ _ q52 _ q56) 0 (@Tropic.checked q11 q32 _ 47 rfl rfl) q66 :)
     have q69 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
     have q70 := @Iff.mp _ (¬Tropic.Cmp q11 q16 q19 q13) (@Iff.refl _) q69
     have q71 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 4 q3 47 rfl rfl) (Classical.byContradiction q68) (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q11 q16)
     have q72 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q11 q32 5 q18 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 3 q16 47 rfl rfl) q42 (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q11 q16)
     have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q32 _ (@Tropic.Lin.radd q11 q32 q20 _ (Tropic.spot_intro q11 q32 8 q20 47 rfl rfl) q19 _ (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) q16 _
       (Tropic.spot_intro q11 q32 3 q16 47 rfl rfl) (@Tropic.Op.subRow q11 q16 q19))) _ q34
     have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q32 _ _ q54 q19 _ (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) q3 _ (Tropic.spot_intro q11 q32 4 q3 47 rfl rfl) (@Tropic.Op.subRow q11 q3 q19)) _ q74
     have q76 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q3 q19) (@Playhouse.pods z))
     have q77 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q54 q76)
     have q79 := @Iff.mp _ (¬Tropic.Cmp q11 q29 q5 (hnatCast q12.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q12))
     have q80 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q32 11 q5 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 12 q23 47 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q79)
     let q81 := Tropic.Mag.join q11 (Tropic.Mag.join q11 q26 (Ej 50)) q19
     have q82 := Tropic.Mag.ofUnit _ _ q81 _ (Tropic.Mag.negUnit _ _ _ q80)
     have q83 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q68) (Tropic.Step.cmp_z _ _ _ _ q70)
     have q85 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q11 2 q5) (Tropic.Op.castRow q11 2)
     have q86 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q32 13 q6 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 12 q23 47 rfl rfl) _ _ q85
     have q91 := fun (q89 : Tropic.Good q11 true true q23) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast q12.n) 0) (¬Tropic.Good q11 true true q5) (Tropic.Op.ltNot q11 q30 q5) (@And.left _ _ (@Settings.on_n q12)) (@Iff.mp _ _
       (@Tropic.Step.inv_good q11 q5 q23 rfl _ _) q89)
     have q93 := fun (q84 : ¬Tropic.Promo q11 true q23 q6) => have q87 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q32 13 q6 47 rfl rfl) q84 :); have q88 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q86)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) q87 :); (Tropic.Lin.finish q11 q32 true q23 true (Tropic.Pack.spot (Nat.pow 47 12)) (Tropic.spot_intro q11 q32 12 q23 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 12)) 2))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 47 13)))) q88 1 (@Tropic.checked q11 q32 _ 47 rfl rfl) q91 :)
     have q94 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93)
     have q97 := fun (q95 : Tropic.Good q11 false false q23) => Tropic.Step.cmp_z _ _ _ _ q79 (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q5 q23 rfl _ _) q95)
     have q98 := Tropic.Step.prod_nz q11 q3 q6 q7 rfl q83 (Tropic.Step.cmp_link _ q45 _ _ q94 q97)
     have q99 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q32 4 q3 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 13 q6 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 14 q7 47 rfl rfl) rfl q98
     have q100 := Tropic.Mag.plus _ _ _ _ q82 _ (Tropic.Mag.ofUnit _ _ q81 _ q99)
     have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q32 _ _ (@Tropic.Mag.ofUnit q11 q32 _ _ (@Tropic.Mag.ofOne q11 q32 _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl))) 5) _ q100
     have q104 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl)
     have q105 := Tropic.Mag.ofUnit _ _ q81 _ (Tropic.Mag.negUnit _ _ _ q104)
     have q109 := fun (q107 : Tropic.Good q11 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q107)
     have q110 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q27 q19) q26)
     have q115 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q32 16 _ 47 rfl rfl) (@Tropic.Mag.rightMark q11 _ q27 q19 (@Tropic.Mag.leftMark q11 _ _ q26 (@Tropic.Mag.rootMark q11 _)))
     have q119 := Tropic.Op.scaleMul _ _ _ (1 / q5) _ _ (Tropic.Op.divRow q11 q13 q5) (Tropic.Op.oneRow q11)
     have q120 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q32 23 (1 / q5) 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 12 q23 47 rfl rfl) _ _ q119
     have q121 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q32 _ _ (@Tropic.spot_intro q11 q32 21 _ 47 rfl rfl) q7 _ (Tropic.spot_intro q11 q32 14 q7 47 rfl rfl) _ _ (@Tropic.spot_intro q11 q32 22 _ 47 rfl rfl) rfl) _
       (Tropic.Lin.rzNeg _ _ _ q120)
     have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q32 _ _ (@Tropic.spot_intro q11 q32 22 _ 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 23 (1 / q5) 47 rfl rfl) q8 _ (@Tropic.spot_intro q11 q32 24 q8 47 rfl rfl) rfl) _
       (@Tropic.Lin.rzNeg q11 q32 _ (@Tropic.Lin.radd q11 q32 q24 _ (@Tropic.spot_intro q11 q32 25 q24 47 rfl rfl) q9 _ (@Tropic.spot_intro q11 q32 26 q9 47 rfl rfl) q8 _ (@Tropic.spot_intro q11 q32 24 q8 47 rfl rfl)
       (@Tropic.Op.subRow q11 q8 q9)))
     have q123 := Tropic.spot_intro q11 q32 32 (Tropic.Op.sub q11 (total f) e) 47 rfl rfl
     have q124 := Tropic.spot_intro q11 q32 21 (total f) 47 rfl rfl
     have q125 := Tropic.Lin.radd _ _ _ _ q123 _ _ (Tropic.spot_intro q11 q32 29 e 47 rfl rfl) _ _ q124 (Tropic.Op.subRow q11 (total f) e)
     have q126 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q32 _ (@Tropic.Lin.radd q11 q32 _ _ (@Tropic.spot_intro q11 q32 30 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q11 q32 28 _ 47 rfl rfl) _ _
       (@Tropic.spot_intro q11 q32 31 _ 47 rfl rfl) (@Tropic.Op.subRow q11 _ _))) _ q125
     have q127 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q32 _ (@Tropic.Lin.radd q11 q32 _ _ (@Tropic.spot_intro q11 q32 27 _ 47 rfl rfl) q24 _ (@Tropic.spot_intro q11 q32 25 q24 47 rfl rfl) q25 _
       (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) (@Tropic.Op.subRow q11 q25 q24)) _ (@Tropic.Lin.radd q11 q32 _ _ (@Tropic.spot_intro q11 q32 28 _ 47 rfl rfl) q9 _ (@Tropic.spot_intro q11 q32 26 q9 47 rfl rfl) e _
       (@Tropic.spot_intro q11 q32 29 e 47 rfl rfl) (@Tropic.Op.subRow q11 e q9))) _ q126
     have q128 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q121 _ q122) _ q127
     have q132 := @Iff.mp _ (¬Tropic.Cmp q11 q29 (hnatCast q12.T) q13) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q12))
     have q134 := fun (q131 : (Tropic.Good q11 false false (hnatCast q12.T ^ 4) :)) => have q133 := (@Iff.mp (Tropic.Good q11 false false (hnatCast q12.T ^ 4) :) (Tropic.Good q11 false false (hnatCast q12.T))
       (@Tropic.Step.pow_zero_link q11 _ _ 3 rfl) q131 :); (Tropic.Step.cmp_z _ _ _ _ q132 q133 :)
     have q135 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q104) 5
     have q139 := Tropic.Mag.ofUnit _ _ q29 _ (@Tropic.Mag.negUnit q11 q32 _ (@Tropic.Mag.ofPow q11 q32 _ _ (@Tropic.spot_intro q11 q32 34 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q11 q32 33 _ 47 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q11 q29 _ q13 q132)))
     have q146 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q27 (Ej 50)) q26)
     have q149 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q11 q32 _ (@Tropic.Lin.rscale q11 q32 _ _ (@Tropic.spot_intro q11 q32 40 _ 47 rfl rfl) q13 _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) 1 2
       (Tropic.Op.castRow q11 2)) _ (@Tropic.Lin.radd q11 q32 _ _ (@Tropic.spot_intro q11 q32 41 _ 47 rfl rfl) q2 _ (Tropic.spot_intro q11 q32 37 q2 47 rfl rfl) _ _ (@Tropic.spot_intro q11 q32 40 _ 47 rfl rfl) (@Tropic.Op.subRow q11 _ q2)))
     have q151 := Tropic.spot_intro q11 q32 41 (Tropic.Op.sub q11 2 q2) 47 rfl rfl
     have q152 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 2 q2)) (Tropic.Op.leSub q11 2 q2) (Scale.two_le (View.level v))
     have q155 := fun (q148 : ¬Tropic.Promo q11 true q13 q2) => have q150 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q32 37 q2 47 rfl rfl) q148 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 37))) q150 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 41))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q151 q152) :);
       (Tropic.Lin.finish q11 q32 true q13 true (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 40)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 41)) (Tropic.Pack.spot (Nat.pow 47 37))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 47 40))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 41))))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q153) 1 (@Tropic.checked q11 q32 _ 47 rfl rfl)
          (Tropic.Step.pos_one q11) :)
     have q156 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q155)
     have q157 := Tropic.spot_intro q11 q32 36 (Scale.v (EjS 50)) 47 rfl rfl
     have q159 := Tropic.Mag.ofUnit _ _ q45 _ (Tropic.Mag.negUnit _ _ _ q104)
     have q162 := fun (q160 : Tropic.Good q11 false false q28) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q160)
     have q169 := Tropic.Lin.ofGood _ _ false q29 true _ _ (@Tropic.spot_intro q11 q32 39 _ 47 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q29 _) rfl)
     have q172 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q12.h) q29 q13) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q12))
     have q174 := fun (q167 : ¬Tropic.Cmp q11 q45 q29 (Scale.v (EjS 50))) => have q168 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q157 q167 :); have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 36))) q168 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 39))) q169 :); have q171 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q32 _ q29 _ (@Tropic.Lin.radd q11 q32 _ _
       (@Tropic.spot_intro q11 q32 39 _ 47 rfl rfl) _ _ q157 q29 _ (Tropic.spot_intro q11 q32 38 q29 47 rfl rfl) (@Tropic.Op.subRow q11 q29 _))) _ q170 :);
       (Tropic.Lin.finish q11 q32 false q29 true (Tropic.Pack.spot (Nat.pow 47 38)) (Tropic.spot_intro q11 q32 38 q29 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 39)) (Tropic.Pack.spot
          (Nat.pow 47 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 38)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 39))))) q171 0
          (@Tropic.checked q11 q32 _ 47 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q172) :)
     have q175 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q174) (Tropic.Step.cmp_z _ _ _ _ q172)
     have q176 := Tropic.Mag.weak _ _ _ q45 _ _ q157 _ _ (Tropic.spot_intro q11 q32 35 q28 47 rfl rfl) (Tropic.Step.cost_lb q11 (Scale.v (EjS 50))) q175 (Tropic.Mag.rootMark q11 q45)
     have q177 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 38 q29 47 rfl rfl) _ _ q157 (Classical.byContradiction q174) (Tropic.Step.cmp_z _ _ _ _ q172) (Tropic.Mag.rootMark q11 q45)
     have q179 := @Iff.mp _ (¬Tropic.Cmp q11 q45 q29 q13) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q12))
     have q180 := Tropic.checked q11 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 38)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 35)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 36)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 36))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 38))))))) 47 rfl rfl
     have q182 := fun (q158 : Tropic.Cmp q11 q45 q28 q13) => have q163 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 35 q28 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) q158 q162
       (Tropic.Mag.rootMark q11 q45) :); have q164 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q32 35 q28 47 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q159 _ q163) (@Tropic.checked q11 q32 _ 47 rfl rfl) :);
       have q165 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q11 q32 35 q28 47 rfl rfl) q164 :); have q166 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q104) _ q165 :); have q178 := (Tropic.Mag.plus _ _ _ _ q166 _
       (Tropic.Mag.plus _ _ _ _ q176 _ q177) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 38 q29 47 rfl rfl) q179 q15 _ q178 q180 :);
       (Tropic.Mag.finish _ _ q181 :)
     have q183 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q11 q32 35 q28 47 rfl rfl) _ _ q157 (Tropic.Step.cost_ub _ _ q182) q162 q146
     have q184 := Tropic.Mag.weak _ _ _ _ _ _ q157 _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q175 (@Tropic.Mag.rightMark q11 _ q27 _ (@Tropic.Mag.leftMark q11 _ _ q26 (@Tropic.Mag.rootMark q11 _)))
     have q185 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q32 _ _ (Tropic.Mag.negUnit _ _ _ q104)) _ (Tropic.Mag.plus _ _ _ _ q183 _ q184)
     have q186 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q32 35 q28 47 rfl rfl) _ q185 (@Tropic.checked q11 q32 _ 47 rfl rfl)
     have q187 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 37 q2 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) (And.right (View.range v)) (Tropic.Step.cmp_link _ q45 _ _ q156 q15) q186
     have q192 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q11 q32 _ (@Tropic.Lin.radd q11 q32 _ _ (@Tropic.spot_intro q11 q32 42 _ 47 rfl rfl) q22 _ (Tropic.spot_intro q11 q32 10 q22 47 rfl rfl) q5 _
       (Tropic.spot_intro q11 q32 11 q5 47 rfl rfl) (@Tropic.Op.subRow q11 q5 q22)))
     have q194 := @Iff.mp _ (Tropic.Good q11 false false (Tropic.Op.sub q11 q5 q22)) (Tropic.Op.eqSub q11 q5 q22) (@And.left _ _ (@And.right _ _ (@Playhouse.facts z)))
     have q195 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q11 q32 42 _ 47 rfl rfl) (Tropic.Step.of_zero _ _ false q194)
     have q198 := fun (q191 : ¬Tropic.Cmp q11 q45 q22 q5) => have q193 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q32 11 q5 47 rfl rfl) q191 :); have q196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 11))) q193 (Tropic.Pack.spot (Nat.pow 47 42)) q195 :); (Tropic.Lin.finish q11 q32 true q22 true (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.spot_intro q11 q32 10 q22 47 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 42)) (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 47 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.spot
                                                                                               (Nat.pow 47 42)))) (Tropic.Lin.plus _ _ _ _ _ q192 _ q196) 0 (@Tropic.checked q11 q32 _ 47 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q11 q30 q22)
       (@And.left _ _ (@Q_large _))) :)
     have q199 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 1000000000 rfl
     have q200 := @Iff.mp _ (¬Tropic.Cmp q11 q27 q22 q13) (@Iff.refl _) (Q_gap q199)
     have q201 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 10 q22 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 11 q5 47 rfl rfl) (Classical.byContradiction q198) (Tropic.Step.cmp_z _ _ _ _ q200) q146
     have q204 := Tropic.checked q11 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 47 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 10)))))))) 47 rfl rfl
     have q206 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
     have q207 := @Iff.mp _ (¬Tropic.Cmp q11 q18 q26 q13) (@Iff.refl _) (Q_gap q206)
     have q208 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q11 q32 17 q26 47 rfl rfl) _ _ (@Tropic.spot_intro q11 q32 18 _ 47 rfl rfl) (Tropic.Step.cost_lb q11 q26) (Tropic.Step.cmp_z _ _ _ _ q207) q146
     have q209 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q32 _ q26 _ (@Tropic.spot_intro q11 q32 18 _ 47 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q26 (@Tropic.Mag.rootMark q11 _))) _ q208
     have q210 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q32 _ _ q104) _ q209
     have q211 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 17 q26 47 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right (Ej_trigger 50)))) q15 _ q210
       (@Tropic.checked q11 q32 _ 47 rfl rfl)
     have q212 := Tropic.spot_intro q11 q32 20 (Tropic.Step.cost q11 q27) 47 rfl rfl
     have q213 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q27 (Ej 50)) q26)
     have q214 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q213)
     have q215 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
     have q216 := @Iff.mp _ (¬Tropic.Cmp q11 q26 q27 q13) (@Iff.refl _) (Q_gap q215)
     have q217 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q11 q32 19 q27 47 rfl rfl) _ _ q212 (Tropic.Step.cost_lb q11 q27) (Tropic.Step.cmp_z _ _ _ _ q216) q146
     have q218 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q212 q214) _ q217
     have q219 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q32 _ _ q104) _ q218
     have q220 := Tropic.checked q11 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19))))))) 47 rfl rfl
     have q221 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 19 q27 47 rfl rfl) q216 q15 _ q219 q220
     have q230 := Tropic.Lin.ofZero _ _ false q25 _ (@Tropic.Lin.rzNeg q11 q32 _ (@Tropic.Lin.radd q11 q32 q31 _ (@Tropic.spot_intro q11 q32 43 q31 47 rfl rfl) q30 _ (@Tropic.spot_intro q11 q32 44 q30 47 rfl rfl) q25 _
       (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) (@Tropic.Op.subRow q11 q25 q30)))
     have q231 := Tropic.Lin.ofGood _ _ false q25 false _ _ (Tropic.spot_intro q11 q32 44 q30 47 rfl rfl) rfl
     have q245 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 (total f) e)) (Tropic.Op.leSub q11 (total f) e) l
     have q246 := Tropic.Lin.ofGood _ _ true q25 false _ _ (@Tropic.spot_intro q11 q32 30 _ 47 rfl rfl) (@Tropic.Op.maxX q11 _ q30)
     have q247 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 30)) q246 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 32))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q123 q245)
     have q250 := Tropic.Lin.ofZero _ _ true q31 _ (@Tropic.Lin.rzNeg q11 q32 _ (@Tropic.Lin.radd q11 q32 q31 _ (Tropic.spot_intro q11 q32 43 q31 47 rfl rfl) q30 _ (Tropic.spot_intro q11 q32 44 q30 47 rfl rfl) q25 _
       (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) (@Tropic.Op.subRow q11 q25 q30)))
     have q251 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q30)
     have q252 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q11 q32 44 q30 47 rfl rfl) q251
     have q268 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzPlus q11 q32 _ (@Tropic.Lin.radd q11 q32 q20 _ (Tropic.spot_intro q11 q32 8 q20 47 rfl rfl) q19 _ (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) q16 _
       (Tropic.spot_intro q11 q32 3 q16 47 rfl rfl) (@Tropic.Op.subRow q11 q16 q19)) _ (Tropic.Lin.rzNeg _ _ _ q34))
     have q273 := fun (q271 : ¬Tropic.Good q11 true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q11 true true q18) (Tropic.Op.ltNot q11 q30 q18) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q271)
     have q274 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q11 q32 5 q18 47 rfl rfl) (Classical.byContradiction q273)
     have q275 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 5)) q274 (Tropic.Pack.spot (Nat.pow 47 6)) (@Tropic.Lin.ofGood q11 q32 _ q20 _ _ _ q33 (Tropic.Step.of_zero _ _ false q37))
     have q283 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q93)
     have q287 := Tropic.checked q11 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 47 12)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) 1))) 47 rfl rfl
     have q289 := fun (q282 : ¬Tropic.Cmp q11 q45 q6 q23) => have q284 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q32 12 q23 47 rfl rfl) q282 :); have q285 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 12))) q284 2 :); have q286 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q32 _ q6 _ (@Tropic.Lin.rzNeg q11 q32 _ q86)) _ q285 :);
       (Tropic.Lin.finish q11 q32 true q6 true (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.spot_intro q11 q32 13 q6 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 13)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 12)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) 2)) q286 0 q287 q283 :)
     have q290 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 13 q6 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 12 q23 47 rfl rfl) (Classical.byContradiction q289) (Tropic.Step.cmp_link _ q45 _ _ q94 q97) q110
     have q291 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q32 _ q45 q22 _ (Tropic.spot_intro q11 q32 10 q22 47 rfl rfl) q5 _ (Tropic.spot_intro q11 q32 11 q5 47 rfl rfl) (Classical.byContradiction q198)
       (Tropic.Step.cmp_z _ _ _ _ q200) q110) _ q290
     have q293 := Tropic.checked q11 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 47 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4))
       (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 47 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))))))))) 47 rfl rfl
     have q295 := @Iff.mp _ (¬Tropic.Cmp q11 q19 q26 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
     have q296 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q32 _ q26 _ (@Tropic.spot_intro q11 q32 18 _ 47 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q26 (@Tropic.Mag.rootMark q11 _))) _ (@Tropic.Mag.weak q11 q32 _ q45 q26 _
       (Tropic.spot_intro q11 q32 17 q26 47 rfl rfl) _ _ (@Tropic.spot_intro q11 q32 18 _ 47 rfl rfl) (Tropic.Step.cost_lb q11 q26) (Tropic.Step.cmp_z _ _ _ _ q207) q110)
     have q297 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q32 _ _ q104) _ q296
     have q298 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 17 q26 47 rfl rfl) q295 q15 _ q297 (@Tropic.checked q11 q32 _ 47 rfl rfl)
     have q299 := Tropic.Mag.marked _ _ _ _ _ q212 (@Tropic.Mag.leftMark q11 _ q27 q19 (@Tropic.Mag.leftMark q11 _ _ q26 (@Tropic.Mag.rootMark q11 _)))
     have q300 := Tropic.Mag.plus _ _ _ _ q299 _ (@Tropic.Mag.weak q11 q32 _ q45 q27 _ (Tropic.spot_intro q11 q32 19 q27 47 rfl rfl) _ _ q212 (Tropic.Step.cost_lb q11 q27) (Tropic.Step.cmp_z _ _ _ _ q216) q110)
     have q301 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q32 _ _ q104) _ q300
     have q302 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 19 q27 47 rfl rfl) q216 q15 _ q301 q220
     have q306 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q11 q32 35 q28 47 rfl rfl) _ _ q157 (Tropic.Step.cost_ub _ _ q182) q162 (Tropic.Mag.twoMark q11 q81)
     have q307 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q11 q81 _ q19 (@Tropic.Mag.rootMark q11 q81))
     have q308 := Tropic.Mag.weak _ _ _ _ _ _ q157 _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q175 q307
     have q309 := Tropic.Mag.plus _ _ _ _ q105 _ (Tropic.Mag.plus _ _ _ _ q306 _ q308)
     have q310 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q32 35 q28 47 rfl rfl) _ q309 (@Tropic.checked q11 q32 _ 47 rfl rfl)
     have q311 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 37 q2 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) (And.right (View.range v)) (Tropic.Step.cmp_link _ q45 _ _ q156 q15) q310
     have q315 := Tropic.Mag.ofUnit _ _ q81 _ (@Tropic.Mag.negUnit q11 q32 _ (@Tropic.Mag.ofPow q11 q32 _ _ (@Tropic.spot_intro q11 q32 34 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q11 q32 33 _ 47 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q11 q29 _ q13 q132)))
     have q316 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q32 16 _ 47 rfl rfl) (@Tropic.Mag.rightMark q11 q81 _ q19 (@Tropic.Mag.rootMark q11 q81))
     have q317 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q11 q32 q81 q29 _ _ (@Tropic.spot_intro q11 q32 33 _ 47 rfl rfl) q5 _ (Tropic.spot_intro q11 q32 11 q5 47 rfl rfl) q79 q134) _ q316
     have q319 := Tropic.spot_intro q11 q32 34 (hnatCast q12.T) 47 rfl rfl
     have q321 := Tropic.Lin.ofZero _ _ true q27 _ (@Tropic.Lin.rzNeg q11 q32 _ (@Tropic.Lin.radd q11 q32 _ _ (@Tropic.spot_intro q11 q32 45 _ 47 rfl rfl) q27 _ (Tropic.spot_intro q11 q32 19 q27 47 rfl rfl) _ _ q319
       (@Tropic.Op.subRow q11 _ q27)))
     have q322 := Tropic.spot_intro q11 q32 45 (Tropic.Op.sub q11 (hnatCast q12.T) q27) 47 rfl rfl
     have q323 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 _ q27) (@QN_cast _))
     have q326 := fun (q320 : ¬Tropic.Cmp q11 q45 q27 (hnatCast q12.T)) => have q324 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 34))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q319 q320) (Tropic.Pack.spot
       (Nat.pow 47 45)) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q322 q323) :); (Tropic.Lin.finish q11 q32 true q27 true (Tropic.Pack.spot (Nat.pow 47 19)) (Tropic.spot_intro q11 q32 19 q27 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 45)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 34)))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 34))) (Tropic.Pack.spot (Nat.pow 47 45)))) (Tropic.Lin.plus _ _ _ _ _ q321 _ q324) 0
                                                                             (@Tropic.checked q11 q32 _ 47 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q11 q30 q27) (@And.left _ _ (@Q_large _))) :)
     have q327 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 19 q27 47 rfl rfl) _ _ q319 (Classical.byContradiction q326) (Tropic.Step.cmp_z _ _ _ _ q216) (Tropic.Mag.twoMark q11 q81)
     have q328 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q32 q81 _ (@Tropic.Mag.strong q11 q32 q81 q26 q13 _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) q27 _ (Tropic.spot_intro q11 q32 19 q27 47 rfl rfl) q216 q15) 3) _
       (Tropic.Mag.times _ _ _ _ q327 4)
     have q329 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q32 q81 q45 q19 _ (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) _ _ (@Tropic.spot_intro q11 q32 16 _ 47 rfl rfl) (@Tropic.Step.cost_lb q11 q19) (Tropic.Step.cmp_z _ _ _ _ q70)
       (Tropic.Mag.twoMark q11 q81)) _ q328
     have q332 := Tropic.checked q11 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 47 0)) 5) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.spot (Nat.pow 47 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4))
       (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 34)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 33)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 33)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 16))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) 3) (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 34)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19)))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 47 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))))))))) 47 rfl rfl
     have q334 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q11 q81 _ q19 (@Tropic.Mag.rootMark q11 q81))
     have q335 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q32 18 _ 47 rfl rfl) q334
     have q336 := Tropic.Mag.plus _ _ _ _ q335 _ (@Tropic.Mag.weak q11 q32 q81 q45 q26 _ (Tropic.spot_intro q11 q32 17 q26 47 rfl rfl) _ _ (@Tropic.spot_intro q11 q32 18 _ 47 rfl rfl) (Tropic.Step.cost_lb q11 q26)
       (Tropic.Step.cmp_z _ _ _ _ q207) (Tropic.Mag.twoMark q11 q81))
     have q337 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q81 _ q104) _ q336
     have q338 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 17 q26 47 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right (Ej_trigger 50)))) q15 _ q337
       (@Tropic.checked q11 q32 _ 47 rfl rfl)
     have q343 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ q33 (Tropic.Step.of_zero _ _ true q37)
     have q349 := fun (q346 : Tropic.Good q11 true true q3) => have q347 := (Tropic.Step.sign_zero q11 q3 (trop_hnatCast (hcard (Playhouse.Pod z))) q346 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q68) (Tropic.Step.cmp_z _ _ _ _ q70) q347 :)
     have q354 := Tropic.checked q11 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))))))) 47 rfl rfl
     have q356 := fun (q1 : ¬AlmostLE q2 q8 q9) => have q103 := (fun (q102 : ¬Tropic.Cmp q11 q2 q13 q25) => q1 (@Iff.mpr _ _ (@Iff.refl _) q102) :); have q140 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q103) q15 :);
       have q223 := (fun (q129 : Tropic.Cmp q11 q45 q25 q23) => have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 12 q23 47 rfl rfl) q129 q140
       (Tropic.Mag.twoMark q11 q29) :); have q142 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q32 q29 _ (@Tropic.Mag.strong q11 q32 q29 q29 q13 _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _
       (@Tropic.spot_intro q11 q32 34 _ 47 rfl rfl) q132 q15) 4) _ q141 :); have q145 := (fun (q130 : Tropic.Cmp q11 q45 q21 q13) => have q136 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q32 9 q21 47 rfl rfl) _
       (@Tropic.Mag.plus q11 q32 q29 _ (@Tropic.Mag.ofUnit q11 q32 q29 _ (Tropic.Mag.negUnit _ _ _ q104)) _ (@Tropic.Mag.weak q11 q32 q29 q45 q21 _ (Tropic.spot_intro q11 q32 9 q21 47 rfl rfl) q13 _
       (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) q130 q109 (@Tropic.Mag.twoMark q11 q29))) (@Tropic.checked q11 q32 _ 47 rfl rfl) :); have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _
       (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) (Classical.byContradiction q103) q15 q136 :); have q138 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q32 q29 _ (Tropic.Mag.negUnit _ _ _ q80)) _ q137 :);
       have q143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q135 _ q138) _ (Tropic.Mag.plus _ _ _ _ q139 _ q142) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q32 33 _ 47 rfl rfl) _ _
       (Tropic.spot_intro q11 q32 11 q5 47 rfl rfl) q79 q134 _ q143 (@Tropic.checked q11 q32 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ q144 :) :); have q147 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q11 q32 9 q21 47 rfl rfl) _ _
       (Tropic.spot_intro q11 q32 37 q2 47 rfl rfl) (Tropic.Step.cost_ub _ _ q145) q109 q146 :); have q188 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q32 _ _ (Tropic.Mag.negUnit _ _ _ q104)) _
       (Tropic.Mag.plus _ _ _ _ q147 _ q187) :); have q189 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q32 9 q21 47 rfl rfl) _ q188 (@Tropic.checked q11 q32 _ 47 rfl rfl) :); have q190 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) (Classical.byContradiction q103) q15 q189 :); have q202 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q32 _ q45 q25 _
       (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) q23 _ (Tropic.spot_intro q11 q32 12 q23 47 rfl rfl) q129 q140 q146) _ q201 :); have q203 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q32 _ _ (@Tropic.Mag.times q11 q32 _ _
       (@Tropic.Mag.ofUnit q11 q32 _ _ q104) 2) _ (@Tropic.Mag.ofUnit q11 q32 _ _ (Tropic.Mag.negUnit _ _ _ q80))) _ (Tropic.Mag.plus _ _ _ _ q190 _ q202) :); have q205 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 10 q22 47 rfl rfl) q200 q15 _ q203 q204 :); have q222 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q205 q211) q221 :);
       (Tropic.Mag.finish _ _ q222 :) :); have q224 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q32 12 q23 47 rfl rfl) q223 :); have q235 := (fun (q229 : ¬Tropic.Cmp q11 q45 q25 q31) =>
       have q232 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q32 43 q31 47 rfl rfl) q229 :); have q233 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 44)) q231 (Tropic.Pack.spot (Nat.pow 47 43)) q232 :);
       (Tropic.Lin.finish q11 q32 false q25 false (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 43))
       (Tropic.Pack.spot (Nat.pow 47 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 44)) (Tropic.Pack.spot (Nat.pow 47 43)))) (Tropic.Lin.plus _ _ _ _ _ q230 _ q233) 0
       (@Tropic.checked q11 q32 _ 47 rfl rfl) q140 :) :); have q237 := (fun (q228 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q25 q24)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q235) q140
       (Tropic.Op.maxComp q11 q24 q30 q228) :); have q238 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q237) :); have q239 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q11 q32 27 _ 47 rfl rfl) q238 :);
       have q242 := (fun (q240 : Tropic.Promo q11 true q25 (max (e - q9) 0)) => have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q32 31 _ 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) (@Iff.mp _ _
       (@Iff.refl _) (@rate z f v k e h s)) (@Tropic.Step.cmp_link q11 q45 q25 _ (@Tropic.Step.promo_cmp q11 q25 _ _ q240) q140) _ (@Tropic.Mag.plus q11 q32 q2 _ (@Tropic.Mag.weak q11 q32 q2 q2 q13 _
       (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) q25 _ (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) (Classical.byContradiction q103) q15 (@Tropic.Mag.rootMark q11 q2)) _ (@Tropic.Mag.weak q11 q32 q2 q45 q25 _
       (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) _ _ (@Tropic.spot_intro q11 q32 31 _ 47 rfl rfl) (@Tropic.Step.promo_cmp q11 q25 _ _ q240) q140 (@Tropic.Mag.twoMark q11 q2))) (@Tropic.checked q11 q32 _ 47 rfl rfl) :);
       (Tropic.Mag.finish _ _ q241 :) :); have q243 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q11 q32 31 _ 47 rfl rfl) q242 :); have q244 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 27))) q239
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 31))) q243 :); have q258 := (fun (q255 : Tropic.Good q11 true true q31) => have q256 := (Tropic.Step.sign_zero _ q31 (Tropic.Op.maxY q11 q24 q30) q255 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q235) q140 q256 :) :); have q260 := (fun (q249 : ¬Tropic.Promo q11 true q31 q25) => have q253 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) q249 :);
       have q254 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 44)) q252 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))) q253 :); (Tropic.Lin.finish q11 q32 true q31 true (Tropic.Pack.spot (Nat.pow 47 43))
       (Tropic.spot_intro q11 q32 43 q31 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 43)) (Tropic.Pack.spot (Nat.pow 47 44))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 15))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 44)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))))) (Tropic.Lin.plus _ _ _ _ _ q250 _ q254) 0 (@Tropic.checked q11 q32 _ 47 rfl rfl) q258 :) :);
       have q261 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q260) :); have q263 := (fun (q118 : ¬Tropic.Cmp q11 q45 q25 q7) => have q225 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q11 q32 14 q7 47 rfl rfl) q118 :); have q226 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) q224 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14))) q225 :);
       have q227 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q128) _ q226 :); have q248 := (Tropic.Lin.plus _ _ _ _ _ q227 _ (Tropic.Lin.plus _ _ _ _ _ q244 _ q247) :); (Tropic.Lin.finish q11 q32 true q25 true
       (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 23)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 12)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.spot (Nat.pow 47 23))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 25)) (Tropic.Pack.spot (Nat.pow 47 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 24))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 27)) (Tropic.Pack.spot (Nat.pow 47 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 47 28)) (Tropic.Pack.spot (Nat.pow 47 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 30)) (Tropic.Pack.spot
       (Nat.pow 47 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 32)) (Tropic.Pack.spot (Nat.pow 47 29))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 21))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 31)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 30)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 32)))))) q248 0
       (@Tropic.checked q11 q32 _ 47 rfl rfl) q261 :) :); have q264 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 14 q7 47 rfl rfl)
       (Classical.byContradiction q263) q140 q110 :); have q340 := (fun (q78 : Tropic.Cmp q11 q45 q3 q20) => have q265 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q32 _ q45 q3 _ (Tropic.spot_intro q11 q32 4 q3 47 rfl rfl) q20 _
       (Tropic.spot_intro q11 q32 8 q20 47 rfl rfl) q78 q83 q110) _ q264 :); have q266 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q32 _ q45 q19 _ (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) _ _
       (@Tropic.spot_intro q11 q32 16 _ 47 rfl rfl) (@Tropic.Step.cost_lb q11 q19) (Tropic.Step.cmp_z _ _ _ _ q70) q110) _ q265 :); have q278 := (fun (q276 : Tropic.Good q11 true false q20) => Tropic.Step.cmp_link _ _ _ _ q78 q83
       (Tropic.Step.sign_zero _ _ q276 q61) :); have q280 := (fun (q267 : ¬Tropic.Cmp q11 q45 q20 q19) => have q269 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) q267 :);
       have q270 := (Tropic.Lin.plus _ _ _ _ _ q268 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))) q269 :); (Tropic.Lin.finish q11 q32 true q20 false (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.spot_intro q11 q32 8 q20 47 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.spot (Nat.pow 47 6)))) (Tropic.Lin.plus _ _ _ _ _ q270 _ q275) 0 (@Tropic.checked q11 q32 _ 47 rfl rfl) q278 :) :); have q281 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q11 q32 8 q20 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) (Classical.byContradiction q280) (Tropic.Step.cmp_link _ _ _ _ q78 q83) q110 :); have q292 := (Tropic.Mag.plus _ _ _ _ q266 _
       (Tropic.Mag.plus _ _ _ _ q281 _ q291) :); have q304 := (fun (q106 : Tropic.Cmp q11 q45 q21 q13) => have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 9 q21 47 rfl rfl) _ _
       (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) q106 q109 q110 :); have q112 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q32 _ _ (Tropic.Mag.negUnit _ _ _ q104)) _ q111 :); have q113 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q11 q32 9 q21 47 rfl rfl) _ q112 (@Tropic.checked q11 q32 _ 47 rfl rfl) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl)
       (Classical.byContradiction q103) q15 q113 :); have q116 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q32 _ _ q99) _ (Tropic.Mag.plus _ _ _ _ q114 _ q115) :); have q117 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q32 _ _
       (@Tropic.Mag.times q11 q32 _ _ (@Tropic.Mag.ofUnit q11 q32 _ _ q104) 2) _ (@Tropic.Mag.ofUnit q11 q32 _ _ (Tropic.Mag.negUnit _ _ _ q80))) _ q116 :); have q294 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 10 q22 47 rfl rfl) q200 q15 _ (Tropic.Mag.plus _ _ _ _ q117 _ q292) q293 :); have q303 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q294 q298) q302 :); (Tropic.Mag.finish _ _ q303 :) :); have q305 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q11 q32 9 q21 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 37 q2 47 rfl rfl)
       (Tropic.Step.cost_ub _ _ q304) q109 (Tropic.Mag.twoMark q11 q81) :); have q312 := (Tropic.Mag.plus _ _ _ _ q105 _ (Tropic.Mag.plus _ _ _ _ q305 _ q311) :); have q313 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q11 q32 9 q21 47 rfl rfl) _ q312 (@Tropic.checked q11 q32 _ 47 rfl rfl) :); have q314 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl)
       (Classical.byContradiction q103) q15 q313 :); have q318 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q314 _ q315) _ q317 :); have q330 := (Tropic.Mag.plus _ _ _ _ q329 _ (@Tropic.Mag.plus q11 q32 q81 _
       (@Tropic.Mag.plus q11 q32 q81 _ (@Tropic.Mag.weak q11 q32 q81 q45 q3 _ (Tropic.spot_intro q11 q32 4 q3 47 rfl rfl) q20 _ (Tropic.spot_intro q11 q32 8 q20 47 rfl rfl) q78 q83 (Tropic.Mag.twoMark q11 q81)) _
       (@Tropic.Mag.weak q11 q32 q81 q45 q25 _ (Tropic.spot_intro q11 q32 15 q25 47 rfl rfl) q7 _ (Tropic.spot_intro q11 q32 14 q7 47 rfl rfl) (Classical.byContradiction q263) q140 (Tropic.Mag.twoMark q11 q81))) _
       (@Tropic.Mag.plus q11 q32 q81 _ (@Tropic.Mag.weak q11 q32 q81 q45 q20 _ (Tropic.spot_intro q11 q32 8 q20 47 rfl rfl) q19 _ (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) (Classical.byContradiction q280)
       (Tropic.Step.cmp_link _ _ _ _ q78 q83) (Tropic.Mag.twoMark q11 q81)) _ (@Tropic.Mag.weak q11 q32 q81 q45 q6 _ (Tropic.spot_intro q11 q32 13 q6 47 rfl rfl) q23 _ (Tropic.spot_intro q11 q32 12 q23 47 rfl rfl)
       (Classical.byContradiction q289) (Tropic.Step.cmp_link _ q45 _ _ q94 q97) (Tropic.Mag.twoMark q11 q81)))) :); have q331 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q318) _ q330 :);
       have q333 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 19 q27 47 rfl rfl) q216 q15 _ q331 q332 :); have q339 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q333 q338) (@Tropic.Mag.forceOut q11 q32 q81 q19 q13 _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) q26 _ (Tropic.spot_intro q11 q32 17 q26 47 rfl rfl) q295 q15 _ q337
       (@Tropic.checked q11 q32 _ 47 rfl rfl)) :); (Tropic.Mag.finish _ _ q339 :) :); have q341 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q11 q32 8 q20 47 rfl rfl) q340 :); have q351 := (fun
       (q73 : ¬Tropic.Cmp q11 q45 q3 q18) => have q342 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q32 5 q18 47 rfl rfl) q73 :); have q344 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 5))) q342 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))) q343 :); have q345 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 8)) q341 _ q344 :); (Tropic.Lin.finish q11 q32 true q3 true (Tropic.Pack.spot
       (Nat.pow 47 4)) (Tropic.spot_intro q11 q32 4 q3 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 47 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6)))))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q345) 0
       (@Tropic.checked q11 q32 _ 47 rfl rfl) q349 :) :); have q352 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q32 4 q3 47 rfl rfl) _ _ (Tropic.spot_intro q11 q32 5 q18 47 rfl rfl) (Classical.byContradiction q351) q83
       (Tropic.Mag.twoMark q11 q16) :); have q353 := (Tropic.Mag.plus _ _ _ _ q71 _ (Tropic.Mag.plus _ _ _ _ q72 _ q352) :); have q355 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q32 0 q13 47 rfl rfl) _ _
       (Tropic.spot_intro q11 q32 1 q19 47 rfl rfl) q70 q15 _ (Tropic.Mag.plus _ _ _ _ q50 _ q353) q354 :); (Tropic.Mag.finish _ _ q355 :)
     exact Classical.byContradiction q356)

end Advert

namespace Playhouse

variable (z : Playhouse) [z.OffBook] (v : View)

omit [PrismAPI] [Spectrum.WAPI] [z.OffBook] in
lemma size_mu {s} (h : z.Spot s) : z.Size s.mu :=
  ⟨s.mu_pos.le,(mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans h.1⟩

theorem cube_sharp {x} (hx : z.Size x) :
    (z.showing v).Sharp (z.cubeKey x) := by
  refine (z.cube_keeps v hx).sharp (z.cube_fit hx) ?_ ?_
  · rw [cube,card_y]; exact Slot.mu_pos _ |>.le
  · rw [cube,card_total]

theorem card_sharp {s x A} (hs : z.Spot s) (hx : z.Size x) (hA : z.Handy A) :
    (z.showing v).Sharp (z.cardKey s x s.mu A) := by
  refine (z.card_keeps v hs hx (z.size_mu hs) hA).sharp
    (z.card_fit hs hx (z.size_mu hs) hA) ?_ ?_
  · rw [card_y,card_s]
  · rw [card_total,add_sub_cancel_right]

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
